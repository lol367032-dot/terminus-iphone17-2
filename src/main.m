#import "krw.h"
#import "remotecall/duo_milestone.h"
#import "remotecall/duo_worker_io.h"

#import <UIKit/UIKit.h>
#import <stdlib.h>
#import <string.h>
#import <sys/sysctl.h>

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
    if (self.autoStarted ||
        ![NSProcessInfo.processInfo.arguments containsObject:@"--auto"]) {
        return;
    }
    self.autoStarted = YES;
    [self run];
}

- (void)appendNow:(NSString *)line
{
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

// The raw list head is a tagged pointer: try the plausible readings
// and keep the one that yields a real process name and PID.
static uint64_t RCResolveProcHead(uint64_t raw, uint32_t *pidOut,
                                NSString **nameOut) {
    const uint64_t forms[4] = {
        raw,
        (raw & 0x0000ffffffffffffULL) | 0xffff000000000000ULL,
        (raw & 0x0000ffffffffffffULL) | 0xffff800000000000ULL,
        raw & 0x0000ffffffffffffULL,
    };
    for (NSUInteger index = 0; index < 4; ++index) {
        uint64_t candidate = forms[index];
        if (!candidate) continue;
        uint64_t normalized = candidate | 0x0f00000000000000ULL;
        if ((normalized & 0xffff800000000000ULL) !=
            0xffff800000000000ULL) {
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
        int status = krw_init(logger);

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
            [self appendStage:@"FAIL"];
            [self append:krw_last_error() ?: @"Initialization failed."];
            [self finish:status];
            return;
        }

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
        if ([arguments containsObject:@"--duo"]) {
            [self setRunTitle:@"TESTING"];
            [self appendStage:@"2/2  duo remote call"];
            int duoStatus = [self runDuoRemotecall];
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

        NSString *machine = [SystemValue("hw.machine") lowercaseString];
        NSString *build = SystemValue("kern.osversion");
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
        if (stableSocket || !proofDuringInit) {
            [self setRunTitle:@"TESTING"];
            [self appendStage:[NSString stringWithFormat:@"2/2  %@", suite]];
            [self append:stableSocket ?
                @"Checking a kernel read, write, restore, and 128 socket reads." :
                @"Verifying read, write, allocation and exact restore."];
            status = krw_run_probe();
            if (status != KRWStatusOK) {
                NSString *proofError = [krw_last_error() copy];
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
            status = krw_deinit();
            if (status != KRWStatusOK) {
                [self appendStage:@"FAIL"];
                [self append:[NSString stringWithFormat:
                    @"Socket cleanup failed: %@", krw_last_error()]];
                [self finish:status];
                return;
            }
        }
        [self appendStage:@"PASS"];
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
