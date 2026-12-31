use super::{
    admission::{self, Principal},
    attention::{self, Attention},
    cli::Inputs,
    control::{
        Accepted, ControlListener, ControlResponse, Dispatched, EndpointFailure,
        EndpointFailureKind, Incoming, ShutdownReply, SocketIdentity, connect_control, failure,
        probe_launch_mode, probe_presentable_runtime, send_action_on, socket_identity,
        stop_failure,
    },
    conversation,
    diagnostics::DiagnosticLog,
    editor::{self, Sockets},
    events::Projection,
    generation::{
        Identity, Namespace, cleanup_metadata, current_generation, record_launcher,
        verify_runtime_identity,
    },
    managed_environment::{self, PopupCommand, TerminalAccess, nonempty_environment_path},
    notification, pair, platform, quota,
    running::Running,
    scrollback::{self, Snapshots},
    session_registry::{self, Registration, Registry},
    sessions::{
        self, AttachName, ManagedCandidate, RunningSession, TAB_VARIABLE, TERMINAL_VARIABLE,
        acquire_for_stop, acquire_runs, bound_io, name_presentation, session_finished_at,
        session_finished_within, start_orbit, stop_managed_sessions, untracked_runs,
    },
    start_pump::{Capture, StartPump},
    subscriptions::{Subscriber, Subscribers},
    update::UpdateListener,
    workspace::{self, LaunchCommand, SessionEnd, SessionOperation, WorkspaceSet},
};
use eon_workspace_protocol::current::{
    Action, Availability, BusyTerminals, CloseConsent, CloseEnd, CloseScope, CloseTerminal,
    Editing, Ended, Failure, Focus, InvokeIntent, LifecycleResponse, PROJECT_ENTRY, Request,
    Response, Runtime, Screen, SendTarget, Sent, Snapshot, TargetId, TerminalHistory,
    TerminalInput, TerminalKey, TerminalText, UntrackedRun, VERSION, WindowEntry, WindowState,
    WorkspaceAction, WorkspaceTarget,
};
use eon_workspace_protocol::launch::{
    LEVELS, Levels, NEW_WINDOW_EXECUTABLE, NEW_WINDOW_PREFIX, remove_inherited,
};
use orbit_protocol::management::{LeaseInput, ProcessOutcome, Screen as OrbitScreen};
use std::{
    borrow::Cow,
    collections::HashSet,
    env,
    ffi::{OsStr, OsString},
    fs,
    io::{self, Read, Write},
    net::Shutdown,
    ops::ControlFlow,
    os::fd::{AsFd, AsRawFd, OwnedFd},
    os::unix::{
        ffi::OsStrExt,
        fs::{DirBuilderExt, PermissionsExt},
        net::UnixStream,
    },
    path::{Path, PathBuf},
    process::{Child, Command, ExitStatus, Stdio},
    sync::{
        Arc,
        atomic::{AtomicU64, Ordering},
    },
    thread::{self, JoinHandle},
    time::{Duration, Instant, SystemTime, UNIX_EPOCH},
};

mod checkpoint_service;
pub(crate) mod durability;
mod recovery;
mod structural;
mod update;
pub(crate) use update::{
    RESUME_UPDATE, VALIDATE_UPDATE_TARGET, resume_update, validate_update_target,
};

pub(super) use eon_workspace_protocol::{
    PRESENTATION_ADMISSION_TIMEOUT, SESSION_CLEANUP_TIMEOUT, TERMINAL_START_TIMEOUT,
};
/// Time for an ordinary pane close to confirm the end of its terminal.
pub(super) const PANE_CLOSE_TIMEOUT: Duration = Duration::from_secs(15);
/// How long an ending supervisor waits to close its detach notice (EON-C8).
const NOTICE_CLOSE_TIMEOUT: Duration = Duration::from_millis(500);
/// How long a control loop turn with no client waits for one before it turns
/// again for reconcile, tend and the pair drive.
const IDLE: Duration = Duration::from_millis(25);

/// `IDLE`, or a test thread's own cap.
fn idle() -> Duration {
    #[cfg(test)]
    if let Some(idle) = tests::IDLE_CAP.with(std::cell::Cell::get) {
        return idle;
    }
    IDLE
}
static NEXT_REQUEST: AtomicU64 = AtomicU64::new(0);

pub(super) fn request_id() -> String {
    let sequence = NEXT_REQUEST.fetch_add(1, Ordering::Relaxed);
    let nanos = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap_or_default()
        .as_nanos();
    format!("{}-{nanos}-{sequence}", std::process::id())
}

pub(super) fn new_run_id() -> String {
    format!("run-{}", request_id())
}

#[cfg(test)]
static NEXT_TEST: AtomicU64 = AtomicU64::new(0);

#[cfg(test)]
pub(super) fn temporary_directory() -> PathBuf {
    eon_test_support::require_test_sandbox();
    let path = std::env::temp_dir().join(format!(
        "eon-test-{}-{}",
        std::process::id(),
        NEXT_TEST.fetch_add(1, Ordering::Relaxed)
    ));
    fs::DirBuilder::new().mode(0o700).create(&path).unwrap();
    path
}

pub(super) fn probe_supervisor(
    inputs: &Inputs,
    socket: &Path,
    generation: &str,
) -> Result<(LaunchMode, SocketIdentity), EndpointFailure> {
    let corrupt = |detail: String| EndpointFailure::new(EndpointFailureKind::Corrupt, detail);
    let identity = socket_identity(socket).map_err(corrupt)?.ok_or_else(|| {
        EndpointFailure::new(
            EndpointFailureKind::Dead,
            format!("endpoint {} is missing", socket.display()),
        )
    })?;
    let result = (|| {
        let info = probe_presentable_runtime(socket)?;
        validate_runtime(inputs, &info, generation).map_err(corrupt)?;
        let dir = socket
            .parent()
            .ok_or_else(|| corrupt("supervisor endpoint has no runtime directory".into()))?;
        let record = Identity::read(dir).map_err(corrupt)?;
        verify_runtime_identity(
            generation,
            (&info.generation, &info.created_build, &info.active_build),
            record.as_ref(),
        )?;
        if !info.attach.available {
            // Bootstrap and teardown keep lifecycle ownership until presentation can resume.
            return Err(EndpointFailure::new(
                EndpointFailureKind::Starting,
                info.attach.reason,
            ));
        }
        probe_launch_mode(socket)
    })();
    if socket_identity(socket).map_err(corrupt)? != Some(identity) {
        return Err(EndpointFailure::new(
            EndpointFailureKind::Dead,
            "supervisor endpoint changed while it was being validated",
        ));
    }
    result.map(|mode| (mode, identity))
}

fn validate_owned_private_directory(path: &Path, kind: &str) -> Result<(), String> {
    let metadata = fs::symlink_metadata(path)
        .map_err(|error| format!("cannot inspect {kind} {}: {error}", path.display()))?;
    if !crate::private_file::owned(&metadata, crate::private_file::Kind::Directory) {
        return Err(format!(
            "{kind} {} must be an owned private directory",
            path.display()
        ));
    }
    Ok(())
}

pub(super) fn validate_private_directory(path: &Path) -> Result<(), String> {
    validate_owned_private_directory(path, "directory")
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum LaunchMode {
    Workspace,
    Terminal,
}

impl LaunchMode {
    fn name(self) -> &'static str {
        match self {
            Self::Workspace => "eon",
            Self::Terminal => "eonbase",
        }
    }
}

/// Private supervisor startup input for exact retained-lifetime recovery (EON-C11).
pub(super) const RECOVER_LIFETIME: &str = "--recover-lifetime";

/// What one full-Eon launch asks of the fresh window it starts (EON-C18).
#[derive(Default)]
pub(super) struct LaunchOptions {
    /// `--dir`: t1's absolute launch directory, where it starts its
    /// first pane instead of its pair.
    pub(super) directory: Option<PathBuf>,
    /// `--no-anima`: skip the startup Anima.
    pub(super) no_anima: bool,
    /// Exact retained lifetime from `RECOVER_LIFETIME`, never from `EON_ATTACH_DELEGATED`.
    pub(super) lifetime: Option<String>,
}

/// Full Eon's application ID and decorations: every full-Eon launch passes
/// them, and an in-place Update's target, which has no launch arguments,
/// uses them directly.
pub(super) const WORKSPACE_APPLICATION_ID: &str = "eon";
pub(super) const WORKSPACE_DECORATIONS: bool = false;

/// Why bare `eon --dir` presents nothing: it names a fresh window's
/// first tab, and this window already runs (EON-C18).
const RUNNING_WINDOW_DIRECTORY: &str = "this Eon window is already running, so --dir has no fresh first tab to start; use `eon tab create --dir DIR` for a tab there or `eon window new --dir DIR` for a new window";

/// A fresh launch starts at `--dir`, else the logical working directory for a
/// workspace window or the physical directory for a standalone terminal.
pub(super) fn launch_directory(mode: LaunchMode, dir: &Option<PathBuf>) -> Result<PathBuf, String> {
    match dir {
        Some(dir) => Ok(dir.clone()),
        None if mode == LaunchMode::Workspace => workspace::working_directory(),
        None => env::current_dir(),
    }
    .map_err(|error| format!("cannot resolve Eon launch directory: {error}"))
}

pub(super) fn launch_current(
    inputs: &Inputs,
    mode: LaunchMode,
    child: &[OsString],
    attach_existing: bool,
    decorations: bool,
    application_id: &str,
    options: &LaunchOptions,
) -> Result<i32, String> {
    // Keep the inherited display descriptor across a safely retired hostless lifetime.
    let mut display = None;
    let mut isolated = false;
    loop {
        if let Some(code) = launch_selected(
            inputs,
            mode,
            child,
            attach_existing,
            decorations,
            application_id,
            options,
            &mut display,
            &mut isolated,
        )? {
            return Ok(code);
        }
        if options.lifetime.is_some() {
            return Err("no live recovery: the named lifetime has ended".into());
        }
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "launch inputs and descriptor ownership"
)]
fn launch_selected(
    inputs: &Inputs,
    mode: LaunchMode,
    child: &[OsString],
    attach_existing: bool,
    decorations: bool,
    application_id: &str,
    options: &LaunchOptions,
    display: &mut Option<OwnedFd>,
    isolated: &mut bool,
) -> Result<Option<i32>, String> {
    let base = base_runtime_directory(if mode == LaunchMode::Workspace {
        "eon"
    } else {
        "eonbase"
    });
    let root = if mode == LaunchMode::Workspace {
        window_runtime_directory(&base)
    } else {
        base.clone()
    };
    let namespace = Namespace {
        base: &base,
        root: &root,
    };
    let mut preflight = None;
    let mut reason = Some("launch preparation failed");
    let mut selected_generation = None;
    let pre_log = (|| -> Result<ControlFlow<i32, _>, String> {
        let target = if mode == LaunchMode::Workspace {
            options.lifetime.as_deref()
        } else {
            None
        };
        if let Some(directory) = &options.directory {
            workspace::validate_initial_directory(directory)?;
            // A missing root rules out both a running window and recovery (EON-C18).
            if root.is_relative() && matches!(root.try_exists(), Ok(false)) {
                sessions::validate_terminal_directory(&root, directory)?;
            }
        }
        let build = current_generation(inputs)?;
        if !namespace.ancestors_exist()? {
            return Err(format!(
                "cannot launch in {}: window ancestors are missing",
                root.display()
            ));
        }
        let not_owned = |id: &str| format!("lifetime {id} is not controlled by build {build}");
        let require_owned = |id: &str| -> Result<(), String> {
            if !super::generation::valid_generation(id) {
                return Err(format!("invalid Eon lifetime {id:?}"));
            }
            if super::generation::active_build(&namespace.lifetime(id)?)?.as_ref() != Some(&build) {
                return Err(not_owned(id));
            }
            Ok(())
        };
        if let Some(id) = target {
            require_owned(id)?;
        }
        prepare_runtime(&root)?;
        let mut missing_deadline = None;
        let mut retry_expired = target.is_none();
        let (generation, runtime, lifecycle_lock, namespace_lock) = loop {
            selected_generation = None;
            reason = Some("namespace acquisition failed");
            let namespace_lock = (mode == LaunchMode::Workspace)
                .then(|| super::generation::NamespaceLock::acquire(namespace))
                .transpose()?;
            reason = Some("lifetime selection failed");
            let mut existing = mode == LaunchMode::Workspace;
            let generation = match (target, &namespace_lock) {
                (Some(id), _) => {
                    require_owned(id)?;
                    if let Some(lock) = &namespace_lock {
                        lock.require_available(&build, id)?;
                    }
                    id.to_owned()
                }
                (None, Some(lock)) => match lock.select(&build)? {
                    Some(id) => id,
                    None => {
                        // A configuration the window cannot show allocates no lifetime; warns only
                        // on refusal or pre-log failure so post-log WindowSettings::read warns once.
                        reason = Some("configuration preflight failed");
                        let parsed = preflight.insert(managed_environment::ParsedConfig::read(
                            &configuration_directory()?,
                        )?);
                        DisplaySettings::from_parsed(mode, parsed, inputs, options)?;
                        reason = Some("lifetime allocation failed");
                        existing = false;
                        lock.allocate(inputs)?
                    }
                },
                (None, None) => build.clone(),
            };
            selected_generation = Some(generation.clone());
            reason = Some("lifetime setup failed");
            let lifecycle_lock_path = supervisor_lock_path(&root, &generation);
            let runtime = namespace.lifetime(&generation)?;
            let socket = runtime.join("eon.sock");
            reason = Some("supervisor inspection failed");
            let probe_error = match probe_supervisor(inputs, &socket, &generation) {
                Ok((active_mode, supervisor)) => {
                    missing_deadline = None;
                    reason = None;
                    if active_mode != mode {
                        return Err(format!(
                            "generation {generation} already has a live {} mode; requested {} mode",
                            active_mode.name(),
                            mode.name()
                        ));
                    }
                    if !attach_existing {
                        return Err(format!(
                            "generation {generation} already has a live Eon supervisor"
                        ));
                    }
                    if options.directory.is_some() {
                        return Err(RUNNING_WINDOW_DIRECTORY.into());
                    }
                    drop(namespace_lock);
                    let presentation_error =
                        match present_at(inputs, &runtime, &generation, mode, supervisor) {
                            Ok(code) => return Ok(ControlFlow::Break(code)),
                            Err(error) => error,
                        };
                    reason = Some("supervisor presentation failed");
                    match probe_supervisor(inputs, &socket, &generation) {
                        Ok((_, current)) if current == supervisor => {
                            return Err(presentation_error);
                        }
                        Ok(_) => continue,
                        Err(error) if retryable_probe(&error) => continue,
                        Err(_) => return Err(presentation_error),
                    }
                }
                Err(error) if retryable_probe(&error) => error,
                Err(error) => return Err(error.detail),
            };
            // A live supervisor holds its lifecycle lock for its whole life, so
            // re-probe a busy or starting one rather than wait for the lock.
            reason = Some("supervisor lifecycle lock failed");
            let Some(lifecycle_lock) = try_lock_supervisor_lifecycle(&lifecycle_lock_path)? else {
                let deadline = missing_deadline.get_or_insert_with(|| {
                    Instant::now() + SESSION_CLEANUP_TIMEOUT.saturating_add(Duration::from_secs(1))
                });
                if Instant::now() >= *deadline {
                    reason = Some("supervisor lifecycle wait expired");
                    if probe_error.busy_refusal {
                        return Err(probe_error.detail);
                    }
                    return Err(format!(
                        "timed out waiting for Eon supervisor lifecycle {}",
                        lifecycle_lock_path.display()
                    ));
                }
                // Never wait while holding namespace arbitration.
                drop(namespace_lock);
                thread::sleep(Duration::from_millis(25));
                continue;
            };
            reason = Some("supervisor inspection failed");
            match probe_supervisor(inputs, &socket, &generation) {
                Err(error) if error.kind == EndpointFailureKind::Dead => {
                    // Teardown holds the lifecycle lock but does not take the namespace lock.
                    if existing {
                        let identity =
                            if super::generation::private_directory_exists(&runtime, "lifetime")? {
                                Identity::read(&runtime)?
                            } else {
                                None
                            };
                        let Some(identity) = identity else {
                            if !retry_expired {
                                return Err(not_owned(&generation));
                            }
                            retry_expired = false;
                            continue;
                        };
                        identity.require_build(&build)?;
                    }
                    prepare_runtime(&runtime)?;
                    if mode == LaunchMode::Workspace
                        && !lifecycle_lock.created
                        && !super::generation::recovery_stop::prepare_reuse(&runtime)?
                    {
                        drop(lifecycle_lock);
                        drop(namespace_lock);
                        #[cfg(test)]
                        if let Some(path) = env::var_os("EON_TEST_R9_LAUNCH_GATE") {
                            let mut peer = UnixStream::connect(path).unwrap();
                            peer.set_read_timeout(Some(Duration::from_secs(30)))
                                .unwrap();
                            peer.write_all(generation.as_bytes()).unwrap();
                            peer.read_exact(&mut [0]).unwrap();
                        }
                        let deadline = missing_deadline.get_or_insert_with(|| {
                            Instant::now()
                                + SESSION_CLEANUP_TIMEOUT.saturating_add(Duration::from_secs(1))
                        });
                        if Instant::now() >= *deadline {
                            return Err("timed out waiting for Stop reservation".into());
                        }
                        thread::sleep(Duration::from_millis(25));
                        continue;
                    }
                    break (generation, runtime, lifecycle_lock, namespace_lock);
                }
                Ok(_) => {
                    drop(lifecycle_lock);
                    continue;
                }
                Err(error) => return Err(error.detail),
            }
        };
        #[cfg(test)]
        if tests::CHECK_REPLACEMENT.take() {
            tests::check_replacement(&runtime, &generation);
            return Ok(ControlFlow::Break(0));
        }
        reason = Some("launch descriptor isolation failed");
        if !*isolated {
            *display = isolate_launch_descriptors()
                .map_err(|error| format!("cannot isolate launch descriptors: {error}"))?;
            *isolated = true;
        }
        Ok(ControlFlow::Continue((
            generation,
            runtime,
            lifecycle_lock,
            namespace_lock,
        )))
    })();
    let (generation, runtime, lifecycle_lock, namespace_lock) = match pre_log {
        Ok(ControlFlow::Continue(ready)) => ready,
        Ok(ControlFlow::Break(code)) => return Ok(Some(code)),
        Err(error) => {
            if let Some(parsed) = preflight {
                parsed.warn(None);
            }
            if let Some(reason) = reason {
                DiagnosticLog::startup_failure(selected_generation.as_deref(), mode.name(), reason);
            }
            return Err(error);
        }
    };
    let socket = runtime.join("eon.sock");
    let log = DiagnosticLog::open(&generation, mode.name());
    let result = (|| {
        let settings = WindowSettings::read(
            configuration_directory()?,
            mode,
            inputs,
            options,
            Some(&log),
        )?;
        if namespace.lifetime(&generation)? != runtime {
            return Err("generation path changed before launch".into());
        }
        prepare_runtime(&runtime)?;
        prepare_configuration(&settings.config)?;
        supervise(
            inputs,
            settings,
            lifecycle_lock,
            namespace_lock,
            &base,
            &runtime,
            display,
            child,
            options.directory.clone(),
            &generation,
            mode,
            application_id,
            decorations,
            &log,
            TERMINAL_START_TIMEOUT,
        )
    })();
    // A start that failed before the loop's first turn still names a failed
    // desktop-locale read.
    managed_environment::note_desktop_locale(&log);
    log.record(&match &result {
        Ok(Some(code)) => format!("supervisor exited with status {code}"),
        Ok(None) => "hostless lifetime retired".into(),
        Err(error) => format!("supervisor failed: {error}"),
    });
    result.or_else(|error| {
        if attach_existing && fs::symlink_metadata(&socket).is_ok() {
            if options.directory.is_some() {
                return Err(format!("{error}; {RUNNING_WINDOW_DIRECTORY}"));
            }
            attach_competing_supervisor(inputs, &socket, &runtime, &generation, mode, &error)
                .map(Some)
        } else {
            Err(error)
        }
    })
}

fn isolate_launch_descriptors() -> io::Result<Option<OwnedFd>> {
    #[cfg(target_os = "linux")]
    let display = env::var(super::launch_environment::WAYLAND_SOCKET)
        .ok()
        .and_then(|value| value.parse().ok())
        .filter(|&number| {
            use rustix::net::{AddressFamily, SocketType, getpeername, sockopt};
            platform::inspect_inherited(number, |fd| {
                Ok(sockopt::socket_type(fd)? == SocketType::STREAM
                    && getpeername(fd)?
                        .is_some_and(|peer| peer.address_family() == AddressFamily::UNIX))
            })
            .unwrap_or(false)
        })
        .map(platform::take_inherited)
        .transpose()?;
    #[cfg(target_os = "macos")]
    let display = None;
    platform::isolate_fresh_descriptors()?;
    Ok(display)
}

fn retryable_probe(error: &EndpointFailure) -> bool {
    matches!(
        error.kind,
        EndpointFailureKind::Dead
            | EndpointFailureKind::Starting
            | EndpointFailureKind::Unreachable
    )
}

fn attach_competing_supervisor(
    inputs: &Inputs,
    socket: &Path,
    runtime: &Path,
    generation: &str,
    mode: LaunchMode,
    launch_error: &str,
) -> Result<i32, String> {
    let deadline = Instant::now() + Duration::from_secs(5);
    let (active_mode, supervisor) = platform::retry_pausing(
        deadline,
        retryable_probe,
        || probe_supervisor(inputs, socket, generation),
        Instant::now,
        |_| thread::sleep(Duration::from_millis(25)),
    )
    .map_err(|error| {
        format!(
            "{launch_error}; competing supervisor did not become attachable: {}",
            error.detail
        )
    })?;
    if active_mode != mode {
        return Err(format!(
            "{launch_error}; competing supervisor started in {} mode, requested {} mode",
            active_mode.name(),
            mode.name()
        ));
    }
    present_at(inputs, runtime, generation, mode, supervisor)
}

fn validate_runtime(inputs: &Inputs, info: &Runtime, generation: &str) -> Result<(), String> {
    if info.generation != generation {
        return Err(format!(
            "runtime directory contains generation {}, expected {generation}",
            info.generation
        ));
    }
    if info.workspace_protocol != VERSION {
        return Err(format!(
            "supervisor uses EONW {}, expected EONW {VERSION}",
            info.workspace_protocol
        ));
    }
    let components = inputs.component_report()?;
    if info.component_report != components {
        return Err("supervisor reports a different component graph".into());
    }
    Ok(())
}

pub(super) fn present_at(
    inputs: &Inputs,
    runtime: &Path,
    generation: &str,
    mode: LaunchMode,
    supervisor: SocketIdentity,
) -> Result<i32, String> {
    let control = runtime.join("eon.sock");
    let stream = connect_control(&control).map_err(|error| error.detail)?;
    if socket_identity(&control)? != Some(supervisor) {
        return Err("supervisor changed before Eon Desktop could present".into());
    }
    match send_action_on(
        stream,
        None,
        Action::Workspace(WorkspaceAction::Present {
            workspace: mode == LaunchMode::Workspace,
        }),
    )
    .map_err(|error| error.detail)?
    {
        ControlResponse::Lifecycle(LifecycleResponse::Runtime(info)) => {
            validate_runtime(inputs, &info, generation)?;
            Ok(0)
        }
        ControlResponse::Lifecycle(LifecycleResponse::Failure(failure)) => {
            Err(format!("cannot present Eon Desktop: {}", failure.detail))
        }
        _ => Err("supervisor returned the wrong EONW result for presentation".into()),
    }
}

/// Every value a window reads from configuration as it starts, read by
/// one function so a launch and an in-place Update's target read them
/// alike.
pub(super) struct WindowSettings {
    config: PathBuf,
    uses_packaged_nu: bool,
    display: DisplaySettings,
    warning_close_last_tab: bool,
    animate_working_badge: bool,
    number_keys: bool,
    agents: managed_environment::Agents,
    /// Full Eon's sidebar; eonbase has no attention (EON-C31).
    sidebar: Option<bool>,
    notices: managed_environment::AttentionNotifications,
}

/// What the window shows, which a launch checks before it allocates a
/// lifetime.
struct DisplaySettings {
    terminal: managed_environment::TerminalConfig,
    bar: managed_environment::Bar,
    /// Full Eon only.
    popups: Option<managed_environment::PopupCatalog>,
    startup_animation: Option<managed_environment::StartupAnimation>,
}

impl DisplaySettings {
    fn from_parsed(
        mode: LaunchMode,
        parsed: &managed_environment::ParsedConfig,
        inputs: &Inputs,
        options: &LaunchOptions,
    ) -> Result<Self, String> {
        let workspace = mode == LaunchMode::Workspace;
        Ok(Self {
            terminal: parsed.terminal_presentation(&inputs.defaults)?,
            bar: window_bar(mode, parsed, inputs)?,
            popups: workspace
                .then(|| parsed.popup_catalog(&inputs.defaults))
                .transpose()?,
            startup_animation: workspace
                .then(|| parsed.startup_animation(&inputs.defaults))
                .transpose()?
                .flatten()
                .filter(|_| !options.no_anima && options.directory.is_none()),
        })
    }
}

impl WindowSettings {
    /// The settings in `config`, the configuration directory.
    pub(super) fn read(
        config: PathBuf,
        mode: LaunchMode,
        inputs: &Inputs,
        options: &LaunchOptions,
        log: Option<&DiagnosticLog>,
    ) -> Result<Self, String> {
        let parsed = managed_environment::ParsedConfig::read(&config)?;
        parsed.warn(log);
        Self::from_parsed(config, mode, &parsed, inputs, options)
    }

    /// The settings resolved from an already-parsed configuration, without emitting warnings yet.
    fn from_parsed(
        config: PathBuf,
        mode: LaunchMode,
        parsed: &managed_environment::ParsedConfig,
        inputs: &Inputs,
        options: &LaunchOptions,
    ) -> Result<Self, String> {
        let defaults = &inputs.defaults;
        let display = DisplaySettings::from_parsed(mode, parsed, inputs, options)?;
        let warning_close_last_tab = parsed.warning_close_last_tab(defaults);
        let animate_working_badge = parsed.animate_working_badge(defaults);
        let number_keys = parsed.number_keys(defaults);
        let agents = parsed.agents(defaults)?;
        let (sidebar, notices, uses_packaged_nu) = if mode == LaunchMode::Workspace {
            // Each edit rereads `[editor]`; a malformed one fails the start as
            // other settings do. An editor that resolves to nothing fails only
            // the edit.
            parsed.editor_setting(defaults)?;
            let uses_packaged_nu = parsed.uses_packaged_nu(defaults, &inputs.managed)?;
            let (sidebar, notices) = parsed.attention_settings(defaults);
            (Some(sidebar), notices, uses_packaged_nu)
        } else {
            (None, Default::default(), false)
        };
        Ok(Self {
            config,
            uses_packaged_nu,
            display,
            warning_close_last_tab,
            animate_working_badge,
            number_keys,
            agents,
            sidebar,
            notices,
        })
    }

    /// The popup catalog; eonbase has none.
    fn popup_catalog(&self, inputs: &Inputs) -> managed_environment::PopupCatalog {
        self.display
            .popups
            .clone()
            .unwrap_or_else(|| managed_environment::PopupCatalog {
                input_lock: inputs.defaults.popups.input_lock.clone(),
                released_shortcuts: Default::default(),
                geometry: inputs.defaults.popups.geometry,
                entries: Vec::new(),
            })
    }
}

/// The `[bar]` settings for one window open, whose widgets both its bar and the quota readers
/// follow; a terminal window has no bar.
fn window_bar(
    mode: LaunchMode,
    parsed: &managed_environment::ParsedConfig,
    inputs: &Inputs,
) -> Result<managed_environment::Bar, String> {
    match mode {
        LaunchMode::Workspace => parsed.bar(&inputs.defaults),
        LaunchMode::Terminal => Ok(managed_environment::Bar {
            widgets: Vec::new(),
            load: inputs.defaults.bar_load,
            disk_path: None,
            gpu_interval_seconds: inputs.defaults.bar_gpu_interval_seconds,
        }),
    }
}

#[expect(clippy::too_many_arguments, reason = "one window launch")]
fn venus_command(
    inputs: &Inputs,
    venus: &Path,
    config: &Path,
    socket: &Path,
    mode: LaunchMode,
    terminal: &managed_environment::TerminalConfig,
    bar: &managed_environment::Bar,
    application_id: &str,
    decorations: bool,
    warning_close_last_tab: bool,
    animate_working_badge: bool,
    number_keys: bool,
) -> Command {
    let mut command = venus_process_command(inputs, venus, config, mode);
    if !decorations {
        command.arg("--no-decorations");
    }
    command
        .arg("--application-id")
        .arg(application_id)
        .arg("--background-opacity")
        .arg(terminal.background_opacity.to_string())
        .arg("--padding-color")
        .arg(terminal.padding_color.as_str());
    if terminal.background_blur {
        command.arg("--background-blur");
    }
    command
        .arg("--detect-local-hosts")
        .arg(terminal.detect_local_hosts.to_string());
    if let Some(color) = &terminal.cursor_trail_color {
        command.arg("--cursor-trail-color").arg(color);
    }
    if let Some(family) = &terminal.font_family {
        command.arg("--font-family").arg(family);
    }
    for family in &terminal.font_fallbacks {
        command.arg("--font-fallback").arg(family);
    }
    for (flag, value) in [
        (
            "--cursor-trail-duration-v1",
            terminal
                .cursor_trail_duration
                .map(|value| value.to_string()),
        ),
        (
            "--font-size",
            terminal.font_size.map(|value| value.to_string()),
        ),
        (
            "--line-height",
            terminal.line_height.map(|value| value.to_string()),
        ),
        ("--columns", terminal.columns.map(|value| value.to_string())),
        ("--rows", terminal.rows.map(|value| value.to_string())),
    ] {
        if let Some(value) = value {
            command.arg(flag).arg(value);
        }
    }
    let ui_default = &inputs.defaults.terminal.ui_font_family;
    command.env(UI_FONT_DEFAULT, ui_default);
    if terminal.ui_font_family != *ui_default {
        command.env(UI_FONT_FAMILY, &terminal.ui_font_family);
    } else {
        command.env_remove(UI_FONT_FAMILY);
    }
    if mode == LaunchMode::Workspace {
        if let Some(color) = &terminal.focus_color {
            command.arg("--focus-color").arg(color);
        }
        for (flag, width) in [
            ("--border-width", terminal.border_width),
            ("--focus-border-width", terminal.focus_border_width),
        ] {
            if let Some(width) = width {
                command.arg(flag).arg(width.to_string());
            }
        }
        let shown = |widget: &str| bar.widgets.iter().any(|name| name == widget);
        if shown("version") {
            command
                .arg("--eon-version")
                .arg(inputs.version)
                .arg("--eon-release-stage")
                .arg(inputs.release_stage.as_str());
        }
        if let Some(icon) = &inputs.icon {
            command.arg("--eon-icon").arg(icon);
        }
        let load = &bar.load;
        let levels = |command: &mut Command, chip: &str, levels: Levels| {
            for (level, value) in LEVELS.into_iter().zip(levels) {
                command
                    .arg(format!("--{chip}-{level}-percent"))
                    .arg(value.to_string());
            }
        };
        if shown("ram") {
            levels(&mut command, "ram", load.ram);
        }
        if shown("cpu") {
            levels(&mut command, "cpu", load.cpu);
            command
                .arg("--cpu-average-seconds")
                .arg(load.cpu_average_seconds.to_string())
                .arg("--cpu-temperature-warning-celsius")
                .arg(load.cpu_temperature_celsius[0].to_string())
                .arg("--cpu-temperature-critical-celsius")
                .arg(load.cpu_temperature_celsius[1].to_string());
        }
        if shown("gpu") {
            command
                .arg("--gpu-interval-seconds")
                .arg(bar.gpu_interval_seconds.to_string());
        }
        if shown("disk") {
            levels(&mut command, "disk", load.disk);
            if let Some(path) = &bar.disk_path {
                command.arg("--disk-path").arg(path);
            }
        }
        if bar.widgets.is_empty() {
            command.arg("--bar-empty");
        } else {
            for widget in &bar.widgets {
                command.arg("--bar-item").arg(widget);
            }
        }
        command
            .arg("--panel-heading")
            .arg(terminal.panel_heading.as_str())
            .arg("--pane-frames")
            .arg(terminal.pane_frames.to_string())
            .arg("--warning-close-last-tab")
            .arg(warning_close_last_tab.to_string())
            .arg("--animate-working-badge")
            .arg(animate_working_badge.to_string())
            .arg("--number-keys")
            .arg(number_keys.to_string())
            .arg("--workspace");
    }
    command.arg(socket);
    command
}

fn venus_process_command(
    inputs: &Inputs,
    venus: &Path,
    config: &Path,
    mode: LaunchMode,
) -> Command {
    let mut command = Command::new(venus);
    managed_environment::remove_agent_session(&mut command)
        .env_remove(TERMINAL_VARIABLE)
        .env_remove(TAB_VARIABLE)
        .env("EON_CONFIG_HOME", config);
    if mode == LaunchMode::Workspace
        && let Ok(launch) = &inputs.launch
    {
        let base = base_runtime_directory("eon");
        launch.native_window_environment(
            &mut command,
            config,
            &window_runtime_directory(&base),
            workspace::working_directory().ok().as_deref(),
        );
    } else {
        remove_inherited(&mut command, NEW_WINDOW_PREFIX);
        if mode == LaunchMode::Workspace
            && let Ok(executable) = env::current_exe()
        {
            command.env(NEW_WINDOW_EXECUTABLE, executable);
        }
    }
    command
}

/// Bound focus draining so a producer cannot hold up control requests.
const FOCUS_READ_BUDGET: usize = 512;

/// This presentation's last native focus, usable only after complete draining.
#[derive(Default)]
struct NativeFocus {
    focused: Option<bool>,
    terminal: Option<String>,
    report: Vec<u8>,
    usable: bool,
    ended: bool,
}

#[derive(Debug)]
enum FocusFailure {
    Invalid,
    Ended,
    Io(io::Error),
}

impl NativeFocus {
    fn poll(&mut self, stream: &UnixStream) -> Result<bool, FocusFailure> {
        self.usable = false;
        if self.ended {
            return Ok(false);
        }
        let result = self.read(stream);
        match &result {
            Ok(drained) => self.usable = *drained && self.focused.is_some(),
            Err(_) => {
                self.ended = true;
                self.focused = None;
                self.terminal = None;
            }
        }
        result
    }

    fn read(&mut self, stream: &UnixStream) -> Result<bool, FocusFailure> {
        use eon_workspace_protocol::current::{
            HEADER_BYTES, declared_focus_report_len, decode_focus_report,
        };
        let mut buffer = [0; 64];
        let mut budget = FOCUS_READ_BUDGET;
        while budget > 0 {
            let limit = buffer.len().min(budget);
            let count = match platform::read_available(stream, &mut buffer[..limit]) {
                Ok(0) => return Err(FocusFailure::Ended),
                Ok(count) => count,
                Err(error) if error.kind() == io::ErrorKind::WouldBlock => {
                    return Ok(self.report.is_empty());
                }
                Err(error) if error.kind() == io::ErrorKind::Interrupted => continue,
                Err(error) => return Err(FocusFailure::Io(error)),
            };
            budget -= count;
            for &byte in &buffer[..count] {
                self.report.push(byte);
                if self.report.len() >= HEADER_BYTES {
                    let size = declared_focus_report_len(&self.report)
                        .map_err(|_| FocusFailure::Invalid)?;
                    if self.report.len() == size {
                        let report =
                            decode_focus_report(&self.report).map_err(|_| FocusFailure::Invalid)?;
                        self.focused = Some(report.window_focused);
                        self.terminal = report.terminal;
                        self.report.clear();
                    }
                }
            }
        }
        Ok(false)
    }
}

const UI_FONT_DEFAULT: &str = "EON_VENUS_UI_FONT_DEFAULT";
const UI_FONT_FAMILY: &str = "EON_VENUS_UI_FONT_FAMILY";

struct PresentationProcess {
    child: Child,
    executable: PathBuf,
    arguments: Vec<OsString>,
    font_environment: Vec<(OsString, Option<OsString>)>,
    /// The name each terminal's Orbit admits to attach, read at spawn; none
    /// if it could not be read, which leaves every terminal unattached
    /// (EON-C11).
    name: Option<AttachName>,
    control: UnixStream,
    log: Arc<DiagnosticLog>,
    relay: Option<JoinHandle<()>>,
    retained_stderr: Option<OwnedFd>,
    reported: bool,
    /// This process's own reports; a replacement starts unknown.
    focus: NativeFocus,
}

impl PresentationProcess {
    /// Starts Venus and names it to `sessions` before it can learn of them
    /// (EON-C11).
    fn start(
        mut command: Command,
        admission: bool,
        snapshot: Option<Snapshot>,
        timeout: Duration,
        sessions: &mut [RunningSession],
        log: &Arc<DiagnosticLog>,
    ) -> Result<Self, String> {
        let deadline = Instant::now() + timeout;
        let (control, input) = UnixStream::pair()
            .map_err(|error| format!("cannot create Eon Desktop presentation control: {error}"))?;
        let output = input.try_clone().map_err(|error| {
            format!("cannot create Eon Desktop presentation return channel: {error}")
        })?;
        command
            .stdout(Stdio::from(OwnedFd::from(output)))
            .env(
                "EON_VENUS_PRESENTATION_CONTROL",
                if admission {
                    "stdin-ready-focus-v2"
                } else {
                    "stdin-focus-v2"
                },
            )
            .stdin(Stdio::from(OwnedFd::from(input)))
            .stderr(Stdio::piped());
        if env::var_os("RUST_BACKTRACE").is_none() {
            command.env("RUST_BACKTRACE", "1");
        }
        let executable = PathBuf::from(command.get_program());
        let arguments = command.get_args().map(OsStr::to_owned).collect();
        let font_environment = command
            .get_envs()
            .filter(|(key, _)| *key == UI_FONT_DEFAULT || *key == UI_FONT_FAMILY)
            .map(|(key, value)| (key.to_owned(), value.map(OsStr::to_owned)))
            .collect();
        let mut child = command
            .spawn()
            .map_err(|error| format!("cannot launch Eon Desktop: {error}"))?;
        // Command retains its Stdio handles; release them so child exit yields EOF.
        drop(command);
        log.record(&format!("Eon Desktop started: pid {}", child.id()));
        let name = AttachName::of(child.id())
            .inspect_err(|error| {
                log.note(&format!(
                    "Cannot let Eon Desktop attach to its terminals: {error}"
                ));
            })
            .ok();
        let stderr = child.stderr.take().expect("Eon Desktop stderr is piped");
        let retained_stderr = crate::update::serves_update()
            .then(|| stderr.as_fd().try_clone_to_owned().ok())
            .flatten();
        let mut process = Self {
            child,
            executable,
            arguments,
            font_environment,
            name,
            control,
            log: Arc::clone(log),
            relay: None,
            retained_stderr,
            reported: false,
            focus: NativeFocus::default(),
        };
        process.relay = Some(
            log.relay(stderr)
                .map_err(|error| format!("cannot relay Eon Desktop diagnostics: {error}"))?,
        );
        name_presentation(sessions, name, true, log);
        if admission {
            let not_ready = || format!("Venus was not ready within {timeout:.0?}");
            let result = (|| {
                let time_left = || {
                    deadline
                        .checked_duration_since(Instant::now())
                        .filter(|duration| !duration.is_zero())
                        .ok_or_else(not_ready)
                };
                if let Some(snapshot) = snapshot {
                    let bytes = eon_workspace_protocol::current::encode_response(
                        &Response::Snapshot(snapshot),
                    )
                    .map_err(|error| format!("cannot encode startup snapshot: {error}"))?;
                    let mut remaining = bytes.as_slice();
                    while !remaining.is_empty() {
                        bound_io(
                            &process.control,
                            process.control.set_write_timeout(Some(time_left()?)),
                        )
                        .map_err(|error| error.to_string())?;
                        match process.control.write(remaining) {
                            Ok(0) => {
                                return Err("Venus closed while receiving startup snapshot".into());
                            }
                            Ok(count) => remaining = &remaining[count..],
                            Err(error) if error.kind() == std::io::ErrorKind::Interrupted => {
                                continue;
                            }
                            Err(error)
                                if matches!(
                                    error.kind(),
                                    std::io::ErrorKind::WouldBlock | std::io::ErrorKind::TimedOut
                                ) =>
                            {
                                return Err(not_ready());
                            }
                            Err(error) => return Err(error.to_string()),
                        }
                    }
                }
                let mut ready = [0; 8];
                let mut remaining = &mut ready[..];
                while !remaining.is_empty() {
                    bound_io(
                        &process.control,
                        process.control.set_read_timeout(Some(time_left()?)),
                    )
                    .map_err(|error| error.to_string())?;
                    match process.control.read(remaining) {
                        Ok(0) => return Err("Venus closed before native startup admission; see its diagnostic in the supervisor output".into()),
                        Ok(count) => remaining = &mut remaining[count..],
                        Err(error) if error.kind() == std::io::ErrorKind::Interrupted => continue,
                        Err(error)
                            if matches!(
                                error.kind(),
                                std::io::ErrorKind::WouldBlock | std::io::ErrorKind::TimedOut
                            ) =>
                        {
                            return Err(not_ready());
                        }
                        Err(error) => return Err(error.to_string()),
                    }
                }
                if ready != *b"ready-v1" {
                    return Err("invalid Venus startup readiness response".into());
                }
                Ok(())
            })();
            if let Err(error) = result {
                stop(&mut process.child);
                return Err(format!("cannot admit Eon Desktop presentation: {error}"));
            }
        }
        bound_io(
            &process.control,
            process
                .control
                .set_write_timeout(Some(Duration::from_millis(250))),
        )
        .map_err(|error| format!("cannot bound Eon Desktop presentation control: {error}"))?;
        Ok(process)
    }

    /// Whether the child has exited, without reporting it or waiting for
    /// its relay; std keeps the status for `exited`.
    fn has_exited(&mut self) -> Result<bool, String> {
        self.try_wait().map(|status| status.is_some())
    }

    fn try_wait(&mut self) -> Result<Option<ExitStatus>, String> {
        self.child
            .try_wait()
            .map_err(|error| format!("cannot observe Eon Desktop: {error}"))
    }

    fn wait_for_exit(&mut self) -> Result<bool, String> {
        #[cfg(test)]
        if let Some(result) = tests::wait_for_presentation_exit(self) {
            return result;
        }
        let start = Instant::now();
        self.wait_for_exit_with(|| start.elapsed(), |_, duration| thread::sleep(duration))
    }

    fn wait_for_exit_with(
        &mut self,
        elapsed: impl Fn() -> Duration,
        mut pause: impl FnMut(&mut Self, Duration),
    ) -> Result<bool, String> {
        while !self.has_exited()? {
            let left = SESSION_CLEANUP_TIMEOUT.saturating_sub(elapsed());
            if left.is_zero() {
                return Ok(false);
            }
            pause(self, left.min(Duration::from_millis(25)));
        }
        Ok(true)
    }

    /// Reports how Eon Desktop exited, if it has, recording it once.
    fn exited(&mut self) -> Result<Option<ExitStatus>, String> {
        let status = self.try_wait()?;
        if let Some(status) = status
            && !self.reported
        {
            self.reported = true;
            // Let the relay copy Eon Desktop's last output ahead of its exit line.
            if let Some(relay) = self.relay.take() {
                let deadline = Instant::now() + Duration::from_secs(1);
                while !relay.is_finished() && Instant::now() < deadline {
                    thread::sleep(Duration::from_millis(10));
                }
            }
            self.log.record(&format!("Eon Desktop exited: {status}"));
        }
        Ok(status)
    }

    /// Reads this Venus's native focus reports, recording once when they fail.
    fn read_native_focus(&mut self) -> bool {
        let failure = match self.focus.poll(&self.control) {
            Ok(fresh) => return fresh,
            Err(FocusFailure::Invalid) => "Eon Desktop focus reports are invalid".to_owned(),
            // Reports end with an exited Venus, which is no failure.
            Err(FocusFailure::Ended) if matches!(self.child.try_wait(), Ok(Some(_))) => {
                return false;
            }
            Err(FocusFailure::Ended) => "Eon Desktop focus reports ended".to_owned(),
            Err(FocusFailure::Io(error)) => format!("Eon Desktop focus reports failed: {error}"),
        };
        self.log
            .record(&format!("{failure}; treating the window as unfocused"));
        false
    }

    fn is_native_peer(&self, peer: Option<(libc::pid_t, libc::uid_t)>) -> bool {
        peer.is_some_and(|(pid, uid)| {
            pid > 0
                && uid == effective_uid()
                && pid as u32 == self.child.id()
                && self.name.is_some_and(|name| {
                    AttachName::of(pid as u32).is_ok_and(|current| current == name)
                })
        })
    }

    /// Whether this Venus last reported that its native window has focus.
    fn viewing(&self) -> bool {
        self.focus.usable && self.focus.focused == Some(true)
    }

    fn present(&self) -> Result<(), String> {
        (&self.control)
            .write_all(b"present\n")
            .map_err(|error| format!("cannot signal Eon Desktop presentation: {error}"))
    }
}

impl Drop for PresentationProcess {
    fn drop(&mut self) {
        let _ = self.control.shutdown(Shutdown::Both);
        let _ = self.wait_for_exit();
        stop(&mut self.child);
        let _ = self.exited();
    }
}

pub fn configuration_directory() -> Result<PathBuf, String> {
    config_from(nonempty_environment_path)
}

pub(super) fn optional_configuration_directory() -> Result<Option<PathBuf>, String> {
    optional_config_from(nonempty_environment_path)
}

fn config_from(lookup: impl Fn(&str) -> Option<PathBuf>) -> Result<PathBuf, String> {
    optional_config_from(lookup)?.ok_or_else(|| {
        "EON_CONFIG_HOME is unset and XDG_CONFIG_HOME and HOME are unset or not absolute".into()
    })
}

fn optional_config_from(
    lookup: impl Fn(&str) -> Option<PathBuf>,
) -> Result<Option<PathBuf>, String> {
    lookup("EON_CONFIG_HOME")
        .or_else(|| xdg_path(lookup("XDG_CONFIG_HOME")).map(|path| path.join("eon")))
        .or_else(|| xdg_path(lookup("HOME")).map(|path| path.join(".config/eon")))
        .map(std::path::absolute)
        .transpose()
        .map_err(|error| format!("cannot resolve Eon configuration root: {error}"))
}

pub(super) fn prepare_configuration(path: &Path) -> Result<(), String> {
    fs::DirBuilder::new()
        .recursive(true)
        .mode(0o700)
        .create(path)
        .map_err(|error| format!("cannot create {}: {error}", path.display()))
}

pub(super) fn window_runtime_directory(base: &Path) -> PathBuf {
    nonempty_environment_path(super::windows::WINDOW_RUNTIME).unwrap_or_else(|| base.to_owned())
}

pub(super) fn base_runtime_directory(product: &str) -> PathBuf {
    nonempty_environment_path("EON_RUNTIME_DIR")
        .or_else(|| {
            xdg_path(nonempty_environment_path("XDG_RUNTIME_DIR")).map(|path| path.join(product))
        })
        .unwrap_or_else(|| platform::fallback_runtime_directory(product, effective_uid()))
}

fn xdg_path(path: Option<PathBuf>) -> Option<PathBuf> {
    path.filter(|path| path.is_absolute())
}

pub(super) fn prepare_runtime(path: &Path) -> Result<(), String> {
    fs::DirBuilder::new()
        .recursive(true)
        .mode(0o700)
        .create(path)
        .map_err(|error| {
            format!(
                "cannot create runtime directory {}: {error}",
                path.display()
            )
        })?;
    validate_owned_private_directory(path, "runtime directory")
}

pub(super) fn effective_uid() -> u32 {
    rustix::process::geteuid().as_raw()
}

struct GenerationCleanup<'a> {
    runtime: &'a Path,
    log: &'a DiagnosticLog,
    file: Option<PathBuf>, // Full Eon's record of Agent conversations.
    keep_metadata: std::cell::Cell<bool>,
}

impl<'a> GenerationCleanup<'a> {
    fn new(runtime: &'a Path, log: &'a DiagnosticLog, file: Option<PathBuf>) -> Self {
        Self {
            runtime,
            log,
            file,
            keep_metadata: std::cell::Cell::new(false),
        }
    }

    fn complete_stop(&self, control: &ControlListener, update: Option<&UpdateListener>) {
        let sockets = [Some(control.0.identity()), update.map(|s| s.0.identity())];
        if let Err(error) = crate::generation::recovery_stop::clear(self.runtime, sockets) {
            self.keep_metadata.set(true);
            self.log.note(&error);
        }
    }

    fn complete_startup_rollback(
        &self,
        pump: &mut StartPump,
        generation: &str,
        control: &ControlListener,
        update: Option<&UpdateListener>,
    ) {
        if pump.committed_checkpoint().is_some()
            && pump.durability.action_failure.is_none()
            && pump.durability.last_checkpoint_failure.is_none()
            && sessions::untracked_runs(
                self.runtime,
                LaunchMode::Workspace,
                generation,
                &[],
                Instant::now() + SESSION_CLEANUP_TIMEOUT,
            )
            .is_ok_and(|(runs, pending)| runs.is_empty() && pending == 0)
        {
            pump.fence_checkpoint();
            self.complete_stop(control, update);
        }
    }
}

impl Drop for GenerationCleanup<'_> {
    fn drop(&mut self) {
        // A pending Files host can outlive recovery and exit without another Stop.
        if let Err(error) = sessions::cleanup_retained_hosts(self.runtime) {
            self.log.note(&error);
        }
        if !self.keep_metadata.get()
            && let Err(error) = cleanup_metadata(self.runtime)
        {
            self.log.note(&error);
        }
        if let Some(file) = &self.file
            && let Err(error) = conversation::keep_tabs(file, &[], Duration::from_secs(1))
        {
            self.log.note(&format!("{AGENT_RECORD}: {error}"));
        }
    }
}

const AGENT_RECORD: &str = "cannot clean up the record of Agent conversations";

#[expect(clippy::too_many_arguments, reason = "take acquired resources")]
fn supervise(
    inputs: &Inputs,
    settings: WindowSettings,
    lifecycle_lock: LifecycleLock,
    namespace_lock: Option<super::generation::NamespaceLock<'_>>,
    base: &Path,
    runtime: &Path,
    display: &mut Option<OwnedFd>,
    child: &[OsString],
    directory: Option<PathBuf>,
    generation: &str,
    mode: LaunchMode,
    application_id: &str,
    decorations: bool,
    log: &Arc<DiagnosticLog>,
    start_timeout: Duration,
) -> Result<Option<i32>, String> {
    #[cfg(test)]
    crate::fixtures::assert_not_update_validator("supervisor launch resources");
    let build = current_generation(inputs)?;
    // Before any terminal starts, so a refusal ends nothing.
    let venus = &inputs.venus;
    let retained_identity = if mode == LaunchMode::Workspace {
        let identity =
            Identity::read(runtime).map_err(|error| format!("checkpoint-unavailable: {error}"))?;
        if let Some(identity) = &identity {
            identity.require_build(&build)?;
        }
        identity
    } else {
        None
    };
    let cleanup_deadline = Instant::now() + SESSION_CLEANUP_TIMEOUT;
    let (candidates, scan) =
        sessions::startup_candidates(runtime, mode, generation, cleanup_deadline)?;
    let recovered_identity = retained_identity.is_some();
    if mode == LaunchMode::Workspace && !recovered_identity {
        if !candidates.is_empty() || !scan.pending.is_empty() {
            return Err(format!(
                "lifetime {generation} has surviving terminals but no committed identity"
            ));
        }
        if crate::private_file::object(&runtime.join("recovery.checkpoint"))?.is_some() {
            return Err("no live recovery: checkpoint without a private identity".into());
        }
    }
    let root = runtime
        .parent()
        .and_then(Path::parent)
        .expect("generation runtime has a root");
    let lifecycle_created = lifecycle_lock.created;
    let _lifecycle_lock = lifecycle_lock;
    // A launch `--dir` gives t1 no pair (EON-C18).
    let pair = directory.is_none();
    let launch_directory = launch_directory(mode, &directory)?;
    if mode == LaunchMode::Workspace {
        workspace::validate_initial_directory(&launch_directory)?;
    }
    let config = settings.config.as_path();
    let terminal = &settings.display.terminal;
    let bar = &settings.display.bar;
    let startup_animation = settings.display.startup_animation.as_ref();
    // Full Eon only; eonbase has no poller and no sidebar (EON-C31).
    let mut attention = settings.sidebar.map(Attention::new);
    let popup_catalog = settings.popup_catalog(inputs);
    let mut failed_starts = sessions::FailedStarts::default();
    let acquired =
        sessions::acquire_runs(candidates, log.orbit_directory().ok(), cleanup_deadline)?;
    let identity = match retained_identity {
        Some(identity) => identity,
        None if mode == LaunchMode::Workspace => record_launcher(inputs, runtime)?,
        None => Identity::initial(generation, &build, None),
    };
    let recovery_header = (mode == LaunchMode::Workspace)
        .then(|| recovery::header(root, &identity))
        .transpose()?;
    let mut loaded = match &recovery_header {
        Some(header) if recovered_identity => Some(crate::checkpoint::recovery::Source::inspect(
            header, &build,
        )?),
        _ => None,
    };
    let pending_start = !scan.pending.is_empty();
    let (mut sessions, recovered_pair) =
        sessions::settle_recovered_sessions(runtime, acquired, cleanup_deadline, mode, scan)?;
    let fresh_session = sessions.is_empty() && !recovered_pair;
    if fresh_session {
        sessions::validate_terminal_directory(root, &launch_directory)?;
    }
    if fresh_session
        && mode == LaunchMode::Workspace
        && child.first().map_or(settings.uses_packaged_nu, |name| {
            managed_environment::is_packaged_nu(&inputs.managed, name)
        })
        && !managed_environment::executable(&inputs.managed.nu)
    {
        return Err(format!(
            "Cannot run packaged Nushell at {}. Reinstall Eon or choose another shell.",
            inputs.managed.nu.display()
        ));
    }
    let mut editor_sockets = Sockets::recover(runtime, &sessions, log);
    if recovered_identity && sessions.is_empty() {
        if pending_start {
            return Err("no live recovery: terminal start remains pending; retry after its outcome is known".into());
        }
        let detail = "no live recovery: no surviving terminal in this lifetime";
        let source = loaded
            .as_ref()
            .expect("retained workspace identity has a recovery source");
        if let Some(damage) = &source.damage
            && !matches!(damage, crate::checkpoint::recovery::Damage::Invalid(_))
        {
            return Err(format!(
                "{detail}; {} retained: {}; move the checkpoint aside before retrying Start if it cannot be made safe",
                runtime.join("recovery.checkpoint").display(),
                damage.detail()
            ));
        }
        if lifecycle_created && source.checkpoint.is_none() && source.damage.is_none() {
            // A provisioned identity with its first-ever lifecycle lock is
            // not a retired supervisor. A completed Stop necessarily had
            // that lock already, even when its CLI died before cleanup.
            loaded = None;
        } else {
            Snapshots::retire(runtime)
                .and_then(|()| source.retire(runtime))
                .and_then(|archive| {
                    if let Some(path) = archive
                        && let Some(crate::checkpoint::recovery::Damage::Invalid(reason)) =
                            &source.damage
                    {
                        log.note(&format!(
                            "preserved corrupt checkpoint {}: {reason}",
                            path.display()
                        ));
                    }
                    cleanup_metadata(runtime)
                })
                .map_err(|error| format!("{detail}; {} retained: {error}", runtime.display()))?;
            return Ok(None);
        }
    }
    let started_at = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map_err(|error| format!("cannot record supervisor start: {error}"))?
        .as_millis()
        .try_into()
        .map_err(|_| "supervisor start time exceeds Unix milliseconds")?;
    let window = Namespace { base, root }.window_id();
    let running = (mode == LaunchMode::Workspace)
        .then(|| Running::start(base.to_owned(), runtime, generation, Arc::clone(log)))
        .transpose()?;
    let workspace_ids = if mode == LaunchMode::Workspace {
        let range = if lifecycle_created {
            0
        } else {
            replacement_id_range(platform::boot_time)?
        };
        Some(workspace::IdAllocator::new(runtime.to_path_buf(), range)?)
    } else {
        None
    };
    if mode == LaunchMode::Workspace
        && let Err(error) = identity.project_launcher(runtime)
    {
        log.note(&error);
    }
    // Declared after the lifecycle lock and before the listener: teardown stays locked.
    let file = (mode == LaunchMode::Workspace).then(|| conversation::record(base, runtime));
    let metadata_cleanup = GenerationCleanup::new(runtime, log, file);
    if let Some(attention) = &mut attention {
        for session in &sessions {
            attention.recover(session.run_id());
        }
    }
    let scrollback = Snapshots::adopt(
        runtime,
        sessions.iter().map(|session| session.id.as_str()),
        log,
    );
    let control_listener = ControlListener::bind(&runtime.join("eon.sock"))?;
    // After the control listener, so it never outlives eon.sock; a failure
    // leaves only this window unable to update in place (EON-C11).
    let update_listener = if mode == LaunchMode::Workspace {
        UpdateListener::bind(runtime, log)
    } else {
        None
    };
    // Clients that connect while the first terminals start are held for the loop.
    let mut start_pump = control_listener.start_pump(Arc::clone(log));
    drop(namespace_lock);
    let recovering = mode == LaunchMode::Workspace && !sessions.is_empty();
    let (registry, mut registry_setup_error) = match (mode == LaunchMode::Workspace)
        .then(Registry::new)
        .transpose()
    {
        Ok(registry) => (registry, None),
        Err(error) => (None, Some(error)),
    };
    #[cfg(test)]
    let registry = registry.map(|mut registry| {
        if env::var_os("EON_C38_FAIL_WORKER").is_some() {
            registry.inject(Some(session_registry::Fault::WorkerSpawn));
        } else if env::var_os("EON_C38_OBSERVE_BUSY_RETRY").is_some() {
            registry.inject(Some(session_registry::Fault::ObserveBusyRetry));
        }
        registry
    });
    let (mut restored, recovered_registration) = match (loaded.take(), recovery_header) {
        (Some(source), Some(header)) => {
            let (workspaces, target) = recovery::open(
                &mut start_pump,
                source,
                header,
                runtime,
                &sessions,
                workspace_ids.as_ref().unwrap().clone(),
                registry.clone(),
                popup_catalog.clone(),
                &launch_directory,
            )?;
            (Some(workspaces), target)
        }
        (None, Some(header)) => {
            start_pump.open_checkpoint(header, None)?;
            (None, None)
        }
        _ => (None, None),
    };
    let mut registry_worker = match registry
        .as_ref()
        .map(|registry| session_registry::Worker::start(registry.clone()))
        .transpose()
    {
        Ok(worker) => worker,
        Err(error) => {
            registry_setup_error = Some(error);
            None
        }
    };
    if let (Some(members), Some(target)) = (&mut restored, recovered_registration) {
        members.queue_registration(&target);
    }
    let list_saved = restored
        .as_ref()
        .is_some_and(WorkspaceSet::has_saved_registrations);
    let initial_registration = if list_saved {
        Some(session_registry::Operation::List)
    } else if restored.is_none() {
        Some(session_registry::Operation::Register)
    } else {
        None
    };
    if !start_pump.checkpoint_stop_requested()
        && let (Some(operation), Some(worker)) = (initial_registration, &mut registry_worker)
        && let Err(error) = worker.submit(operation)
    {
        registry_setup_error = Some(error);
        registry_worker = None;
    }
    if !recovering && let Some(error) = registry_setup_error.take() {
        return Err(error.to_string());
    }
    let registration = if mode == LaunchMode::Workspace && !recovering {
        let starting = Runtime {
            venus: None,
            generation: generation.into(),
            created_build: identity.created_build.clone(),
            active_build: identity.active_build.clone(),
            terminal_inventory: Vec::new(),
            name: None,
            started_at,
            eon_version: inputs.version.into(),
            workspace_protocol: VERSION,
            component_report: inputs.component_report()?.to_owned(),
            sessions: Vec::new(),
            attach: Availability {
                available: false,
                reason: "session registration is pending".into(),
            },
            stop: Availability {
                available: true,
                reason: "generation-aware supervisor is starting".into(),
            },
            busy: None,
        };
        let (registration, shutdown_reply) = await_initial_registration(
            &control_listener,
            runtime,
            registry_worker
                .as_mut()
                .ok_or("session registry worker is unavailable")?,
            &starting,
        )?;
        let Some(registration) = registration else {
            start_pump.fence_checkpoint();
            metadata_cleanup.complete_stop(&control_listener, update_listener.as_ref());
            ShutdownReply::finish(
                (start_pump, update_listener, control_listener),
                shutdown_reply,
            );
            return Ok(Some(0));
        };
        Some(registration)
    } else {
        None
    };
    let startup_error = |detail: String| match &registration {
        Some(registration) => format!("{detail}; registered persistent_id=ps-{}", registration.id),
        None => detail,
    };
    let initial_endpoint = workspace::terminal_endpoint(runtime, 1);
    let initial_session_id = "terminal-1";
    let presentation_socket = if mode == LaunchMode::Workspace {
        runtime.join("eon.sock")
    } else {
        sessions.first().map_or_else(
            || initial_endpoint.clone(),
            |session| session.endpoint.clone(),
        )
    };
    let mut initial_venus = || {
        let mut command = venus_command(
            inputs,
            venus,
            config,
            &presentation_socket,
            mode,
            terminal,
            bar,
            application_id,
            decorations,
            settings.warning_close_last_tab,
            settings.animate_working_badge,
            settings.number_keys,
        );
        if let Some(display) = display.take() {
            command.env(
                super::launch_environment::WAYLAND_SOCKET,
                display.as_raw_fd().to_string(),
            );
            platform::inherit_for_child(&mut command, display);
        }
        command
    };
    // A client may wait already, so the look and the admission share one allowance (EON-C15).
    let looking = Instant::now();
    managed_environment::settle_session_path(&inputs.managed);
    let admission = PRESENTATION_ADMISSION_TIMEOUT.saturating_sub(looking.elapsed());
    let admitted = if start_pump.checkpoint_stop_requested() {
        None
    } else {
        let snapshot = if mode == LaunchMode::Workspace {
            let workspaces = if let Some(set) = &restored {
                set.clone()
            } else {
                WorkspaceSet::registered_pending(
                    registry.clone(),
                    registration.as_ref().unwrap().clone(),
                    workspace_ids.as_ref().unwrap().clone(),
                    launch_directory.clone(),
                    env::home_dir(),
                    popup_catalog.clone(),
                    pair,
                    |_, _| Ok(Default::default()),
                    |_| Ok(()),
                )
                .map_err(&startup_error)?
                .0
            };
            let mut snapshot = workspaces.snapshot();
            snapshot.generation = generation.into();
            snapshot.created_build = identity.created_build.clone();
            snapshot.active_build = identity.active_build.clone();
            if let Some(running) = &running {
                running.apply(
                    &mut snapshot,
                    WindowEntry {
                        window: window.clone(),
                        generation: generation.into(),
                        created_build: Some(identity.created_build.clone()),
                        active_build: Some(identity.active_build.clone()),
                        name: Some(workspaces.window_name()),
                        started_at: Some(started_at),
                        live_terminals: Some(
                            live_sessions(&sessions, Some(&workspaces)).count() as u16
                        ),
                        state: WindowState::Live,
                    },
                );
            }
            if let Some(attention) = &mut attention {
                // A starting window holds one workspace.
                let workspaces = [snapshot.clone()];
                attention.present(&mut snapshot, &workspaces, false, Instant::now());
            }
            Some(snapshot)
        } else {
            None
        };
        // Every run already here was recovered. If Venus cannot start, dropping
        // the leases leaves those runs available to the next supervisor.
        Some(
            PresentationProcess::start(
                initial_venus(),
                true,
                snapshot,
                admission,
                &mut sessions,
                log,
            )
            .map_err(&startup_error)?,
        )
    };
    let mut initial_child = if sessions.is_empty() {
        InitialPane::pending(child.to_vec())
    } else {
        if recovering && !child.is_empty() {
            log.note(
                "Eon recovered live terminals. The requested command was not run. From a terminal in the recovered window, use eon tab create --dir DIR -- COMMAND with the intended directory and command.",
            );
        }
        InitialPane::default()
    };
    let initialized = (|| {
        if sessions.is_empty() && (mode == LaunchMode::Terminal || recovered_pair) {
            failed_starts
                .prepare_claim(&initial_endpoint, generation, &sessions)
                .map_err(&startup_error)?;
            sessions.push(
                start_orbit(
                    &new_run_id(),
                    inputs,
                    config,
                    &initial_endpoint,
                    initial_session_id,
                    generation,
                    &launch_directory,
                    &initial_child.command,
                    mode == LaunchMode::Workspace,
                    None,
                    log,
                    // Starts after admission, which may have used most of its own deadline.
                    Instant::now() + start_timeout,
                    &mut failed_starts,
                    &mut |until| start_pump.wait(until),
                )
                .map_err(|error| startup_error(error.detail))?,
            );
            initial_child.started(initial_session_id);
        }
        let mut workspaces = if mode == LaunchMode::Workspace {
            Some(if let Some(set) = restored.take() {
                set
            } else {
                let (workspaces, unpaired) = WorkspaceSet::registered_pending(
                    registry.clone(),
                    registration.as_ref().unwrap().clone(),
                    workspace_ids.as_ref().unwrap().clone(),
                    launch_directory.clone(),
                    env::home_dir(),
                    popup_catalog.clone(),
                    pair,
                    |command, directory| {
                        managed_environment::prepare_popup_command(
                            command,
                            &inputs.managed,
                            directory,
                            config,
                            Some(runtime),
                            &inputs.defaults,
                            Some(log),
                        )
                    },
                    |operation| {
                        apply_session_operation(
                            inputs,
                            config,
                            log,
                            generation,
                            &mut sessions,
                            &mut failed_starts,
                            &mut start_pump,
                            &mut initial_child,
                            &mut editor_sockets,
                            operation,
                            PairStart::Fresh(startup_animation),
                            admitted
                                .as_ref()
                                .expect("fresh start has a presentation")
                                .name,
                            None,
                        )
                    },
                )
                .map_err(&startup_error)?;
                if let Some(detail) = unpaired {
                    log.record(&format!(
                        "t1 starts without its Files pair, at {}: {detail}",
                        launch_directory.display()
                    ));
                }
                workspaces
            })
        } else {
            None
        };
        if let Some(error) = registry_setup_error
            && let Some(workspaces) = &mut workspaces
        {
            workspaces.registration_unavailable(error.into_control());
        }
        Ok::<_, String>(workspaces)
    })();
    let boot_failure = start_pump.bootstrap_checkpoint_failure(registration.as_ref());
    let checkpoint_failed = boot_failure.is_some();
    let (workspaces, startup_failed) = match initialized {
        Ok(workspaces) => {
            if let Some(detail) = boot_failure {
                log.note(&detail);
            }
            start_pump.durability.action_failure = None;
            (workspaces, false)
        }
        Err(error) => {
            let error = boot_failure.unwrap_or(error);
            failed_starts.reap(log);
            if !failed_starts.running() && !start_pump.checkpoint_stop_requested() {
                start_pump.fence_checkpoint();
                if !recovering && sessions.is_empty() {
                    metadata_cleanup.complete_startup_rollback(
                        &mut start_pump,
                        generation,
                        &control_listener,
                        update_listener.as_ref(),
                    );
                }
                return Err(error);
            }
            log.note(&error);
            (None, true)
        }
    };
    let stop_requested = start_pump.checkpoint_stop_requested();
    let registration_pending = (!stop_requested && list_saved && registry_worker.is_some())
        .then_some(RegistryPending::List);
    let mut state = SupervisorState::assemble(
        Carried {
            registry_worker,
            registry_pending: registration_pending,
            started_at,
            window,
            running,
            component_generation: generation.to_owned(),
            created_build: identity.created_build,
            active_build: identity.active_build,
            application_id: application_id.into(),
            decorations,
            workspaces,
            sessions,
            failed_starts,
            start_pump,
            initial_child,
            initial_status: (!stop_requested && (startup_failed || checkpoint_failed)).then_some(1),
            stopping: if stop_requested {
                Some(StopReason::StopRequired)
            } else {
                startup_failed.then_some(StopReason::BootstrapFailure)
            },
            attention,
            scrollback,
            editor_sockets,
            log: Arc::clone(log),
        },
        &settings,
        mode,
        inputs,
        false,
    );
    state.venus = if startup_failed { None } else { admitted };
    // Terminals started after an admitted Venus spawned.
    state.name_presentation(true, None);
    if recovering && let Some(dir) = directory {
        state.recovered_launch = state.workspaces.as_ref().map(|set| RecoveredLaunch {
            workspace: set.snapshot().workspace,
            directory: dir,
            deadline: Instant::now() + SESSION_CLEANUP_TIMEOUT,
        });
    }

    service(
        inputs,
        config,
        &_lifecycle_lock,
        base,
        &metadata_cleanup,
        runtime,
        generation,
        mode,
        log,
        state,
        control_listener,
        update_listener,
        None,
        None,
    )
    .map(Some)
}

#[expect(clippy::too_many_arguments, reason = "separate lifecycle owners")]
fn service(
    inputs: &Inputs,
    config: &Path,
    lifecycle: &LifecycleLock,
    base: &Path,
    metadata_cleanup: &GenerationCleanup,
    runtime: &Path,
    generation: &str,
    mode: LaunchMode,
    log: &Arc<DiagnosticLog>,
    mut state: SupervisorState,
    control_listener: ControlListener,
    update_listener: Option<UpdateListener>,
    last: Option<eon_workspace_protocol::update::Outcome>,
    mut inherited: Option<update::InheritedPresentation>,
) -> Result<i32, String> {
    let root = runtime
        .parent()
        .and_then(Path::parent)
        .expect("generation runtime has a root");
    // An update hands the window over to this function without a start.
    managed_environment::settle_session_path(&inputs.managed);
    let mut preflight = update::PreflightState::with_last(last);
    let mut shutdown_reply = None;
    let status = loop {
        let result: Result<i32, String> = (|| {
            loop {
                state.poll_registry(inputs, config, runtime, generation);
                if state.stopping.is_none() {
                    reconcile(&mut state, inputs, config);
                }
                state.poll_pending_edits();

                // An incomplete Stop keeps its owner for a retry, even with no
                // tracked terminal left, such as a final close whose untracked
                // runs could not be acquired.
                if state.may_exit() {
                    // A natural last exit releases this build only after the actual
                    // owner has ruled out every untracked run. Crash recovery with
                    // no live acquisitions retains its separate diagnostic.
                    if mode == LaunchMode::Workspace
                        && sessions::untracked_runs(
                            runtime,
                            mode,
                            generation,
                            &[],
                            Instant::now() + SESSION_CLEANUP_TIMEOUT,
                        )
                        .is_ok_and(|(runs, pending)| runs.is_empty() && pending == 0)
                    {
                        complete_workspace_stop(
                            &mut state,
                            metadata_cleanup,
                            &control_listener,
                            update_listener.as_ref(),
                        );
                    }
                    return Ok(state.initial_status.unwrap_or(0));
                }

                if reap_presentation(&mut state, inputs, config)? && state.stopping.is_none() {
                    match mode {
                    LaunchMode::Workspace => log.note(&format!(
                        "Eon Desktop exited; terminals remain active. Run `eon window attach {}` to reconnect.",
                        super::windows::canonical_window_id(state.window.as_deref(), generation)
                    )),
                    LaunchMode::Terminal => log.note(&format!(
                        "Eon Desktop exited; terminal remains active. Run `eonbase attach {generation}` to reconnect."
                    )),
                }
                }

                // Like native presentation reaping, a wait error ends supervision.
                if let Some(presentation) = inherited.as_ref()
                    && presentation.exited().map_err(|error| error.to_string())?
                {
                    inherited.take();
                }
                state.poll_checkpoint_selection(Instant::now(), inputs);
                state.tend(
                    Instant::now(),
                    inherited.as_ref().map(update::InheritedPresentation::name),
                );
                state.forget_closed_tabs(base, runtime);
                // Also while an incomplete Stop waits, so the notice's confirmed
                // Quit retries it.
                if answer_detach_notice(&mut state, runtime, mode) {
                    if mode == LaunchMode::Workspace {
                        complete_workspace_stop(
                            &mut state,
                            metadata_cleanup,
                            &control_listener,
                            update_listener.as_ref(),
                        );
                    }
                    return Ok(state.initial_status.unwrap_or(0));
                }

                if let Some(listener) = &update_listener {
                    let owner = update::Owner {
                        lifecycle,
                        control: &control_listener,
                        inherited_attached: inherited.is_some(),
                    };
                    preflight.serve(
                        listener,
                        &mut state,
                        inputs,
                        Namespace { base, root },
                        runtime,
                        log,
                        Some(&owner),
                    );
                }

                // Clients held while a terminal started go first, in arrival order.
                let held = state.start_pump.next_held();
                let handle = |request, peer| {
                    let reply = dispatch(
                        request, &mut state, inputs, config, runtime, generation, peer,
                    );
                    if mode == LaunchMode::Workspace
                        && matches!(
                            &reply,
                            Dispatched::Stop(_, true)
                                | Dispatched::Reply(
                                    ControlResponse::Workspace(Response::Ended(_)),
                                    true
                                )
                        )
                    {
                        complete_workspace_stop(
                            &mut state,
                            metadata_cleanup,
                            &control_listener,
                            update_listener.as_ref(),
                        );
                    }
                    reply
                };
                let accepted = match held {
                    Some(client) => Ok(control_listener.serve_client(client, handle)),
                    None => control_listener.accept(handle),
                }?;
                state.end_turn(Instant::now());
                match accepted {
                    // A client that connects during the wait is served at once,
                    // so a key is decided on the screen it was sent for.
                    Accepted::None => {
                        #[cfg(test)]
                        tests::idle_entered();
                        let idle = idle();
                        let wait = state
                            .start_pump
                            .durability
                            .runnable_selection()
                            .map_or(idle, |deadline| {
                                idle.min(deadline.saturating_duration_since(Instant::now()))
                            });
                        control_listener.wait_for_client(wait, log);
                    }
                    // A readable listener wakes `wait_for_client` at once, so
                    // back off with a sleep instead of polling.
                    Accepted::Exhausted(detail) => {
                        log.note_once(&detail);
                        #[cfg(test)]
                        tests::exhausted_turned();
                        thread::sleep(idle());
                    }
                    Accepted::Shutdown(reply) => {
                        shutdown_reply = Some(reply);
                        return Ok(state.initial_status.unwrap_or(0));
                    }
                    Accepted::Replied => {}
                    Accepted::Subscribed(stream, subscriber) => {
                        state
                            .subscribers
                            .attach(stream, *subscriber, Instant::now());
                    }
                    Accepted::Deferred(stream) => {
                        if let Some(slot) = state
                            .edit_queues
                            .iter_mut()
                            .find_map(|q| q.streams.iter_mut().rev().find(|s| s.is_none()))
                        {
                            *slot = Some(stream);
                        } else if let Some(RegistryPending::Action {
                            stream: pending @ None,
                            ..
                        }) = &mut state.registry_pending
                        {
                            *pending = Some(stream);
                        }
                    }
                }
                // Do not starve the deferred launch under a steady stream of reads,
                // but honor already admitted clients (especially Stop) first.
                if !state.start_pump.has_deferred_clients() {
                    state.poll_recovered_launch(inputs, config, runtime, generation);
                }
            }
        })();
        state.failed_starts.reap(log);
        if !state.failed_starts.running() {
            break result;
        }
        ShutdownReply::finish((), shutdown_reply.take());
        if let Err(error) = result {
            log.note(&error);
        }
        state.stopping.get_or_insert(StopReason::StopRequired);
        thread::sleep(Duration::from_millis(25));
    };
    state.start_pump.fence_checkpoint();
    // Held clients read EOF with the listener, before shutdown replies, edits, preflight, Venus and notices close.
    state.start_pump = StartPump::default();
    let ControlListener(listener, pending) = control_listener;
    drop((update_listener, listener));
    // Stop, quit and the window's final close end every subscription.
    state.subscribers.end(generation);
    ShutdownReply::finish((), shutdown_reply);
    for q in state.edit_queues.drain(..) {
        fail_edits(q.streams, "window closed while waiting for Editor");
    }
    drop(preflight);
    pending.drain();
    if let Some(process) = state.venus.take() {
        drop(process);
    }
    if let Some(presentation) = inherited {
        presentation.close();
    }
    state.notices.close_and_wait(NOTICE_CLOSE_TIMEOUT);
    state.retain_popup_files(Instant::now());
    state.scrollback.remove_empty_root();
    status
}

fn await_initial_registration(
    listener: &ControlListener,
    runtime: &Path,
    worker: &mut session_registry::Worker,
    starting: &Runtime,
) -> Result<(Option<Registration>, Option<ShutdownReply>), String> {
    let mut stopping = false;
    loop {
        let accepted = listener.accept(|incoming, _peer| {
            // No Venus runs yet, so every client is the owner, admitted before
            // its frame is answered. The owner under "window" is never refused
            // here: this is the place a grant's admission (N1) will refuse.
            let (request, required) = match &incoming {
                Incoming::Stop(_) => (None, admission::STOP),
                Incoming::Request(request) => (
                    Some(request),
                    workspace::required_effects(&request.action, None),
                ),
            };
            if let Err(error) =
                admission::admit(Principal::Owner, request, required, TerminalAccess::Window)
            {
                return match &incoming {
                    Incoming::Stop(_) => Dispatched::Stop(stop_failure(error), false),
                    Incoming::Request(request) => {
                        Dispatched::Reply(refused(&request.action, error), false)
                    }
                };
            }
            match incoming {
                Incoming::Stop(target) if target == starting.generation => {
                    stopping = true;
                    let mode = LaunchMode::Workspace;
                    let until = Instant::now() + SESSION_CLEANUP_TIMEOUT;
                    let runs = acquire_for_stop(runtime, mode, &target, &[], None, until);
                    let result = runs.and_then(|(mut runs, pending)| {
                        let left = until.saturating_duration_since(Instant::now());
                        let stopped = stop_managed_sessions(&mut runs, left)?;
                        confirm_starts(pending)?;
                        Ok(stopped)
                    });
                    stop_reply(&target, result)
                }
                Incoming::Stop(_) => Dispatched::Stop(
                    stop_failure(failure(
                        "generation-mismatch",
                        "supervisor owns another generation",
                    )),
                    false,
                ),
                Incoming::Request(Request {
                    action:
                        Action::Workspace(
                            WorkspaceAction::InspectRuntime | WorkspaceAction::InspectPresentation,
                        ),
                    ..
                }) => Dispatched::Reply(
                    ControlResponse::Lifecycle(LifecycleResponse::Runtime(starting.clone())),
                    false,
                ),
                Incoming::Request(_) => Dispatched::Reply(
                    ControlResponse::Workspace(Response::Failure(failure(
                        "registry-busy",
                        "initial session registration is pending; no terminal has started",
                    ))),
                    false,
                ),
            }
        })?;
        if let Accepted::Shutdown(reply) = accepted {
            return Ok((None, Some(reply)));
        }
        if !stopping && let Some(result) = worker.poll() {
            return result
                .map(|mut r| (r.pop(), None))
                .map_err(|e| e.to_string());
        }
        thread::sleep(Duration::from_millis(25));
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum StopReason {
    BootstrapFailure,
    StopRequired,
}

/// `eon run -- COMMAND`'s command and the terminal that runs it (EON-C18):
/// terminal-1, or the first pane's number past a held terminal-1 (EON-C15).
#[derive(Clone, Debug, PartialEq)]
pub(super) struct InitialPane {
    pub(super) command: Vec<OsString>,
    target: InitialTarget,
}

#[derive(Clone, Debug, PartialEq)]
enum InitialTarget {
    /// A fresh window's first pane has not started.
    Pending,
    Running(String),
    /// The initial pane ended, with or without a status.
    Done,
}

impl Default for InitialPane {
    fn default() -> Self {
        Self {
            command: Vec::new(),
            target: InitialTarget::Running("terminal-1".into()),
        }
    }
}

impl InitialPane {
    pub(super) fn pending(command: Vec<OsString>) -> Self {
        Self {
            command,
            target: InitialTarget::Pending,
        }
    }

    /// What a checkpoint restores: ended once a status is recorded, pending while
    /// a command or the initial tab's first pane has not started, else terminal-1's.
    pub(super) fn restored(command: Vec<OsString>, initial_pending: bool, ended: bool) -> Self {
        let target = match (ended, !command.is_empty() || initial_pending) {
            (true, _) => InitialTarget::Done,
            (false, true) => InitialTarget::Pending,
            (false, false) => InitialTarget::Running("terminal-1".into()),
        };
        Self { command, target }
    }

    /// Whether restoring this pane, with no status recorded, could start the
    /// command again or record another terminal's status: export refuses then.
    pub(super) fn unrestorable(&self, initial_pending: bool, live: &[RunningSession]) -> bool {
        let tracked = |id: &str| live.iter().any(|session| session.id == id);
        let pending = !self.command.is_empty() || initial_pending;
        match &self.target {
            InitialTarget::Pending => !pending,
            InitialTarget::Running(id) if id == "terminal-1" => false,
            InitialTarget::Running(id) => pending || tracked(id) || tracked("terminal-1"),
            InitialTarget::Done => !self.command.is_empty() || tracked("terminal-1"),
        }
    }

    /// Whether a pane starting as `terminal` runs the initial command.
    fn starts(&self, terminal: &str) -> bool {
        self.target == InitialTarget::Pending || self.is(terminal)
    }

    fn started(&mut self, terminal: &str) {
        self.command.clear();
        self.target = InitialTarget::Running(terminal.into());
    }

    /// Whether `terminal` runs the initial command.
    pub(super) fn is(&self, terminal: &str) -> bool {
        matches!(&self.target, InitialTarget::Running(id) if id == terminal)
    }

    /// Ends the initial pane if `terminal` runs it, and says whether it did.
    fn finish(&mut self, terminal: &str) -> bool {
        self.is(terminal)
            .then(|| self.target = InitialTarget::Done)
            .is_some()
    }

    /// Retires a command whose initial-tab reservation has ended.
    fn retire_pending(&mut self) {
        self.command.clear();
        if self.target == InitialTarget::Pending {
            self.target = InitialTarget::Done;
        }
    }
}

struct RecoveredLaunch {
    workspace: String,
    directory: PathBuf,
    deadline: Instant,
}

struct SupervisorState {
    /// The tabs whose Agent conversations the record kept last.
    conversation_tabs: Vec<String>,
    recovered_launch: Option<RecoveredLaunch>,
    registry_worker: Option<session_registry::Worker>,
    registry_pending: Option<RegistryPending>,
    started_at: u64,
    window: Option<String>,
    running: Option<Running>,
    component_generation: String,
    created_build: String,
    active_build: String,
    application_id: String,
    decorations: bool,
    workspaces: Option<WorkspaceSet>,
    sessions: Vec<RunningSession>,
    failed_starts: sessions::FailedStarts,
    /// Serves the control socket while a terminal start waits (eon-pimct).
    start_pump: StartPump,
    venus: Option<PresentationProcess>,
    /// Last accepted presentation, retained across detach and failed reload.
    venus_path: Option<PathBuf>,
    initial_child: InitialPane,
    initial_status: Option<i32>,
    stopping: Option<StopReason>,
    quotas: Option<quota::Quotas>,
    /// Full Eon only; eonbase has no poller (EON-C31).
    attention: Option<Attention>,
    pane_labels: super::pane_labels::Labels,
    /// The window's `[agents]` settings, read when it started.
    agents: managed_environment::Agents,
    /// The detach notice; full Eon only shows one (EON-C8).
    notices: notification::Notices,
    /// Event subscribers and the stream they read (EON-C39).
    subscribers: Subscribers,
    /// Scrollback popups' private snapshots (EON-C10).
    scrollback: Snapshots,
    editor_sockets: Sockets,
    edit_queues: Vec<EditorQueue>,
    pair_dispatches: pair::Dispatches,
    pair_shown: HashSet<String>,
    pair_ya: Option<PathBuf>,
    visits: Vec<thread::JoinHandle<()>>,
    log: Arc<DiagnosticLog>,
}

/// What a supervisor brings to its state, as opposed to what `assemble`
/// recreates the same way for every start: a launch builds these while its
/// first terminals start, and an in-place Update's target restores them from
/// its checkpoint.
struct Carried {
    registry_worker: Option<session_registry::Worker>,
    registry_pending: Option<RegistryPending>,
    started_at: u64,
    window: Option<String>,
    running: Option<Running>,
    component_generation: String,
    created_build: String,
    active_build: String,
    application_id: String,
    decorations: bool,
    workspaces: Option<WorkspaceSet>,
    sessions: Vec<RunningSession>,
    failed_starts: sessions::FailedStarts,
    start_pump: StartPump,
    initial_child: InitialPane,
    initial_status: Option<i32>,
    stopping: Option<StopReason>,
    attention: Option<Attention>,
    scrollback: Snapshots,
    editor_sockets: Sockets,
    log: Arc<DiagnosticLog>,
}

impl SupervisorState {
    /// The one constructor of a supervisor's state: `carried`, and every
    /// other owner recreated from `settings`. A new field joins `Carried` or
    /// is recreated here.
    fn assemble(
        carried: Carried,
        settings: &WindowSettings,
        mode: LaunchMode,
        inputs: &Inputs,
        resumed: bool,
    ) -> Self {
        let Carried {
            registry_worker,
            registry_pending,
            started_at,
            window,
            running,
            component_generation,
            created_build,
            active_build,
            application_id,
            decorations,
            workspaces,
            sessions,
            failed_starts,
            start_pump,
            initial_child,
            initial_status,
            stopping,
            attention,
            scrollback,
            editor_sockets,
            log,
        } = carried;
        let pair_shown = shown_pairs(workspaces.as_ref());
        Self {
            recovered_launch: None,
            registry_worker,
            registry_pending,
            started_at,
            window,
            running,
            subscribers: Subscribers::new(&component_generation),
            component_generation,
            created_build,
            active_build,
            application_id,
            decorations,
            workspaces,
            sessions,
            failed_starts,
            start_pump,
            venus: None,
            venus_path: None,
            initial_child,
            initial_status,
            stopping,
            quotas: (mode == LaunchMode::Workspace).then(|| {
                let widgets = &settings.display.bar.widgets;
                if resumed {
                    quota::Quotas::resume(&inputs.codexbar, widgets)
                } else {
                    quota::Quotas::start(&inputs.codexbar, widgets)
                }
            }),
            attention,
            pane_labels: super::pane_labels::Labels::default(),
            agents: settings.agents,
            notices: notification::Notices::new(settings.notices),
            scrollback,
            editor_sockets,
            edit_queues: Vec::new(),
            pair_dispatches: pair::Dispatches::default(),
            pair_shown,
            pair_ya: inputs.managed.shell_bin.as_ref().map(|bin| bin.join("ya")),
            visits: Vec::new(),
            conversation_tabs: Vec::new(),
            log,
        }
    }

    /// Drops what a closed tab's Agent popup would reopen, in a later turn while
    /// an agent holds the record.
    fn forget_closed_tabs(&mut self, base: &Path, runtime: &Path) {
        let Some(workspaces) = &self.workspaces else {
            return;
        };
        if workspaces.tab_ids().eq(&self.conversation_tabs) {
            return;
        }
        let tabs: Vec<_> = workspaces.tab_ids().cloned().collect();
        let record = conversation::record(base, runtime);
        match conversation::keep_tabs(&record, &tabs, Duration::ZERO) {
            Err(error) if error.kind() == io::ErrorKind::WouldBlock => return,
            Err(error) => self.log.note_once(&format!("{AGENT_RECORD}: {error}")),
            Ok(()) => {}
        }
        self.conversation_tabs = tabs;
    }
}

/// Per-editor FIFO queue running live-Editor reuse RPCs off the loop thread (eon-gmk3d).
struct EditorQueue {
    endpoint: PathBuf,
    tx: std::sync::mpsc::Sender<workspace::EditReuse>,
    rx: std::sync::mpsc::Receiver<(workspace::EditReuse, Result<(), Failure>)>,
    streams: std::collections::VecDeque<Option<UnixStream>>,
}

#[cfg(test)]
fn pending_edit_queue() -> EditorQueue {
    let ((tx, _), (_, rx)) = (std::sync::mpsc::channel(), std::sync::mpsc::channel());
    EditorQueue {
        endpoint: PathBuf::new(),
        tx,
        rx,
        streams: Default::default(),
    }
}

fn enqueue_edit_reuse(
    queues: &mut Vec<EditorQueue>,
    reuse: workspace::EditReuse,
) -> Result<(), Failure> {
    let idx = match queues.iter().position(|q| q.endpoint == reuse.endpoint) {
        Some(idx) => idx,
        None => {
            let (tx, jobs) = std::sync::mpsc::channel::<workspace::EditReuse>();
            let (done, rx) = std::sync::mpsc::channel();
            let spawn = thread::Builder::new()
                .name("eon-editor-reuse".into())
                .spawn(move || {
                    while let Ok(r) = jobs.recv() {
                        let res =
                            editor::reuse(&r.endpoint, &r.file, &r.request_id, r.kind, &r.key);
                        if done.send((r, res)).is_err() {
                            break;
                        }
                    }
                });
            spawn.map_err(|e| failure("editor-unavailable", format!("Editor worker: {e}")))?;
            let (endpoint, streams) = (reuse.endpoint.clone(), Default::default());
            queues.push(EditorQueue {
                endpoint,
                tx,
                rx,
                streams,
            });
            queues.len() - 1
        }
    };
    queues[idx]
        .tx
        .send(reuse)
        .map_err(|_| failure("editor-unavailable", "Editor worker failed"))?;
    queues[idx].streams.push_back(None);
    Ok(())
}

fn fail_edits(streams: impl IntoIterator<Item = Option<UnixStream>>, detail: &str) {
    for stream in streams.into_iter().flatten() {
        let reply = Response::Failure(failure("editor-unavailable", detail));
        super::control::complete(stream, ControlResponse::Workspace(reply));
    }
}

fn shown_pairs(workspaces: Option<&WorkspaceSet>) -> HashSet<String> {
    workspaces
        .into_iter()
        .flat_map(WorkspaceSet::pairs)
        .filter(|(_, visible)| *visible)
        .map(|(session, _)| session.to_owned())
        .collect()
}

fn sync_pairs(
    workspaces: &WorkspaceSet,
    sessions: &[RunningSession],
    shown: &mut HashSet<String>,
    log: &DiagnosticLog,
) {
    shown.retain(|session| sessions.iter().any(|running| running.id == *session));
    for (session, visible) in workspaces.pairs() {
        if visible {
            shown.insert(session.to_owned());
        } else if shown.remove(session)
            && let Some(running) = sessions.iter().find(|running| running.id == session)
        {
            pair::quick_search_hidden(&pair::marker(&running.endpoint), Instant::now(), log);
        }
    }
}

#[expect(
    clippy::large_enum_variant,
    reason = "at most one admitted registry action owns its decoded request"
)]
enum RegistryPending {
    List,
    Recovery(String),
    Action {
        request: Request,
        stream: Option<UnixStream>,
        /// Admitted once, before the registry saw the request. Completion
        /// does not admit again; a grant's completion (N1) will.
        #[cfg_attr(
            not(test),
            expect(dead_code, reason = "N1 re-admits a grant's completion with it")
        )]
        principal: Principal,
    },
}

impl SupervisorState {
    fn mark_checkpoint_stop(&mut self) {
        if self.start_pump.checkpoint_stop_requested() {
            self.stopping = Some(StopReason::StopRequired);
        }
    }

    fn may_exit(&mut self) -> bool {
        self.terminals_finished() && self.stopping != Some(StopReason::StopRequired)
    }

    fn terminals_finished(&mut self) -> bool {
        self.failed_starts.reap(&self.log);
        self.sessions.iter().all(RunningSession::is_finished) && !self.failed_starts.running()
    }

    fn submit_recovery_registration(
        &mut self,
        target: String,
        operation: session_registry::Operation,
    ) -> Option<Failure> {
        let worker = self.registry_worker.as_mut()?;
        let members = self.workspaces.as_mut()?;
        // Consume this attempt even if the worker has already disconnected.
        let progress = members.registration_started(&target);
        let description = format!("{operation:?}");
        if let Err(error) = worker.submit(operation) {
            members.registered_recovery(&target, Err(error));
            if worker.is_idle() {
                self.registry_worker = None;
            }
            return None;
        }
        self.log.note(&format!(
            "recovered session {target}: registry worker accepted {description}"
        ));
        self.registry_pending = Some(RegistryPending::Recovery(target));
        Some(progress)
    }

    /// An explicit --dir on recovery waits for the original member's
    /// registration off the startup path. No registration retry is owned here.
    fn poll_recovered_launch(
        &mut self,
        inputs: &Inputs,
        config: &Path,
        runtime: &Path,
        generation: &str,
    ) {
        let Some(pending) = &self.recovered_launch else {
            return;
        };
        if self.stopping.is_some() {
            self.recovered_launch.take();
            return;
        }
        let target = self
            .workspaces
            .as_ref()
            .and_then(|set| set.snapshot_in(Some(&pending.workspace)).ok());
        let error = match target {
            None => Some(failure(
                "unknown-session",
                "recovered session is no longer live",
            )),
            Some(snapshot) => {
                let member = snapshot
                    .workspaces
                    .iter()
                    .find(|member| member.id == pending.workspace)
                    .expect("snapshot includes its own session");
                if member.persistent_id.is_some() {
                    // Navigation remains available while registering. It is
                    // not consent to retarget or switch this one-shot launch.
                    (snapshot.active_workspace != pending.workspace).then(|| {
                        failure(
                            "session-changed",
                            "the recovered session is no longer shown",
                        )
                    })
                } else {
                    if member
                        .registration_error
                        .as_ref()
                        .is_some_and(|error| error.code == "registry-busy")
                        && self.registry_worker.is_some()
                        && Instant::now() < pending.deadline
                    {
                        return;
                    }
                    Some(member.registration_error.clone().unwrap_or_else(|| {
                        failure(
                            "session-registry",
                            "recovered session has no confirmed registration",
                        )
                    }))
                }
            }
        };
        let pending = self.recovered_launch.take().expect("one pending launch");
        let error = error.or_else(|| {
            let request = Request {
                consent: None,
                id: request_id(),
                caller: None,
                action: Action::LaunchTab {
                    directory: pending.directory.as_os_str().as_bytes().to_vec(),
                    argv: Vec::new(),
                    focus: true,
                },
            };
            match dispatch_expected(
                Incoming::Request(request),
                Principal::Owner,
                self,
                inputs,
                config,
                runtime,
                generation,
                Some(&pending.workspace),
            ) {
                Dispatched::Reply(ControlResponse::Workspace(Response::Failure(error)), _) => {
                    Some(error)
                }
                _ => None,
            }
        });
        if let Some(error) = error {
            self.log.note(&format!(
                "Cannot open launch --dir tab at {} ({}): {}",
                pending.directory.display(),
                error.code,
                error.detail
            ));
        }
    }

    fn poll_registry(&mut self, inputs: &Inputs, config: &Path, runtime: &Path, generation: &str) {
        if self.registry_pending.is_none()
            && self.stopping.is_none()
            && !self.start_pump.durability.sync_pending()
            && self.start_pump.durability.recovery_retry.is_none()
            && self.registry_worker.is_some()
            && let Some((target, operation)) = self
                .workspaces
                .as_ref()
                .and_then(WorkspaceSet::next_registration)
        {
            self.submit_recovery_registration(target, operation);
        }
        let Some(result) = self
            .registry_worker
            .as_mut()
            .and_then(|worker| worker.poll())
        else {
            return;
        };
        match self.registry_pending.take() {
            Some(RegistryPending::List) if self.stopping.is_none() => {
                if let Err(error) = &result {
                    self.log.note(&format!(
                        "cannot list recovered session registrations: {error}"
                    ));
                }
                if let Some(members) = &mut self.workspaces {
                    members.restore_registrations(
                        result.map_err(session_registry::Failure::into_control),
                    );
                }
            }
            Some(RegistryPending::Recovery(target)) if self.stopping.is_none() => {
                let result = result.map(|mut records| records.pop());
                if let Some(workspaces) = &mut self.workspaces {
                    let registration = result
                        .as_ref()
                        .ok()
                        .and_then(|r| r.as_ref())
                        .map(|r| r.id.clone());
                    workspaces.registered_recovery(&target, result);
                    if let Some(id) = registration
                        && let Err(error) = self.commit_observed_topology(inputs, true)
                    {
                        let revision = error.unconfirmed_revision();
                        self.start_pump.durability.report_failure(
                            structural::persistence_error(error, vec![], vec![], vec![id], vec![]),
                            revision,
                        );
                    }
                }
            }
            Some(RegistryPending::Action {
                request, stream, ..
            }) => {
                if let Some(workspaces) = &mut self.workspaces {
                    workspaces.release_registration(&request.id);
                }
                let result = result.map(|mut records| records.pop());
                // A completion is a turn of its own. Reconciliation can
                // admit Stop while saving an observed terminal exit.
                if self.stopping.is_none() && matches!(result, Ok(Some(_))) {
                    reconcile(self, inputs, config);
                }
                let reply = match result {
                    Ok(Some(registration)) if self.stopping.is_none() => {
                        let capture = capture_reads(self, inputs, Some(generation));
                        self.start_pump.arm(capture);
                        let reply = structural::dispatch(
                            request.clone(),
                            self,
                            inputs,
                            config,
                            runtime,
                            generation,
                            Some(registration),
                        );
                        self.start_pump.disarm();
                        if let Some(workspaces) = &mut self.workspaces {
                            workspaces.remember_registration(&request.id);
                        }
                        reply.0
                    }
                    result => {
                        let error = match result {
                            Err(error) => {
                                if (error.reserved_id.is_some()
                                    || error.publication
                                        == session_registry::Publication::Uncertain)
                                    && let Some(workspaces) = &mut self.workspaces
                                {
                                    workspaces.remember_registration(&request.id);
                                }
                                error.into_control()
                            }
                            Ok(None) => failure("unknown-session", "registered session is missing"),
                            Ok(Some(_)) => {
                                if let Some(workspaces) = &mut self.workspaces {
                                    workspaces.remember_registration(&request.id);
                                }
                                failure("stop-incomplete", "window is stopping")
                            }
                        };
                        ControlResponse::Workspace(Response::Failure(error))
                    }
                };
                self.serve_subscribers(Instant::now());
                if let Some(stream) = stream {
                    super::control::complete(stream, reply);
                }
            }
            _ => {}
        }
    }

    /// Completes finished off-loop Editor reuses and drops idle per-editor workers.
    fn poll_pending_edits(&mut self) {
        let mut finished = Vec::new();
        self.edit_queues.retain_mut(|q| {
            loop {
                match q.rx.try_recv() {
                    Ok((r, outcome)) => {
                        finished.push((r, q.streams.pop_front().flatten(), outcome));
                    }
                    Err(std::sync::mpsc::TryRecvError::Empty) => return !q.streams.is_empty(),
                    Err(std::sync::mpsc::TryRecvError::Disconnected) => {
                        fail_edits(q.streams.drain(..), "Editor worker failed");
                        return false;
                    }
                }
            }
        });
        for (reuse, stream, outcome) in finished {
            let reply = outcome
                .and_then(|()| {
                    if self.stopping.is_some() {
                        return Err(failure("stop-incomplete", "window is stopping"));
                    }
                    let missing = || failure("editor-unavailable", "Editor is no longer live");
                    let ws = self.workspaces.as_mut().ok_or_else(missing)?;
                    ws.finish_edit_reuse(&reuse, |op| match op {
                        SessionOperation::Stop(id) => {
                            stop_owned_session(&mut self.sessions, &id, &self.log).map(|_| ())
                        }
                        other => unreachable!("finish_edit_reuse only stops popups: {other:?}"),
                    })?;
                    self.defer_checkpoint_selection(Instant::now());
                    self.workspace_snapshot_in(Some(&reuse.workspace))
                })
                .map_or_else(Response::Failure, |snapshot| Response::Edited {
                    snapshot,
                    target: TargetId::Popup(reuse.popup),
                });
            self.serve_subscribers(Instant::now());
            if let Some(stream) = stream {
                super::control::complete(stream, ControlResponse::Workspace(reply));
            }
        }
    }

    /// The name the running Venus attaches by (EON-C11).
    fn presentation_name(&self) -> Option<AttachName> {
        self.venus.as_ref().and_then(|venus| venus.name)
    }

    /// Names the running Venus to each terminal not yet named to it.
    fn name_presentation(&mut self, wait: bool, inherited: Option<AttachName>) {
        let venus = self.presentation_name().or(inherited);
        name_presentation(&mut self.sessions, venus, wait, &self.log);
    }

    /// This full-Eon window as EON-C23's `this` entry describes it.
    fn this_window(&self) -> Option<WindowEntry> {
        Some(WindowEntry {
            window: self.window.clone(),
            generation: self.component_generation.clone(),
            created_build: Some(self.created_build.clone()),
            active_build: Some(self.active_build.clone()),
            name: Some(self.workspaces.as_ref()?.window_name()),
            started_at: Some(self.started_at),
            live_terminals: Some(
                live_sessions(&self.sessions, self.workspaces.as_ref()).count() as u16,
            ),
            state: WindowState::Live,
        })
    }

    /// What this window's detach notice says (EON-C8).
    fn notice_window(&self) -> Option<notification::NoticeWindow> {
        self.this_window()
            .map(|this| notification::NoticeWindow::new(&this))
    }

    /// Shows the detach notice while a terminal or picker still runs (EON-C8).
    fn show_detach_notice(&mut self, unclean: bool) {
        if self.sessions.iter().any(|session| !session.is_finished())
            && let Some(mut window) = self.notice_window()
        {
            window.unclean = unclean;
            self.notices.show(window, &self.application_id, &self.log);
        }
    }

    /// Native focus is Venus-owned; topology and liveness remain Runtime-owned.
    fn keyboard_focus(&self) -> Focus {
        let native = self
            .venus
            .as_ref()
            .filter(|venus| venus.focus.usable)
            .map(|venus| &venus.focus);
        let window_focused = native.and_then(|focus| focus.focused);
        let target = if window_focused == Some(true) {
            native
                .and_then(|focus| focus.terminal.as_deref())
                .and_then(|terminal| self.workspaces.as_ref()?.focused_target(terminal))
                .filter(|target| {
                    self.sessions
                        .iter()
                        .any(|session| session.id == target.terminal && !session.is_finished())
                })
        } else {
            None
        };
        Focus {
            window_focused,
            target,
        }
    }

    /// The shown workspace with its quotas and attention.
    fn workspace_snapshot(&mut self) -> Option<Snapshot> {
        self.workspaces.as_ref()?;
        self.workspace_snapshot_in(None).ok()
    }

    fn workspace_snapshot_in(&mut self, workspace: Option<&str>) -> Result<Snapshot, Failure> {
        let workspaces = self
            .workspaces
            .as_ref()
            .ok_or_else(|| failure("session-unavailable", "eonbase has no Eon session"))?;
        if !workspaces.has_sessions() {
            return Err(failure(
                "generation-ending",
                "the window's last terminal ended",
            ));
        }
        // An accepted action may remove its caller's workspace.
        let mut snapshot = workspaces.snapshot_in(workspace).or_else(|error| {
            if error.code == "unknown-session" {
                workspaces.snapshot_in(None)
            } else {
                Err(error)
            }
        })?;
        if let (Some(running), Some(this)) = (&self.running, self.this_window()) {
            running.apply(&mut snapshot, this);
        }
        self.pane_labels.present(&mut snapshot, workspaces.home());
        if let Some(quotas) = &self.quotas {
            quotas.apply(&mut snapshot);
        }
        if let Some(attention) = &mut self.attention {
            attention.present(
                &mut snapshot,
                &workspaces.snapshots(),
                self.venus
                    .as_ref()
                    .is_some_and(PresentationProcess::viewing),
                Instant::now(),
            );
        }
        snapshot.generation = self.component_generation.clone();
        snapshot.created_build = self.created_build.clone();
        snapshot.active_build = self.active_build.clone();
        self.project_checkpoint_failure(&mut snapshot);
        snapshot.busy = self.busy(None);
        snapshot.focus = Some(self.keyboard_focus());
        Ok(snapshot)
    }

    fn project_checkpoint_failure(&self, snapshot: &mut Snapshot) {
        let Some(mut failure) = self.start_pump.durability.last_checkpoint_failure.clone() else {
            return;
        };
        let saved = self.start_pump.committed_checkpoint();
        let unsaved: Vec<_> = snapshot
            .workspaces
            .iter()
            .filter(|member| {
                member
                    .persistent_id
                    .as_deref()
                    .and_then(eon_workspace_protocol::ids::persistent_session)
                    .is_some_and(|id| {
                        !saved.is_some_and(|checkpoint| {
                            checkpoint.core.sessions.iter().any(|s| {
                                s.id == member.id && s.persistent_id.as_deref() == Some(id)
                            })
                        }) || (self.start_pump.durability.sync_pending()
                            && failure.checkpoint.as_ref().is_some_and(|effect| {
                                effect
                                    .registrations
                                    .iter()
                                    .any(|registered| registered == id)
                            }))
                    })
            })
            .map(|member| member.id.as_str())
            .collect();
        if !unsaved.is_empty() {
            failure.detail = format!(
                "Session registration not saved to the workspace checkpoint ({}). {}",
                unsaved.join(", "),
                failure.detail
            );
            failure.detail.truncate(
                failure
                    .detail
                    .floor_char_boundary(eon_workspace_protocol::current::MAX_DETAIL_BYTES),
            );
        }
        snapshot.checkpoint_failure = Some(failure);
    }

    /// The window's busy terminals without `exclude`, derived from the
    /// poller's cached replies; eonbase has none (EON-C11).
    fn busy(&self, exclude: Option<&str>) -> Option<BusyTerminals> {
        self.busy_at(exclude, Instant::now())
    }

    /// [`Self::busy`] as the poller's cached replies stand at `now`.
    fn busy_at(&self, exclude: Option<&str>, now: Instant) -> Option<BusyTerminals> {
        let (Some(attention), Some(workspaces)) = (&self.attention, &self.workspaces) else {
            return None;
        };
        let mut snapshots = workspaces.snapshots();
        for snapshot in &mut snapshots {
            self.pane_labels.present(snapshot, workspaces.home());
        }
        Some(attention.busy(&snapshots, &self.sessions, exclude, now))
    }

    fn settle_paneless(&mut self, tabs: &[String], close_idle: bool) -> Vec<String> {
        let (Some(workspaces), Some(attention)) = (&mut self.workspaces, &self.attention) else {
            return Vec::new();
        };
        let now = Instant::now();
        workspaces.settle_paneless(tabs, close_idle, |id, entry| {
            self.sessions
                .iter()
                .find(|run| run.id == id)
                .is_none_or(|run| attention.is_busy(run, Some(entry), now))
        })
    }

    /// The window now as EON-C39 projects it: every workspace prepared as
    /// an inspection prepares it, with the same `viewing`, so a subscriber
    /// never makes a raise seen that Inspect would not, and every busy
    /// terminal without EONW's bound. Eonbase has none.
    fn projection(&mut self) -> Option<Projection> {
        let workspaces = self.workspaces.as_ref()?;
        if !workspaces.has_sessions() {
            return None;
        }
        let viewing = self
            .venus
            .as_ref()
            .is_some_and(PresentationProcess::viewing);
        let now = Instant::now();
        let every = workspaces.snapshots();
        let mut prepared = Vec::with_capacity(every.len());
        for own in &every {
            let mut snapshot = workspaces.snapshot_in(Some(&own.workspace)).ok()?;
            if let (Some(running), Some(this)) = (&self.running, self.this_window()) {
                running.apply(&mut snapshot, this);
            }
            self.pane_labels.present(&mut snapshot, workspaces.home());
            if let Some(attention) = &mut self.attention {
                attention.present(&mut snapshot, &every, viewing, now);
            }
            snapshot.generation = self.component_generation.clone();
            snapshot.created_build = self.created_build.clone();
            snapshot.active_build = self.active_build.clone();
            self.project_checkpoint_failure(&mut snapshot);
            prepared.push(snapshot);
        }
        let busy = match &self.attention {
            Some(attention) => {
                let mut labelled = every;
                for snapshot in &mut labelled {
                    self.pane_labels.present(snapshot, workspaces.home());
                }
                attention.busy_terminals(&labelled, &self.sessions, now)
            }
            None => Vec::new(),
        };
        Some(Projection::new(&prepared, busy))
    }

    /// Removes private popup files after their terminals end (EON-C10).
    fn retain_popup_files(&mut self, now: Instant) {
        self.scrollback.retain(
            |terminal, uncertain| {
                self.sessions
                    .iter()
                    .any(|session| session.id == terminal && !session.is_finished())
                    || uncertain.is_some_and(sessions::launch_record_remains)
            },
            &self.log,
        );
        self.editor_sockets.retain(&self.sessions, now, &self.log);
    }

    fn reap_visits(&mut self) {
        for worker in self.visits.extract_if(.., |worker| worker.is_finished()) {
            let _ = worker.join();
        }
    }

    fn settle_initial_reservation(&mut self) {
        if let Some(set) = &mut self.workspaces
            && !set.settle_initial_reservation()
            && !matches!(
                self.start_pump.durability.initial_retry,
                durability::InitialRetry::AwaitingPane
            )
        {
            self.initial_child.retire_pending();
        }
    }

    /// The loop turn's work before its control request: follows the window's
    /// terminals, focus and attention. The turn publishes it to subscribers
    /// once, with its action's change (EON-C39).
    fn tend(&mut self, now: Instant, inherited: Option<AttachName>) {
        self.settle_initial_reservation();
        self.failed_starts.reap(&self.log);
        managed_environment::note_desktop_locale(&self.log);
        self.pair_dispatches.reap();
        self.reap_visits();
        // Read first, so attention this turn sees the latest native focus.
        if let Some(venus) = &mut self.venus {
            venus.read_native_focus();
        }
        self.retain_popup_files(now);
        if self.stopping.is_none() {
            sessions::drain_given_up_requests(&mut self.sessions);
            // The backstop for a naming that failed or came late.
            self.name_presentation(false, inherited);
            self.follow_attention();
            if let Some(running) = &mut self.running {
                running.tick(now, || {
                    (
                        self.workspaces
                            .as_ref()
                            .expect("full Eon has a workspace")
                            .window_name(),
                        live_sessions(&self.sessions, self.workspaces.as_ref()).count() as u16,
                    )
                });
            }
            if let Some(workspaces) = &self.workspaces {
                self.pane_labels.reconcile(&workspaces.pane_sessions());
                sync_pairs(workspaces, &self.sessions, &mut self.pair_shown, &self.log);
                // Follow startup and pending leaves through the pair's fzf
                // readiness and exit (EON-C18).
                if pair::any_pending() {
                    let mut live = Vec::new();
                    for (session, shown) in workspaces.pairs() {
                        if let Some(running) =
                            self.sessions.iter_mut().find(|item| item.id == session)
                        {
                            let step = pair::drive_leave(running, now, &self.log);
                            if shown && step == Some(pair::LeaveStep::Reopen) {
                                let (ya, log) = (self.pair_ya.as_deref(), &self.log);
                                self.pair_dispatches.show(ya, &running.endpoint, log);
                            }
                            live.push(pair::marker(&running.endpoint));
                        }
                    }
                    pair::retain_live(workspaces.runtime_directory(), &live, &self.log);
                }
            }
        } else {
            self.pane_labels.reconcile(&[]);
        }
    }

    /// Ends a loop turn: publishes its changes to subscribers, unless the
    /// turn's action already did, after it was applied and before its reply
    /// (EON-C39). So a turn publishes once, attention the poller applied
    /// included.
    fn end_turn(&mut self, now: Instant) {
        if !self.subscribers.take_served() {
            self.serve_subscribers(now);
            self.subscribers.take_served();
        }
    }

    /// Publishes the changes since it last ran to the replay log and active
    /// subscribers without waiting. Before the first subscription it does
    /// nothing (EON-C39). While a Stop is incomplete it publishes nothing but
    /// still writes, and ends subscribers that hung up or went too slow.
    fn serve_subscribers(&mut self, now: Instant) {
        if self.stopping.is_some() {
            self.subscribers.maintain(now);
        } else if self.subscribers.is_tracking()
            && let Some(projection) = self.projection()
        {
            self.subscribers.turn(projection, now);
        }
    }

    /// Follows focus, then polls program status, between control requests
    /// and never inside one (EON-C31).
    fn follow_attention(&mut self) {
        let (Some(attention), Some(workspace)) = (&mut self.attention, &self.workspaces) else {
            return;
        };
        let snapshots = workspace.snapshots();
        let (targets, focus) = attention::targets(&snapshots);
        attention.observe(
            focus,
            self.venus
                .as_ref()
                .is_some_and(PresentationProcess::viewing),
        );
        attention.poll(&targets, &mut self.sessions, Instant::now());
        attention.retain(&targets, &self.sessions);
        attention.take_notifications(&targets, |target, kind, dispatch| {
            self.notices
                .attention(kind, &self.application_id, &self.log, dispatch, |names| {
                    target.notice_location(&snapshots, names)
                });
        });
    }
}

fn report_session_end(result: Result<(), Failure>, context: &str, log: &DiagnosticLog) {
    if let Err(error) = result {
        // Reap-path workspace errors must not end the supervisor or other tabs (EON-C8).
        log.note(&format!("{context} ({}): {}", error.code, error.detail));
    }
}

/// The line that records a terminal's end, including signal numbers for
/// signalled programs and Orbit's exit status or signal when Orbit exited
/// without publishing its result.
fn session_end_line(session: &RunningSession, status: i32) -> String {
    match session.end() {
        Some(sessions::SessionEnd::Managed(_, ProcessOutcome::Signal(signal))) => format!(
            "terminal {} ended with status {} (signal {signal})",
            session.id,
            sessions::outcome_status(ProcessOutcome::Signal(signal)),
        ),
        Some(sessions::SessionEnd::OwnerLost(Some(ProcessOutcome::ExitCode(code)))) => format!(
            "terminal {} ended without a terminal result (Orbit status {code}); Orbit exited without publishing a terminal result{}",
            session.id,
            session.orbit_log_suffix(),
        ),
        Some(sessions::SessionEnd::OwnerLost(Some(ProcessOutcome::Signal(signal)))) => format!(
            "terminal {} ended without a terminal result (Orbit signal {signal}, status {}); Orbit exited without publishing a terminal result{}",
            session.id,
            sessions::outcome_status(ProcessOutcome::Signal(signal)),
            session.orbit_log_suffix(),
        ),
        Some(sessions::SessionEnd::OwnerLost(None)) => format!(
            "terminal {} ended with unknown status; Orbit exited without publishing a terminal result{}",
            session.id,
            session.orbit_log_suffix(),
        ),
        Some(sessions::SessionEnd::Managed(_, ProcessOutcome::ExitCode(_))) | None => {
            format!("terminal {} ended with status {status}", session.id)
        }
    }
}

/// Notes once that a terminal which cannot be stopped or reconciled stays in
/// its tab for a retry.
fn report_kept_terminal(session: &mut RunningSession, log: &DiagnosticLog, error: &str) {
    if session.record_reap_failure() {
        log.note(&format!(
            "terminal {} stays in its tab {}: {error}{}",
            session.id,
            if session.stop_failed() {
                "after a failed stop"
            } else {
                "until its end reconciles"
            },
            session.orbit_log_suffix()
        ));
    }
}

#[cfg(test)]
fn reap_finished_sessions(state: &mut SupervisorState, inputs: &Inputs, config: &Path) {
    reap_finished_sessions_at(state, inputs, config, Instant::now());
}

fn reap_finished_sessions_at(
    state: &mut SupervisorState,
    inputs: &Inputs,
    config: &Path,
    now: Instant,
) {
    let mut index = 0;
    let mut paneless = Vec::new();
    let mut before = None;
    while index < state.sessions.len() {
        let session = &mut state.sessions[index];
        let finished = match session_finished_at(session, now) {
            // A terminal that cannot be reconciled, after a failed Stop or an
            // exit of its own, stays in its tab for a retry and must not end
            // the supervisor or other tabs (EON-C8).
            Err(error) => {
                report_kept_terminal(session, &state.log, &error);
                None
            }
            Ok(finished) => finished,
        };
        if let Some(code) = finished {
            let generation = state.component_generation.clone();
            let capture = capture_reads(state, inputs, Some(&generation));
            state.start_pump.arm(capture);
            if before.is_none() && state.start_pump.checkpoint_enabled() {
                before = Some(structural::terminals(state));
            }
            let session = state.sessions.remove(index);
            state.log.record(&session_end_line(&session, code));
            if let Some(workspace) = &state.workspaces {
                let can_start = workspace.pending_pair_sessions().contains(&session.id);
                paneless.extend(workspace.paneless_after_end(&session.id));
                let result = state.with_workspace_operations(
                    inputs,
                    config,
                    can_start,
                    None,
                    |workspace, operate| {
                        workspace.session_ended(&session.id, SessionEnd::Exited, operate)
                    },
                );
                report_session_end(
                    result,
                    "Cannot update workspace after terminal exit",
                    &state.log,
                );
            }
            state.start_pump.disarm();
            if state.initial_child.finish(&session.id) {
                state.initial_status = Some(code);
            }
        } else {
            index += 1;
        }
    }
    if let Err(error) = settle_idle_popups(state, &paneless, "tab-close-failed") {
        state.log.note(&format!(
            "Cannot close idle popups after an exit: {}",
            error.detail
        ));
    }
    if let Some(before) = before {
        state.publish_observed_terminals(inputs, &before, false);
    }
}

fn close_target(
    request: &Request,
    state: &mut SupervisorState,
    runtime: &Path,
    generation: &str,
    code: &str,
) -> Result<Response, Failure> {
    let started = Instant::now();
    let caller = caller_session(state, request)?;
    let reply = state
        .workspaces
        .as_ref()
        .ok_or_else(|| failure("session-unavailable", "eonbase has no Eon session"))?
        .caller_workspace_id(caller.as_deref())?;
    let (scope, candidates) = close_scope(request, state, runtime, generation, code)?;
    let grant = request.consent.as_deref();

    let busy = matches!(
        request.action,
        Action::ClosePane { .. } | Action::Workspace(WorkspaceAction::CloseTab { .. })
    ) && grant.is_none_or(|c| c.check_busy)
        && scope.terminals.iter().any(|t| t.busy);
    if grant.is_some_and(|c| {
        c.generation != generation
            || c.workspace != scope.workspace
            || c.tab != scope.tab
            || c.end < scope.end
            || !c.override_ids.is_empty()
            || (!c.runs.is_empty() || !c.stopped.is_empty())
                && scope
                    .terminals
                    .iter()
                    .map(|t| &t.run)
                    .chain(scope.untracked.iter().map(|u| &u.run))
                    .any(|run| !c.runs.contains(run))
            || (!c.runs.is_empty() || !c.stopped.is_empty()) && c.stopped != scope.stopped
    }) || (busy || !scope.untracked.is_empty()) && grant.is_none_or(|c| c.runs.is_empty())
    {
        return Ok(Response::Confirm(scope));
    }
    let paneless = scope.pane.as_ref().and_then(|target| {
        let workspace = state.workspaces.as_ref()?;
        let terminal = scope
            .terminals
            .iter()
            .find(|t| matches!(&t.target.id, TargetId::Pane(id) if id == target))
            .map(|t| &t.target.terminal)?;
        workspace.paneless_after_end(terminal)
    });
    let result = stop_consented(state, &scope, candidates, code);
    if let Some(tab) = paneless {
        state.settle_paneless(&[tab], false);
    }
    if let Action::Workspace(WorkspaceAction::CloseTab { tab }) = &request.action {
        let elapsed = started.elapsed().as_millis();
        state.log.record(&match &result {
            Ok(()) => format!("closed tab {tab} in {elapsed} ms"),
            Err(error) => format!(
                "tab {tab} close failed after {elapsed} ms: {}",
                error.detail
            ),
        });
    }
    result?;
    scoped_close_response(state, runtime, generation, code, reply.as_deref())
}

fn close_workspace_column(
    request: &Request,
    consent: Option<&CloseConsent>,
    state: &mut SupervisorState,
    runtime: &Path,
    generation: &str,
) -> Result<Response, Failure> {
    let (scope, candidates) =
        close_scope(request, state, runtime, generation, "column-close-failed")?;
    if !consent.is_some_and(|consent| consent_matches(consent, &scope, generation)) {
        return Ok(Response::Confirm(scope));
    }
    // Keep topology fixed between comparing the scope and sending its stops.
    let reply_workspace = scope.workspace.clone();
    stop_consented(state, &scope, candidates, "column-close-failed")?;
    scoped_close_response(
        state,
        runtime,
        generation,
        "column-close-failed",
        Some(&reply_workspace),
    )
}

fn has_close_survivor(
    workspace: &WorkspaceSet,
    closing: &[String],
    ending: &HashSet<&String>,
    busy: impl Fn(&str) -> bool,
) -> Result<bool, Failure> {
    // Project the explicit stops first. They can reveal a hidden popup whose
    // own exit will then settle the other popups under EON-C8.
    let mut after = workspace.clone();
    let mut paneless = Vec::new();
    for id in closing {
        paneless.extend(after.paneless_after_end(id));
        after.session_ended(id, SessionEnd::Closed, |_| {
            Err("a close cannot start a replacement terminal".into())
        })?;
    }
    after.settle_paneless(&paneless, false, |id, _| busy(id));
    Ok(after.snapshots().iter().flat_map(|s| &s.tabs).any(|tab| {
        if tab
            .panes()
            .any(|p| p.stopped_reason.is_none() && !ending.contains(&p.session))
        {
            return true;
        }
        let settle = !tab.columns.is_empty()
            || !tab.pending
                && tab.popups.iter().any(|p| {
                    tab.selected_popup.as_ref() == Some(&p.id) && ending.contains(&p.session)
                });
        tab.popups.iter().any(|p| {
            p.stopped_reason.is_none()
                && !ending.contains(&p.session)
                && (!settle || busy(&p.session))
        })
    }))
}

/// Rebuild the exact scope in this supervisor turn; marks never decide consent.
fn close_scope(
    request: &Request,
    state: &mut SupervisorState,
    runtime: &Path,
    generation: &str,
    code: &str,
) -> Result<(CloseScope, Vec<ManagedCandidate>), Failure> {
    let caller = caller_session(state, request)?;
    let workspace = state
        .workspaces
        .as_mut()
        .ok_or_else(|| failure("session-unavailable", "eonbase has no Eon session"))?;
    let caller = caller.as_deref();
    let mut requested_tab = None;
    let mut requested_workspace = workspace
        .snapshot_in(workspace.caller_workspace_id(caller)?.as_deref())?
        .workspace;
    let (mut closing, pane, column_end) = match &request.action {
        Action::CloseColumn { pane, .. } => {
            let (runs, end) = workspace.prepare_close_column(&request.id, caller, pane)?;
            (runs, Some(pane.clone()), Some(end))
        }
        Action::ClosePane { pane } => (
            workspace.prepare_close_pane(&request.id, caller, pane)?.0,
            Some(pane.clone()),
            None,
        ),
        Action::Workspace(WorkspaceAction::CloseWorkspace { workspace: target }) => {
            requested_workspace = workspace.inspected_workspace_id(target)?;
            (
                workspace.prepare_close_workspace(&request.id, caller, target)?,
                None,
                None,
            )
        }
        Action::Workspace(WorkspaceAction::CloseTab { tab }) => {
            requested_tab = Some(tab.clone());
            (
                workspace.prepare_close_tab(&request.id, caller, tab)?,
                None,
                None,
            )
        }
        action => {
            let tab = workspace
                .paneless_dismissal(caller, action)
                .expect("last popup");
            requested_tab = Some(tab.clone());
            (
                workspace.prepare_close_popup(
                    &request.id,
                    caller,
                    &tab,
                    match action {
                        Action::DismissPopup(target) => &target.instance,
                        Action::InvokePopup {
                            expected_instance: Some(instance),
                            ..
                        } => instance,
                        _ => unreachable!("paneless dismissal"),
                    },
                )?,
                None,
                None,
            )
        }
    };
    let mut snapshots = workspace.snapshots();
    for snapshot in &mut snapshots {
        state.pane_labels.present(snapshot, workspace.home());
    }
    let busy = state
        .attention
        .as_ref()
        .map(|attention| attention.busy_terminals(&snapshots, &state.sessions, Instant::now()));
    let workspace_close = matches!(
        request.action,
        Action::Workspace(WorkspaceAction::CloseWorkspace { .. })
    );
    let addressed = snapshots
        .iter()
        .find(|s| s.workspace == requested_workspace)
        .ok_or_else(|| failure(code, "close session is not live"))?;
    let tab = addressed
        .tabs
        .iter()
        .find(|tab| {
            requested_tab.as_ref().is_some_and(|id| *id == tab.id)
                || pane
                    .as_ref()
                    .is_some_and(|id| tab.panes().any(|p| p.id == *id))
        })
        .or_else(|| workspace_close.then(|| addressed.tabs.first()).flatten())
        .ok_or_else(|| failure(code, "close tab is not live"))?;
    let scope_tab = (!workspace_close).then(|| tab.id.clone());
    let whole = tab
        .panes()
        .filter(|p| p.stopped_reason.is_none())
        .all(|p| closing.contains(&p.session));
    let closing_stopped_pane = pane.as_ref().is_some_and(|pane| {
        tab.panes()
            .any(|p| &p.id == pane && p.stopped_reason.is_some())
    });
    let conditional = column_end.is_none()
        && pane.is_some()
        && !closing_stopped_pane
        && whole
        && tab.popups.iter().any(|p| p.stopped_reason.is_none());
    let is_busy = |id: &str| {
        busy.as_ref()
            .is_none_or(|list| list.iter().any(|b| b.target.terminal == id))
    };
    if conditional
        && !tab
            .popups
            .iter()
            .any(|p| p.stopped_reason.is_none() && is_busy(&p.session))
    {
        closing.extend(
            tab.popups
                .iter()
                .filter(|p| p.stopped_reason.is_none())
                .map(|p| p.session.clone()),
        );
    }
    let mut end = column_end.unwrap_or(
        if !whole
            || (closing_stopped_pane && tab.popups.iter().any(|p| p.stopped_reason.is_none()))
            || (!workspace_close
                && addressed.tabs.iter().any(|other| {
                    other.id != tab.id
                        && (other.panes().any(|p| p.stopped_reason.is_none())
                            || other.popups.iter().any(|p| p.stopped_reason.is_none()))
                }))
        {
            CloseEnd::Target
        } else if snapshots.iter().any(|other| {
            other.workspace != addressed.workspace
                && other.tabs.iter().any(|t| {
                    t.panes().any(|p| p.stopped_reason.is_none())
                        || t.popups.iter().any(|p| p.stopped_reason.is_none())
                })
        }) {
            CloseEnd::Session
        } else {
            CloseEnd::Window
        },
    );
    let peers = || state.sessions.iter().filter(|s| !closing.contains(&s.id));
    let ending: HashSet<_> = peers().filter(|s| s.reaping()).map(|s| &s.id).collect();
    if end != CloseEnd::Window
        && !ending.is_empty()
        && !has_close_survivor(workspace, &closing, &ending, is_busy)?
    {
        // Only a column close always needs a consent (EON-C8). A close without one states no limit.
        let retry = match &request.action {
            Action::CloseColumn { consent, .. } => {
                consent.as_ref().is_none_or(|c| c.end != CloseEnd::Window)
            }
            _ => request
                .consent
                .as_ref()
                .is_some_and(|c| c.end != CloseEnd::Window),
        };
        if retry && peers().any(RunningSession::reap_pending) {
            return Err(failure(
                code,
                "a terminal is still ending. Please try again.",
            ));
        }
        end = CloseEnd::Window;
    }
    let session = addressed
        .workspaces
        .iter()
        .find(|member| member.id == addressed.workspace)
        .and_then(|member| member.name.as_deref())
        .unwrap_or(&addressed.workspace)
        .to_owned();
    // Pickers are excluded from busy detection, but their runs still belong to a tab close.
    for tab in snapshots.iter_mut().flat_map(|s| &mut s.tabs) {
        tab.pending = false;
    }
    let (targets, _) = attention::targets(&snapshots);
    let mut terminals = Vec::new();
    for terminal in targets
        .iter()
        .map(|target| attention::busy_terminal(&snapshots, target))
        .filter(|terminal| {
            closing.contains(&terminal.target.terminal)
                && !workspace.is_placeholder(&terminal.target.terminal)
        })
    {
        let run = state
            .sessions
            .iter()
            .find(|session| session.id == terminal.target.terminal)
            .ok_or_else(|| {
                failure(
                    code,
                    format!(
                        "terminal {} is missing from the supervisor",
                        terminal.target.terminal
                    ),
                )
            })?;
        terminals.push(CloseTerminal {
            busy: busy.as_ref().is_none_or(|busy| {
                (column_end.is_none()
                    && busy.len() > eon_workspace_protocol::current::MAX_BUSY_TERMINALS)
                    || busy.iter().any(|item| item.target == terminal.target)
            }),
            target: terminal.target,
            run: run.run_id().into(),
            name: terminal.name,
        });
    }

    let candidates =
        if end == CloseEnd::Window && state.sessions.iter().all(|s| closing.contains(&s.id)) {
            let (runs, _) = untracked_runs(
                runtime,
                LaunchMode::Workspace,
                &state.component_generation,
                &state.sessions,
                Instant::now() + SESSION_CLEANUP_TIMEOUT,
            )
            .map_err(|detail| failure(code, detail))?;
            runs
        } else {
            Vec::new()
        };
    let untracked = candidates
        .iter()
        .map(|candidate| UntrackedRun {
            terminal: candidate.identity.session_id.clone(),
            run: candidate.identity.run_id.clone(),
        })
        .collect();
    Ok((
        CloseScope {
            workspace: requested_workspace,
            tab: scope_tab,
            stopped: closing
                .iter()
                .filter(|id| workspace.is_placeholder(id))
                .cloned()
                .collect(),
            conditional,
            required_ids: Vec::new(),
            generation: generation.into(),
            pane,
            end,
            session,
            terminals,
            untracked,
        },
        candidates,
    ))
}

fn consent_matches(consent: &CloseConsent, scope: &CloseScope, generation: &str) -> bool {
    let expected: std::collections::HashSet<_> = scope
        .terminals
        .iter()
        .map(|terminal| &terminal.run)
        .chain(scope.untracked.iter().map(|run| &run.run))
        .collect();
    let actual: std::collections::HashSet<_> = consent.runs.iter().collect();
    scope.workspace == consent.workspace
        && scope.tab == consent.tab
        && consent.stopped == scope.stopped
        && consent.override_ids == scope.required_ids
        && consent.generation == generation
        && scope.generation == generation
        && consent.end == scope.end
        && actual.len() == consent.runs.len()
        && actual == expected
}

fn stop_consented(
    state: &mut SupervisorState,
    scope: &CloseScope,
    candidates: Vec<ManagedCandidate>,
    code: &str,
) -> Result<(), Failure> {
    let untracked = acquire_runs(
        candidates,
        state.log.orbit_directory().ok(),
        Instant::now() + SESSION_CLEANUP_TIMEOUT,
    )
    .map_err(|detail| failure(code, detail))?;
    if let Some(workspaces) = &mut state.workspaces {
        // Only a whole tab or session close removes an explicitly saved empty tab.
        if scope.pane.is_none() && code != "popup-stop" {
            workspaces.remove_saved_empty_tabs(&scope.workspace, scope.tab.as_deref());
        }
    }
    stop_consented_runs(state, scope, untracked, code)
}

fn stop_consented_runs(
    state: &mut SupervisorState,
    scope: &CloseScope,
    untracked: Vec<RunningSession>,
    code: &str,
) -> Result<(), Failure> {
    let untracked_ids: Vec<_> = untracked.iter().map(|run| run.id.clone()).collect();
    state.sessions.extend(untracked);
    let mut closing = scope
        .terminals
        .iter()
        .map(|t| t.target.terminal.clone())
        .chain(scope.stopped.iter().cloned())
        .collect::<Vec<_>>();
    // Only a confirmed pane end permits the automatic cleanup of its idle popups.
    let mut result = if code == "pane-close-failed" && !closing.is_empty() {
        // The addressed pane may be a stopped slot; never stop a popup first.
        let anchor = scope.pane.as_deref();
        let first = state
            .workspaces
            .as_ref()
            .and_then(|w| {
                closing.iter().position(|id| {
                    w.session_target(id).is_some_and(
                        |t| matches!(&t.id, TargetId::Pane(p) if Some(p.as_str()) == anchor),
                    )
                })
            })
            .ok_or_else(|| failure(code, "close pane changed"))?;
        let pane = closing.remove(first);
        let timeout = (scope.end == CloseEnd::Target).then_some(PANE_CLOSE_TIMEOUT);
        stop_closed_sessions(state, vec![pane], code, &[], timeout)
    } else {
        Ok(())
    };
    if result.is_ok() && (!closing.is_empty() || !untracked_ids.is_empty()) {
        result = stop_closed_sessions(state, closing, code, &untracked_ids, None);
    }
    if let Err(error) = &mut result
        && !scope.untracked.is_empty()
    {
        // Untracked survivors return to discovery, which owns their later exit.
        state.sessions.retain(|session| {
            !scope
                .untracked
                .iter()
                .any(|run| run.run == session.run_id())
        });
        if state.sessions.is_empty() {
            state.stopping = Some(StopReason::StopRequired);
            *error = scoped_close_failure(
                code,
                state.window.as_deref(),
                &scope.generation,
                &error.detail,
            );
        }
    }
    result
}

fn scoped_close_failure(
    code: &str,
    window: Option<&str>,
    generation: &str,
    detail: &str,
) -> Failure {
    // The detail limit may cut off the list of late arrivals. Keep the retry intact.
    let retry = stop_incomplete(LaunchMode::Workspace, window, generation);
    failure(code, format!("{retry}; {detail}"))
}

/// A scoped close never sweeps: a late arrival stays for the person's Stop.
fn scoped_close_response(
    state: &mut SupervisorState,
    runtime: &Path,
    generation: &str,
    code: &str,
    reply_workspace: Option<&str>,
) -> Result<Response, Failure> {
    if !state.sessions.is_empty()
        && state
            .workspaces
            .as_ref()
            .is_some_and(WorkspaceSet::has_sessions)
    {
        return state
            .workspace_snapshot_in(reply_workspace)
            .map(Response::Snapshot);
    }
    state.stopping = Some(StopReason::StopRequired);
    let fail =
        |detail: String| scoped_close_failure(code, state.window.as_deref(), generation, &detail);
    let mut problems = Vec::new();
    let mut deadline = Instant::now() + SESSION_CLEANUP_TIMEOUT;
    if let Err(detail) = state.failed_starts.finish(deadline, &state.log) {
        problems.push(detail);
        // A retained child can publish its run while we wait for it to exit.
        deadline = Instant::now() + Duration::from_secs(1);
    }
    let (runs, pending) = untracked_runs(
        runtime,
        LaunchMode::Workspace,
        &state.component_generation,
        &state.sessions,
        deadline,
    )
    .map_err(|detail| {
        problems.push(detail);
        fail(problems.join("; "))
    })?;
    if let Err(detail) = confirm_starts(pending) {
        problems.push(detail);
    }
    for run in runs {
        problems.push(format!(
            "some terminals have already ended; {} started while the close ran and was not stopped",
            run.identity.session_id
        ));
    }
    if !problems.is_empty() {
        return Err(fail(problems.join("; ")));
    }
    Ok(Response::Ended(Ended {
        generation: generation.into(),
    }))
}

/// Stops a close's terminals together and prunes each confirmed end in close
/// order, so a failed stop leaves exactly the unended terminals represented
/// (EON-C8).
fn stop_closed_sessions(
    state: &mut SupervisorState,
    mut sessions: Vec<String>,
    code: &str,
    untracked: &[String],
    timeout: Option<Duration>,
) -> Result<(), Failure> {
    let mut paneless = match &mut state.workspaces {
        Some(workspaces) => workspaces.close_placeholders(&mut sessions)?,
        None => Vec::new(),
    };
    sessions.extend_from_slice(untracked);
    let (ended, errors) = stop_owned_sessions(
        &mut state.sessions,
        &sessions,
        &state.log,
        timeout.unwrap_or(SESSION_CLEANUP_TIMEOUT),
    );
    for (id, natural_status) in ended {
        if untracked.contains(&id) {
            continue;
        }
        let workspace = state
            .workspaces
            .as_mut()
            .expect("workspace close retains its owner");
        paneless.extend(workspace.paneless_after_end(&id));
        workspace.session_ended(&id, SessionEnd::Closed, |_| {
            Err("a close cannot start a replacement terminal".into())
        })?;
        if state.initial_child.finish(&id) && natural_status.is_some() {
            state.initial_status = natural_status;
        }
    }
    state.settle_paneless(&paneless, false);
    if errors.is_empty() {
        Ok(())
    } else {
        Err(failure(code, errors.join("; ")))
    }
}

fn settle_idle_popups(
    state: &mut SupervisorState,
    paneless: &[String],
    code: &str,
) -> Result<(), Failure> {
    let stops = state.settle_paneless(paneless, true);
    if stops.is_empty() {
        return Ok(());
    }
    let result = stop_closed_sessions(state, stops, code, &[], None);
    state.settle_paneless(paneless, false);
    result
}

/// Answers the detach notice's actions (EON-C8). Quit first asks through the
/// notice's own "Quit NAME?" step; its confirmed Quit is the person's consent,
/// so this runs Stop directly and never relies on `eon quit`'s prompt. True
/// when the window stopped; a failed Stop says so in a notice that names
/// the window's stop command for the retry, and keeps the supervisor for it,
/// as an incomplete Stop does.
fn answer_detach_notice(state: &mut SupervisorState, runtime: &Path, mode: LaunchMode) -> bool {
    while let Some(event) = state.notices.next_event() {
        let Some(window) = state.notice_window() else {
            continue;
        };
        match event {
            // A Quit chosen just before the window was attached again: the
            // notice is closing, so no confirmation follows it on screen.
            notification::Event::Confirm if state.venus.is_some() => {}
            notification::Event::Confirm => state.notices.confirm(window),
            notification::Event::Quit => {
                state
                    .log
                    .note("Quitting this window from its detach notice.");
                match stop_generation_sessions(state, runtime, mode) {
                    Ok(_) => return true,
                    Err(detail) => {
                        state.log.note(&format!(
                            "cannot quit this window from its detach notice: {detail}"
                        ));
                        state.notices.failure(window);
                        return false;
                    }
                }
            }
        }
    }
    false
}

/// Stops every run of this generation, including runs no tab tracks, and
/// names them. The supervisor refuses other requests from here on, and a
/// complete stop leaves it no terminal.
fn complete_workspace_stop(
    state: &mut SupervisorState,
    metadata: &GenerationCleanup,
    control: &ControlListener,
    update: Option<&UpdateListener>,
) {
    state.fence_checkpoint_for_stop();
    state.retain_popup_files(Instant::now());
    state.scrollback.remove_empty_root();
    metadata.complete_stop(control, update);
}

fn stop_generation_sessions(
    state: &mut SupervisorState,
    runtime: &Path,
    mode: LaunchMode,
) -> Result<Vec<String>, String> {
    stop_generation_sessions_until(
        state,
        runtime,
        mode,
        Instant::now() + SESSION_CLEANUP_TIMEOUT,
    )
}

fn confirm_starts(pending: usize) -> Result<(), String> {
    if pending > 0 {
        return Err(format!(
            "terminal start cleanup is unconfirmed (pending: {pending})"
        ));
    }
    Ok(())
}

fn stop_generation_sessions_until(
    state: &mut SupervisorState,
    runtime: &Path,
    mode: LaunchMode,
    deadline: Instant,
) -> Result<Vec<String>, String> {
    state.stopping = Some(StopReason::StopRequired);
    state.failed_starts.reap(&state.log);
    let (untracked, pending_starts) = acquire_for_stop(
        runtime,
        mode,
        &state.component_generation,
        &state.sessions,
        state.log.orbit_directory().ok(),
        deadline,
    )?;
    state.sessions.extend(untracked);
    // Stop stops a pending tab's pair but does not report it (EON-C18).
    let pending = state
        .workspaces
        .as_ref()
        .map_or_else(Vec::new, WorkspaceSet::pending_pair_sessions);
    let running = state
        .sessions
        .iter()
        .map(|session| !session.is_finished())
        .collect::<Vec<_>>();
    let result = stop_managed_sessions(
        &mut state.sessions,
        deadline.saturating_duration_since(Instant::now()),
    );
    // Reaping pauses once the generation stops, so a run whose Orbit was
    // lost on the way is recorded here, and a failure names the Orbit log of
    // each run this Stop left unstopped.
    let mut orbit_logs = String::new();
    for session in state
        .sessions
        .iter()
        .zip(running)
        .filter_map(|(session, running)| running.then_some(session))
    {
        if !session.stopped() {
            if let Some(code) = session.end_status() {
                state.log.record(&session_end_line(session, code));
            }
            orbit_logs.push_str(&session.orbit_log_suffix());
        }
    }
    let stopped: Vec<_> = state
        .sessions
        .iter()
        .filter(|s| s.stopped() && !pending.contains(&s.id))
        .map(|s| s.id.clone())
        .collect();
    let partial = |detail: String| {
        let targets = partial_stop_targets(&stopped, &state.log);
        format!("{targets}; {detail}")
    };
    result.map_err(|error| partial(format!("{error}{orbit_logs}")))?;
    state
        .failed_starts
        .finish(deadline, &state.log)
        .map_err(partial)?;
    state.sessions.clear();
    confirm_starts(pending_starts).map_err(partial)?;
    Ok(stopped)
}

/// The Reserved Stop Failure has a bounded detail. Keep ordinary target lists
/// literal and compact dense terminal numbers when the full spelling would not fit.
fn partial_stop_targets(stopped: &[String], log: &DiagnosticLog) -> String {
    let targets = format!("stopped [{}]", stopped.join(", "));
    let limit = eon_workspace_protocol::current::MAX_DETAIL_BYTES;
    if targets.len() < limit {
        return targets;
    }
    let numbers: Option<Vec<u64>> = stopped
        .iter()
        .map(|id| id.strip_prefix("terminal-")?.parse().ok())
        .collect();
    if let Some(mut numbers) = numbers {
        numbers.sort_unstable();
        let mut numbers = numbers.into_iter().peekable();
        let mut ranges = Vec::new();
        while let Some(first) = numbers.next() {
            let mut last = first;
            while numbers
                .peek()
                .is_some_and(|&n| last.checked_add(1) == Some(n))
            {
                last = numbers.next().unwrap();
            }
            ranges.push(if first == last {
                first.to_string()
            } else {
                format!("{first}-{last}")
            });
        }
        let compact = format!("stopped terminal numbers [{}]", ranges.join(","));
        if compact.len() < limit {
            return compact;
        }
    }
    let report = format!("Partial Stop: {targets}");
    if let Some(path) = log.record_location(&report) {
        format!("{} stopped targets in {}", stopped.len(), path.display())
    } else {
        log.note(&report);
        format!(
            "{} stopped targets; full list emitted to supervisor stderr",
            stopped.len()
        )
    }
}

/// The live terminal session a request's `EON_TERMINAL` caller names; a
/// terminal that has ended since the last reconciliation names none.
fn caller_session(state: &SupervisorState, request: &Request) -> Result<Option<String>, Failure> {
    let Some(caller) = &request.caller else {
        return Ok(None);
    };
    live_caller(state, caller).map(Some).ok_or_else(|| {
        failure(
            "unknown-caller",
            "the calling terminal is not live in this Eon session",
        )
    })
}

/// The live terminal of this session that `caller` (an `EON_TERMINAL`)
/// names, as the turn's reconciliation left the terminals; it changes nothing.
fn live_caller(state: &SupervisorState, caller: &str) -> Option<String> {
    live_caller_row(state, caller).map(|session| session.id.clone())
}

fn live_caller_row<'a>(state: &'a SupervisorState, caller: &str) -> Option<&'a RunningSession> {
    state.sessions.iter().find(|session| {
        session.is_terminal(caller)
            && state.workspaces.as_ref().is_none_or(|workspaces| {
                workspaces.owns_session(&workspace::Session {
                    id: session.id.clone(),
                    endpoint: session.endpoint.clone(),
                })
            })
    })
}

/// Records terminal exits before admission. Closes can repeat this step
/// while a host finishes reaping its worker after lease EOF.
fn reconcile(state: &mut SupervisorState, inputs: &Inputs, config: &Path) {
    reap_finished_sessions_at(state, inputs, config, Instant::now());
    state.settle_initial_reservation();
}

/// Whether a pair starts the window: then its terminal plays the startup
/// Anima first and its quick search names the other running windows.
enum PairStart<'a> {
    Fresh(Option<&'a managed_environment::StartupAnimation>),
    Later,
}

fn is_packaged_files(argv: &[OsString]) -> bool {
    argv == [OsStr::new("eon-files")]
}

/// The packaged Files pair's command for terminal `session`, from its
/// configured `argv`. The product's Files is always the packaged `eon-files`
/// (EON-C10); only test fixtures' stand-in commands run as given.
fn pair_command(
    argv: Vec<OsString>,
    quick: bool,
    session: &workspace::Session,
    start: PairStart<'_>,
) -> Result<Vec<OsString>, String> {
    if !is_packaged_files(&argv) {
        return Ok(argv);
    }
    let runtime = session
        .endpoint
        .parent()
        .ok_or("pair endpoint has no runtime directory")?;
    let mut command = argv;
    if let PairStart::Fresh(animation) = start {
        if let Some(animation) = animation {
            command.extend([
                OsString::from("--eon-anima"),
                animation.style.clone().into(),
                animation.duration_seconds.to_string().into(),
            ]);
        }
        command.extend([
            OsString::from("--eon-notice"),
            runtime.join("eon.sock").into_os_string(),
        ]);
    }
    let marker = pair::marker(&session.endpoint);
    if quick {
        command.push("--eon-quick".into());
    }
    let id = pair::client_id(&session.endpoint);
    command.extend([
        OsString::from("--eon-quick-marker"),
        marker.into_os_string(),
        OsString::from("--client-id"),
        id.to_string().into(),
    ]);
    Ok(command)
}

/// How long one `zoxide add` helper may run after spawn before its process
/// group is SIGKILLed.
const ZOXIDE_VISIT_TIMEOUT: Duration = Duration::from_secs(10);

#[cfg(test)]
fn zoxide_test_setup(exited: &dyn Fn() -> io::Result<bool>) -> io::Result<Duration> {
    if crate::update::fault("held-zoxide") {
        return Ok(Duration::from_secs(60));
    }
    if !(crate::update::fault("hung-zoxide") || crate::update::fault("unkillable-zoxide")) {
        return Ok(ZOXIDE_VISIT_TIMEOUT);
    }
    if let Some(root) = env::var_os("EON_TEST_HANDOFF_ROOT") {
        let marker = PathBuf::from(root).join("helper-pid");
        while !exited()? && !fs::read_to_string(&marker).is_ok_and(|t| t.ends_with('\n')) {
            thread::sleep(Duration::from_millis(5));
        }
    }
    Ok(Duration::from_millis(500))
}

#[cfg(test)]
fn suppress_visit_kill(timed_out: bool) -> bool {
    let skip = timed_out && crate::update::fault("unkillable-zoxide");
    if skip && let Some(root) = env::var_os("EON_TEST_HANDOFF_ROOT") {
        let _ = fs::write(PathBuf::from(root).join("helper-timed-out"), b"");
    }
    skip
}

fn run_visit(zoxide: &mut Command) -> Result<(), String> {
    use rustix::process::{self, Pid, Signal, WaitId, WaitIdOptions};
    use std::os::unix::process::CommandExt;

    let io_err = |error: io::Error| error.to_string();
    platform::require_waitable_children().map_err(io_err)?;
    let mut child = zoxide.process_group(0).spawn().map_err(io_err)?;
    let pid = Pid::from_child(&child);
    let flags = WaitIdOptions::EXITED | WaitIdOptions::NOHANG | WaitIdOptions::NOWAIT;
    // WNOHANG never sleeps, so waitid never fails with EINTR.
    let exited = || Ok::<bool, io::Error>(process::waitid(WaitId::Pid(pid), flags)?.is_some());
    let waited = (|| -> io::Result<bool> {
        #[cfg(test)]
        let timeout = zoxide_test_setup(&exited)?;
        #[cfg(not(test))]
        let timeout = ZOXIDE_VISIT_TIMEOUT;
        let deadline = Instant::now().checked_add(timeout);
        let mut tick = Duration::from_millis(1);
        while !exited()? {
            let left = deadline.map_or(tick, |end| end.saturating_duration_since(Instant::now()));
            if left.is_zero() {
                return Ok(true);
            }
            thread::sleep(tick.min(left));
            tick = (tick * 2).min(Duration::from_millis(20));
        }
        Ok(false)
    })();
    if let Ok(_timed_out) = waited {
        #[cfg(test)]
        let kill = !suppress_visit_kill(_timed_out);
        #[cfg(not(test))]
        let kill = true;
        if kill {
            let _ = process::kill_process_group(pid, Signal::KILL);
            let _ = process::kill_process(pid, Signal::KILL);
        }
    }
    // Reap unconditionally so Update Commit cannot exec with an unreaped child (EON-C11).
    let status = child.wait().map_err(io_err)?;
    match waited.map_err(io_err)? {
        true => Err("zoxide timed out".into()),
        false if status.success() => Ok(()),
        false => Err(format!("zoxide {status}")),
    }
}

/// A committed tab directory is a pick (EON-C17), so it adds one Zoxide visit
/// unless `[shell] zoxide = false`. Zoxide runs in its own process group beside
/// the supervisor: after `ZOXIDE_VISIT_TIMEOUT` post-spawn (or on clean exit)
/// the group is SIGKILLed and the worker reaps the child unconditionally so
/// Update Commit never execs with an unreaped child (EON-C11); supervisor exit
/// mid-visit still leaves an in-flight Zoxide orphaned. Failures are logged.
fn record_visit(
    inputs: &Inputs,
    config: &Path,
    log: &Arc<DiagnosticLog>,
    directory: &[u8],
    visits: &mut Vec<thread::JoinHandle<()>>,
) {
    let Some(session_bin) = &inputs.managed.shell_bin else {
        return log.record("Zoxide visit skipped: this Eon has no packaged Zoxide");
    };
    match managed_environment::zoxide_enabled(config, &inputs.defaults, log) {
        Ok(true) => {}
        Ok(false) => return,
        Err(error) => return log.record(&format!("Zoxide visit skipped: {error}")),
    }
    let mut zoxide = Command::new(session_bin.join("zoxide"));
    super::launch_environment::remove_wayland_socket(&mut zoxide)
        .args(["add", "--"])
        .arg(OsStr::from_bytes(directory))
        .stdin(Stdio::null())
        .stdout(Stdio::null())
        .stderr(Stdio::null());
    let worker = Arc::clone(log);
    let started = thread::Builder::new()
        .name("eon-zoxide-visit".into())
        .spawn(move || {
            if let Err(failure) = run_visit(&mut zoxide) {
                worker.record(&format!("Zoxide visit failed: {failure}"));
            }
        });
    match started {
        Ok(worker) => visits.push(worker),
        Err(error) => log.record(&format!("Zoxide visit failed: {error}")),
    }
}

#[expect(clippy::too_many_arguments, reason = "coordinate launch and editor")]
fn apply_session_operation(
    inputs: &Inputs,
    config: &Path,
    log: &DiagnosticLog,
    component_generation: &str,
    sessions: &mut Vec<RunningSession>,
    failed_starts: &mut sessions::FailedStarts,
    start_pump: &mut StartPump,
    initial_child: &mut InitialPane,
    editor_sockets: &mut Sockets,
    operation: SessionOperation,
    pair_start: PairStart<'_>,
    venus: Option<AttachName>,
    prepared_run: Option<&str>,
) -> Result<(), String> {
    let (session, directory, command, tab, proposal) = match operation {
        SessionOperation::CheckDirectory(path) => {
            return workspace::inspect_directory(
                path,
                &mut |until| start_pump.wait(until),
                workspace::check_directory,
            );
        }
        SessionOperation::Start {
            session,
            directory,
            command,
            tab,
            proposal,
        } => (session, directory, command, tab, proposal),
        SessionOperation::Stop(id) => {
            // A stopped terminal is visible before the operation replies, so
            // the state captured before it no longer answers reads.
            start_pump.disarm();
            return stop_owned_session(sessions, &id, log).map(|_| ());
        }
        SessionOperation::RevealFiles {
            session,
            target,
            fresh,
        } => {
            let running = sessions
                .iter_mut()
                .find(|item| item.id == session.id && item.endpoint == session.endpoint)
                .ok_or("the Files pair is no longer live")?;
            let ya = inputs
                .managed
                .shell_bin
                .as_ref()
                .ok_or("this Eon has no packaged ya")?
                .join("ya");
            return pair::reveal(running, &target, fresh, &ya, start_pump, log);
        }
        SessionOperation::MoveFiles { session, directory } => {
            let moved = sessions
                .iter()
                .find(|item| item.id == session.id && item.endpoint == session.endpoint)
                .ok_or_else(|| "the Files pair is no longer live".to_owned())
                .and_then(|running| {
                    let ya = inputs
                        .managed
                        .shell_bin
                        .as_ref()
                        .ok_or("this Eon has no packaged ya")?
                        .join("ya");
                    let target = pair::RevealPath::validate_directory(&directory)?;
                    pair::move_to(running, &target, &ya, start_pump)
                });
            return moved.inspect_err(|error| {
                log.record(&format!(
                    "Files did not move to {}: {error}",
                    directory.display()
                ));
            });
        }
        SessionOperation::MarkPair { session, pending } => {
            let Some(pair) = sessions.iter().find(|item| item.id == session) else {
                return Ok(());
            };
            if !pending {
                #[cfg(test)]
                tests::SETTLED_PAIRS.with(|settled| settled.set(settled.get() + 1));
                return sessions::settle_pending_pair(&pair.endpoint);
            }
            return sessions::mark_pending_pair(&pair.endpoint).map_err(|error| {
                // The workspace keeps the tab pending; a recovery adopts the
                // unmarked pair as a pane (EON-C18).
                log.note_once(&format!(
                    "pair {session} stays pending without its mark, so a recovery adopts it as a pane: {error}"
                ));
                error
            });
        }
    };
    failed_starts.prepare_claim(&session.endpoint, component_generation, sessions)?;
    let new_id;
    let run_id = if let Some(id) = prepared_run {
        id
    } else {
        new_id = new_run_id();
        &new_id
    };
    let retry_initial = proposal
        .as_ref()
        .is_some_and(|p| p.first_pane_on_initial_tab)
        && matches!(
            start_pump.durability.initial_retry,
            durability::InitialRetry::AwaitingPane
        );
    if let Some(proposal) = proposal {
        if prepared_run.is_none()
            && let Some(core) =
                start_pump.start_intent_core(&proposal, sessions, &session.id, run_id)?
        {
            let result = start_pump.commit_checkpoint(core, None);
            start_pump.finish_start_intent(&proposal, result)?;
        }
    } else if start_pump.checkpoint_enabled() {
        return Err("terminal start lacks its checkpoint proposal".into());
    }
    let mut pending = false;
    let mut quick_start = None;
    let initial_pane =
        matches!(command, LaunchCommand::InitialPane) && initial_child.starts(&session.id);
    let child = match command {
        LaunchCommand::Files {
            argv,
            quick,
            pending: marked,
        } => {
            pending = marked;
            if quick && is_packaged_files(&argv) {
                quick_start = Some(pair::marker(&session.endpoint));
            }
            pair_command(argv, quick, &session, pair_start)?
        }
        LaunchCommand::Tool(argv) => argv,
        LaunchCommand::Editor(mut command) => {
            if let Some((kind, index)) = command.listener {
                let socket = editor_sockets.prepare(&session.endpoint, sessions, kind)?;
                command
                    .argv
                    .splice(index..index, ["--listen".into(), socket.into_os_string()]);
            }
            command.argv
        }
        LaunchCommand::Pane | LaunchCommand::InitialPane => Vec::new(),
    };
    if let Some(marker) = &quick_start {
        pair::quick_search_requested(marker, pair::INITIAL_REQUEST, None)?;
    }
    if pending && let Err(error) = sessions::mark_pending_pair(&session.endpoint) {
        if let Some(marker) = &quick_start
            && let Err(cleanup) = pair::quick_search_settled(marker)
        {
            log.record(&cleanup);
        }
        return Err(error);
    }
    let argv = if initial_pane {
        &initial_child.command
    } else {
        &child
    };
    let start = Instant::now();
    #[cfg(test)]
    let start = crate::start_pump::tests::launch_start(start, 15);
    let started = start_orbit(
        run_id,
        inputs,
        config,
        &session.endpoint,
        &session.id,
        component_generation,
        &directory,
        argv,
        true,
        tab.as_deref(),
        log,
        start + TERMINAL_START_TIMEOUT,
        failed_starts,
        &mut |until| start_pump.wait(until),
    );
    if initial_pane
        && started
            .as_ref()
            .err()
            .is_none_or(|error| error.orbit_spawned)
    {
        initial_child.command.clear();
    }
    let mut running = match started {
        Ok(running) => running,
        Err(error) => {
            if initial_pane && start_pump.checkpoint_enabled() {
                start_pump.durability.initial_retry = durability::InitialRetry::AwaitingPane;
            }
            // A rollback that could not confirm its cleanup may leave the pair
            // running: its marker stays, so a recovery stops it rather than
            // adopting it, and the record's cleanup removes the marker later.
            if !sessions::launch_record_remains(&session.endpoint) {
                if pending && let Err(marker) = sessions::settle_pending_pair(&session.endpoint) {
                    log.record(&marker);
                }
                if let Some(marker) = &quick_start
                    && let Err(cleanup) = pair::quick_search_settled(marker)
                {
                    log.record(&cleanup);
                }
            }
            return Err(error.detail);
        }
    };
    if initial_pane && retry_initial {
        start_pump.durability.initial_retry = durability::InitialRetry::None;
    }
    if let Some(marker) = &quick_start {
        pair::quick_search_admitted(marker, Instant::now());
    }
    // Before the reply that shows Venus the terminal (EON-C11).
    name_presentation(std::slice::from_mut(&mut running), venus, true, log);
    if prepared_run.is_none() {
        let result = start_pump
            .confirmation_core(&session.id, run_id)
            .and_then(|core| core.map_or(Ok(()), |core| start_pump.commit_checkpoint(core, None)));
        if let Err(error) = result {
            start_pump.confirmation_failed(&session.id, error);
        }
    }
    sessions.push(running);
    if initial_pane {
        initial_child.started(&session.id);
    }
    Ok(())
}

fn stop_owned_session(
    sessions: &mut Vec<RunningSession>,
    id: &str,
    log: &DiagnosticLog,
) -> Result<Option<i32>, String> {
    let (ended, errors) =
        stop_owned_sessions(sessions, &[id.to_owned()], log, SESSION_CLEANUP_TIMEOUT);
    match ended.into_iter().next() {
        Some((_, status)) => Ok(status),
        None => Err(errors.join("; ")),
    }
}

/// Stops the live terminals `ids` names together and reconciles the ends any
/// reached first, all under one shared bound, and removes each ended
/// terminal. Returns the ended terminals in `ids` order with a natural end's
/// status (`None` for a confirmed Stop), and why each other terminal stays
/// tracked. The caller prunes an ended terminal before a reap would see it,
/// so an Orbit lost on the way is recorded here.
fn stop_owned_sessions(
    sessions: &mut Vec<RunningSession>,
    ids: &[String],
    log: &DiagnosticLog,
    timeout: Duration,
) -> (Vec<(String, Option<i32>)>, Vec<String>) {
    // Reconciling, stopping and reconciling after a failed stop share one
    // bound (EON-C8).
    let deadline = Instant::now() + timeout;
    let remaining = || deadline.saturating_duration_since(Instant::now());
    let mut errors = ids
        .iter()
        .filter(|id| !sessions.iter().any(|session| &session.id == *id))
        .map(|id| format!("terminal {id} is missing from the supervisor"))
        .collect::<Vec<_>>();
    let (closing, kept): (Vec<_>, Vec<_>) = std::mem::take(sessions)
        .into_iter()
        .enumerate()
        .partition(|(_, session)| ids.contains(&session.id));
    // A live lease is stopped. One that already closed belongs to a run that
    // ended first: it is reconciled, without a Stop, once the stops are sent.
    let mut settled = Vec::new();
    let mut stopping = Vec::new();
    let mut lagging = Vec::new();
    for (index, mut session) in closing {
        match session_finished_within(&mut session, Duration::ZERO) {
            Ok(None) => stopping.push((index, session)),
            Ok(status) => settled.push((index, session, status)),
            Err(_) => lagging.push((index, session)),
        }
    }
    let (positions, mut runs): (Vec<_>, Vec<_>) = stopping.into_iter().unzip();
    if !runs.is_empty()
        && let Err(mut detail) = stop_managed_sessions(&mut runs, remaining())
    {
        // A terminal that ended by itself while its Stop failed is an exit.
        let mut unconfirmed = false;
        for session in runs.iter_mut().filter(|session| !session.is_finished()) {
            if let Err(error) = session_finished_within(session, remaining()) {
                detail.push_str(&format!(
                    "; {}: cannot reconcile terminal after failed stop: {error}",
                    session.id
                ));
            }
            if !session.is_finished() {
                unconfirmed = true;
                detail.push_str(&session.orbit_log_suffix());
            }
        }
        if unconfirmed {
            errors.push(detail);
        }
    }
    for (index, mut session) in lagging {
        let status = match session_finished_within(&mut session, remaining()) {
            Ok(Some(status)) => Some(status),
            Ok(None) => {
                errors.push(format!(
                    "{}: terminal end was not confirmed{}",
                    session.id,
                    session.orbit_log_suffix()
                ));
                None
            }
            Err(error) => {
                errors.push(format!(
                    "{}: {error}{}",
                    session.id,
                    session.orbit_log_suffix()
                ));
                None
            }
        };
        settled.push((index, session, status));
    }
    // An ended run's status is already known, so reading it never waits.
    let stopped = positions.into_iter().zip(runs).map(|(index, session)| {
        let status = session.end_status().filter(|_| !session.stopped());
        (index, session, status)
    });
    let mut ended = Vec::new();
    let mut unended = kept;
    for (index, session, status) in settled.into_iter().chain(stopped) {
        if !session.is_finished() {
            unended.push((index, session));
            continue;
        }
        if let Some(code) = status
            && !session.stopped()
        {
            log.record(&session_end_line(&session, code));
        }
        ended.push((session.id.clone(), status));
    }
    unended.sort_by_key(|(index, _)| *index);
    *sessions = unended.into_iter().map(|(_, session)| session).collect();
    ended.sort_by_key(|(id, _)| ids.iter().position(|named| named == id));
    (ended, errors)
}

/// Dismisses every pending tab's pair after presentation detachment
/// (EON-C18): each stays on as its tab's Files, and its tab's first pane
/// starts.
fn dismiss_pending_pairs(state: &mut SupervisorState, inputs: &Inputs, config: &Path) {
    if state.workspaces.is_none() || state.start_pump.durability.sync_pending() {
        return;
    }
    let before = state
        .start_pump
        .checkpoint_enabled()
        .then(|| structural::terminals(state));
    let generation = state.component_generation.clone();
    let capture = capture_reads(state, inputs, Some(&generation));
    state.start_pump.arm(capture);
    let result =
        state.with_workspace_operations(inputs, config, true, None, |workspace, operate| {
            workspace.dismiss_pending_pairs(operate)
        });
    state.start_pump.disarm();
    report_session_end(result, "Cannot dismiss pending tab", &state.log);
    if let Some(before) = before {
        state.publish_observed_terminals(inputs, &before, true);
    }
}

fn reap_presentation(
    state: &mut SupervisorState,
    inputs: &Inputs,
    config: &Path,
) -> Result<bool, String> {
    let exited = match state.venus.as_mut() {
        Some(process) => process.exited()?,
        None => None,
    };
    let Some(status) = exited else {
        return Ok(false);
    };
    state.venus = None;
    if !status.success() {
        state.venus_path = None;
    }
    if state.stopping.is_none() {
        // Dismissing a pending pair starts its tab's first terminal.
        dismiss_pending_pairs(state, inputs, config);
        state.show_detach_notice(!status.success());
    }
    Ok(true)
}

fn validate_reload(inputs: &Inputs, venus: &Path, versions: [u16; 3]) -> Result<(), String> {
    let expected = inputs
        .presentation_protocols
        .as_ref()
        .map_err(Clone::clone)?;
    for ((name, requested), expected) in ["EONW", "ORBS", "ORBF"]
        .into_iter()
        .zip(versions)
        .zip(expected)
    {
        if requested != *expected {
            return Err(format!(
                "Venus uses {name} {requested}, but this window uses {expected}; move to a fresh window"
            ));
        }
    }
    if !immutable_store_executable(venus, Path::new("/nix/store"))
        .map_err(|error| format!("cannot inspect Venus: {error}"))?
    {
        return Err("Venus must be a canonical immutable executable in /nix/store; bundle reload is unavailable".into());
    }
    Ok(())
}

fn immutable_store_executable(path: &Path, store: &Path) -> io::Result<bool> {
    let metadata = fs::metadata(path)?;
    let mode = metadata.permissions().mode();
    Ok(path.starts_with(store)
        && fs::canonicalize(path)?.as_os_str() == path.as_os_str()
        && metadata.is_file()
        && mode & 0o111 != 0
        && mode & 0o222 == 0)
}

fn reload_presentation(
    state: &mut SupervisorState,
    inputs: &Inputs,
    config: &Path,
    runtime: &Path,
    target: &Path,
) -> Result<(), Failure> {
    let focused = |state: &mut SupervisorState| {
        if let Some(venus) = &mut state.venus {
            return venus.read_native_focus() && venus.viewing();
        }
        false
    };
    if !focused(state) {
        return Err(failure(
            "reload-refused",
            "Reload requires a focused Eon window; native focus is absent or unknown",
        ));
    }
    let parsed = managed_environment::ParsedConfig::read(config)
        .map_err(|detail| failure("reload-refused", detail))?;
    parsed
        .validate(&inputs.defaults)
        .map_err(|detail| failure("reload-refused", detail))?;
    parsed.warn(Some(&state.log));
    let terminal = parsed
        .terminal_presentation(&inputs.defaults)
        .map_err(|detail| failure("reload-refused", detail))?;
    let bar = window_bar(LaunchMode::Workspace, &parsed, inputs)
        .map_err(|detail| failure("reload-refused", detail))?;
    let candidate = venus_command(
        inputs,
        target,
        config,
        &runtime.join("eon.sock"),
        LaunchMode::Workspace,
        &terminal,
        &bar,
        &state.application_id,
        state.decorations,
        parsed.warning_close_last_tab(&inputs.defaults),
        parsed.animate_working_badge(&inputs.defaults),
        parsed.number_keys(&inputs.defaults),
    );
    let accepted = state.venus.as_ref().unwrap();
    // Both launch paths use flags resolved by this supervisor.
    let recover = |path: &Path| {
        let mut command = venus_process_command(inputs, path, config, LaunchMode::Workspace);
        command.args(&accepted.arguments);
        for (key, value) in &accepted.font_environment {
            match value {
                Some(value) => command.env(key, value),
                None => command.env_remove(key),
            };
        }
        (path.to_path_buf(), command)
    };
    let rollback = recover(&accepted.executable);
    let fallback = (accepted.executable != inputs.venus).then(|| recover(&inputs.venus));
    if !focused(state) {
        return Err(failure(
            "reload-refused",
            "Eon lost keyboard focus before reload; nothing replaced",
        ));
    }
    // Intentional replacement must not dismiss pending pickers or show a detach notice.
    drop(state.venus.take());
    let mut errors = Vec::new();
    for (path, command) in [(target.to_owned(), candidate), rollback]
        .into_iter()
        .chain(fallback)
    {
        match PresentationProcess::start(
            command,
            true,
            state.workspace_snapshot(),
            PRESENTATION_ADMISSION_TIMEOUT,
            &mut state.sessions,
            &state.log,
        ) {
            Ok(venus) => {
                state.venus = Some(venus);
                state.venus_path = Some(path);
                return if errors.is_empty() {
                    if let Some(quotas) = &mut state.quotas {
                        quotas.show(&bar.widgets);
                    }
                    Ok(())
                } else {
                    Err(failure(
                        "reload-presentation-failed",
                        format!(
                            "{}; presentation restored with {}",
                            errors.join("; "),
                            state.venus_path.as_ref().unwrap().display()
                        ),
                    ))
                };
            }
            Err(error) => {
                state
                    .log
                    .record(&format!("Venus reload {}: {error}", path.display()));
                errors.push(error);
            }
        }
    }
    state.show_detach_notice(true);
    Err(failure(
        "reload-rollback-failed",
        format!(
            "{}; terminals and layout remain live for window attach",
            errors.join("; ")
        ),
    ))
}

pub(super) fn supervisor_lock_path(root: &Path, generation: &str) -> PathBuf {
    root.join(format!("supervisor-{generation}.lock"))
}

pub(super) type LifecycleLock = crate::private_file::PrivateLock;

/// The lifecycle lock by `deadline`; `None` while a live owner holds it.
fn open_lifecycle(path: &Path, deadline: Instant) -> Result<Option<LifecycleLock>, String> {
    #[cfg(test)]
    crate::fixtures::assert_not_update_validator("the lifecycle lock");
    #[cfg(test)]
    if let Some(marker) = env::var_os("EON_TEST_LIFECYCLE_MARKER") {
        fs::write(marker, b"locking").map_err(|error| error.to_string())?;
    }
    match LifecycleLock::acquire(path, crate::private_file::Access::Create, false, deadline) {
        Ok(lock) => Ok(Some(lock)),
        Err(error) if error.kind() == io::ErrorKind::WouldBlock => Ok(None),
        Err(error) => Err(format!(
            "cannot lock Eon supervisor lifecycle {}: {error}",
            path.display()
        )),
    }
}

/// Called while holding the lifecycle lock; no IDs are published before this barrier.
fn replacement_id_range(mut now: impl FnMut() -> io::Result<Duration>) -> Result<usize, String> {
    let mut sample =
        || now().map_err(|error| format!("cannot read supervisor boot clock: {error}"));
    let range = usize::try_from(sample()?.as_millis())
        .map_err(|_| "capacity: supervisor boot clock exceeds identity range")?;
    if range == 0 {
        return Err("capacity: a replacement cannot use identity range zero".into());
    }
    thread::sleep(Duration::from_millis(1));
    while sample()?.as_millis() <= range as u128 {
        thread::sleep(Duration::from_millis(1));
    }
    Ok(range)
}

pub(super) fn lock_supervisor_lifecycle(path: &Path) -> Result<LifecycleLock, String> {
    let deadline = Instant::now() + SESSION_CLEANUP_TIMEOUT.saturating_add(Duration::from_secs(1));
    open_lifecycle(path, deadline)?.ok_or_else(|| {
        format!(
            "timed out waiting for Eon supervisor lifecycle {}",
            path.display()
        )
    })
}

pub(super) fn try_lock_supervisor_lifecycle(path: &Path) -> Result<Option<LifecycleLock>, String> {
    #[cfg(test)]
    if let Some((expected, runtime, owner)) = tests::ENDING_OWNER.take() {
        assert_eq!(path, expected);
        cleanup_metadata(&runtime)?;
        drop(owner);
        tests::CHECK_REPLACEMENT.set(true);
    }
    open_lifecycle(path, Instant::now())
}

/// Who asks over the workspace socket: the supervised presentation process
/// by its peer identity, including its process start identity, and every
/// other client, with or without a caller or peer identity, the owner
/// (EON-C10 Control authority).
fn principal(
    venus: Option<&PresentationProcess>,
    peer: Option<(libc::pid_t, libc::uid_t)>,
) -> Principal {
    if venus.is_some_and(|venus| venus.is_native_peer(peer)) {
        Principal::Native
    } else {
        Principal::Owner
    }
}

/// Serves one control request: a `Subscribe` keeps its connection for the
/// event stream (EON-C39), and every other request gets one reply. The turn's
/// events, the request's change included, are published first and written
/// before the reply as far as each subscriber takes them without waiting.
fn dispatch(
    incoming: Incoming,
    state: &mut SupervisorState,
    inputs: &Inputs,
    config: &Path,
    runtime: &Path,
    generation: &str,
    peer: Option<(libc::pid_t, libc::uid_t)>,
) -> Dispatched {
    let principal = principal(state.venus.as_ref(), peer);
    dispatch_as(
        incoming, principal, state, inputs, config, runtime, generation,
    )
}

/// [`dispatch`] for an established principal. Caller-free lifecycle inspection
/// reads the current state. Other requests reconcile before admission.
fn dispatch_as(
    incoming: Incoming,
    principal: Principal,
    state: &mut SupervisorState,
    inputs: &Inputs,
    config: &Path,
    runtime: &Path,
    generation: &str,
) -> Dispatched {
    dispatch_expected(
        incoming, principal, state, inputs, config, runtime, generation, None,
    )
}

/// The one-shot recovery launch must not follow an implicit change of shown
/// session. External callers retain ordinary routing and wire semantics.
#[expect(
    clippy::too_many_arguments,
    reason = "dispatch scope and expected session"
)]
fn dispatch_expected(
    incoming: Incoming,
    principal: Principal,
    state: &mut SupervisorState,
    inputs: &Inputs,
    config: &Path,
    runtime: &Path,
    generation: &str,
    expected: Option<&str>,
) -> Dispatched {
    let request = match incoming {
        Incoming::Stop(target) => {
            super::diagnostics::bench_trace("dispatch_begin", "");
            if state.stopping.is_none() {
                reconcile(state, inputs, config);
            }
            let reply = match admission::admit(
                principal,
                None,
                admission::STOP,
                state.agents.terminal_access,
            ) {
                Ok(()) => stop_window(&target, state, runtime, generation),
                Err(error) => Dispatched::Stop(stop_failure(error), false),
            };
            super::diagnostics::bench_trace("dispatch_end", "");
            state.serve_subscribers(Instant::now());
            return reply;
        }
        Incoming::Request(request) => request,
    };
    if request.caller.is_none()
        && matches!(
            request.action,
            Action::Workspace(
                WorkspaceAction::InspectRuntime | WorkspaceAction::InspectPresentation
            )
        )
    {
        return match admit_request(principal, &request, state, generation) {
            Ok(_) => {
                dispatch_control_request(request, state, inputs, config, runtime, generation).into()
            }
            Err(error) => Dispatched::Reply(refused(&request.action, error), false),
        };
    }
    super::diagnostics::bench_trace("dispatch_begin", "");
    if state.stopping.is_none() {
        let deadline = Instant::now() + Duration::from_secs(1);
        reconcile(state, inputs, config);
        if matches!(
            request.action,
            Action::ClosePane { .. }
                | Action::CloseColumn { .. }
                | Action::Workspace(
                    WorkspaceAction::CloseTab { .. } | WorkspaceAction::CloseWorkspace { .. }
                )
                | Action::DismissPopup(_)
                | Action::InvokePopup {
                    intent: InvokeIntent::Toggle,
                    expected_instance: Some(_),
                    ..
                }
        ) {
            // Orbit can close its lease before its host exits. Share one
            // deadline across all peers before deciding what would survive.
            while state.sessions.iter().any(RunningSession::reap_pending) {
                let left = deadline.saturating_duration_since(Instant::now());
                if left.is_zero() {
                    break;
                }
                thread::sleep(IDLE.min(left));
                reconcile(state, inputs, config);
            }
        }
    }
    let expected_error = |state: &SupervisorState| {
        expected
            .filter(|expected| {
                !state
                    .workspaces
                    .as_ref()
                    .is_some_and(|set| set.snapshot().workspace == *expected)
            })
            .map(|_| {
                failure(
                    "session-changed",
                    "the recovered session is no longer shown",
                )
            })
    };
    let required = match expected_error(state).map_or_else(
        || admit_request(principal, &request, state, generation),
        Err,
    ) {
        Ok(required) => required,
        Err(error) => {
            super::diagnostics::bench_trace("dispatch_end", "");
            state.serve_subscribers(Instant::now());
            return Dispatched::Reply(refused(&request.action, error), false);
        }
    };
    if let Err(error) = state.confirm_before_change(inputs, config, &request, required.effects) {
        return Dispatched::Reply(refused(&request.action, error), false);
    }
    if state.start_pump.checkpoint_stop_requested() {
        return Dispatched::Reply(
            refused(
                &request.action,
                failure("stop-incomplete", "window is stopping"),
            ),
            false,
        );
    }
    if required.effects.contains(admission::Effect::Run)
        && let Err(error) = state.repair_before_start(inputs, config)
    {
        return Dispatched::Reply(refused(&request.action, error), false);
    }
    if state.start_pump.checkpoint_stop_requested() {
        return Dispatched::Reply(
            refused(
                &request.action,
                failure("stop-incomplete", "window is stopping"),
            ),
            false,
        );
    }
    // Check again after publication waits, which can serve independent
    // navigation before the ordinary request takes its effect.
    if let Some(error) = expected_error(state) {
        return Dispatched::Reply(refused(&request.action, error), false);
    }
    if matches!(request.action, Action::Subscribe { .. }) && state.stopping.is_none() {
        let reply = match subscribe(state, &request, generation) {
            Ok(subscriber) => Dispatched::Subscribe(Box::new(subscriber)),
            Err(error) => {
                Dispatched::Reply(ControlResponse::Workspace(Response::Failure(error)), false)
            }
        };
        super::diagnostics::bench_trace("dispatch_end", "");
        return reply;
    }
    super::diagnostics::bench_trace("request", &request.id);
    // Registration can check the home directory before submitting work.
    let capture = (required.effects.contains(admission::Effect::Run)
        || (state.start_pump.checkpoint_enabled()
            && structural::tracks_checkpoint(&request.action)))
    .then(|| capture_reads(state, inputs, Some(generation)))
    .flatten();
    state.start_pump.arm(capture);
    if state.stopping.is_none()
        && matches!(
            request.action,
            Action::Workspace(
                WorkspaceAction::NewWorkspace { .. } | WorkspaceAction::RenameWorkspace { .. }
            )
        )
    {
        let accepted = (|| {
            let caller = caller_session(state, &request)?;
            if matches!(
                request.action,
                Action::Workspace(WorkspaceAction::NewWorkspace { .. })
            ) {
                managed_environment::shell_command(config, &inputs.defaults, Some(&state.log))
                    .map_err(|detail| failure("invalid-config", detail))?;
            }
            let workspaces = state
                .workspaces
                .as_mut()
                .ok_or_else(|| failure("session-unavailable", "eonbase has no Eon session"))?;
            let operation = workspaces.prepare_registration(
                &request.id,
                caller.as_deref(),
                &request.action,
                |path| {
                    workspace::inspect_directory(
                        path.to_owned(),
                        &mut |until| state.start_pump.wait(until),
                        workspace::check_directory,
                    )
                },
            )?;
            let mut request = request;
            // Pin rename to the confirmed member before releasing the control turn.
            if let session_registry::Operation::Rename { id, .. } = &operation
                && let Action::Workspace(WorkspaceAction::RenameWorkspace { workspace, .. }) =
                    &mut request.action
            {
                *workspace = Some(WorkspaceTarget::PersistentId(format!("ps-{id}")));
            }
            workspaces.reserve_registration(&request.id)?;
            let creates = matches!(operation, session_registry::Operation::Create { .. });
            let submitted = match state.registry_worker.as_mut() {
                Some(worker) if creates && worker.is_idle() && !workspaces.has_sessions() => {
                    Err(workspace::generation_ending(None))
                }
                Some(worker) => worker
                    .submit(operation)
                    .map_err(|error| error.into_control()),
                None => Err(failure(
                    "session-registry",
                    "registry worker is unavailable",
                )),
            };
            if let Err(error) = submitted {
                workspaces.release_registration(&request.id);
                return Err(error);
            }
            state.registry_pending = Some(RegistryPending::Action {
                request,
                stream: None,
                principal,
            });
            Ok(())
        })();
        state.start_pump.disarm();
        return match accepted {
            Ok(()) => Dispatched::Deferred,
            Err(error) => {
                Dispatched::Reply(ControlResponse::Workspace(Response::Failure(error)), false)
            }
        };
    }
    let reply = dispatch_control_request(request, state, inputs, config, runtime, generation);
    state.start_pump.disarm();
    super::diagnostics::bench_trace("dispatch_end", "");
    state.serve_subscribers(Instant::now());
    if state
        .edit_queues
        .iter()
        .any(|q| q.streams.back().is_some_and(Option::is_none))
    {
        return Dispatched::Deferred;
    }
    reply.into()
}

/// Refuses `request` before any effect, with the refusals that precede
/// admission today first, so every observable failure stays as it was:
/// while a Stop is incomplete only runtime inspection is answered (EON-C11),
/// and a terminal-content command without a workspace owner is
/// `session-unavailable`. Neither changes anything.
fn admit_request(
    principal: Principal,
    request: &Request,
    state: &SupervisorState,
    generation: &str,
) -> Result<admission::Required, Failure> {
    let action = &request.action;
    if matches!(action, Action::Protect(_) | Action::Unprotect(_)) {
        return Err(failure("unavailable", "close permission is unavailable"));
    }
    if state.stopping.is_some()
        && !matches!(
            action,
            Action::Workspace(
                WorkspaceAction::InspectRuntime | WorkspaceAction::InspectPresentation
            )
        )
    {
        let code = if matches!(
            action,
            Action::Workspace(WorkspaceAction::ReloadPresentation { .. })
        ) {
            "reload-refused"
        } else {
            "stop-incomplete"
        };
        let detail = stop_incomplete(launch_mode(state), state.window.as_deref(), generation);
        return Err(failure(code, detail));
    }
    // The caller as routing will resolve it.
    let caller = match &request.caller {
        None => Some(None),
        Some(caller) => live_caller(state, caller).map(Some),
    };
    let routed = caller
        .as_ref()
        .and_then(|caller| Some((state.workspaces.as_ref()?, caller.as_deref())));
    let required = workspace::required_effects(action, routed);
    if required.governed && state.workspaces.is_none() {
        return Err(failure("session-unavailable", "eonbase has no Eon session"));
    }
    admission::admit(
        principal,
        Some(request),
        required,
        state.agents.terminal_access,
    )
    .map(|()| required)
}

/// A refusal in the response kind `action` expects.
fn refused(action: &Action, error: Failure) -> ControlResponse {
    match action {
        Action::Workspace(
            WorkspaceAction::Present { .. }
            | WorkspaceAction::ReloadPresentation { .. }
            | WorkspaceAction::InspectRuntime
            | WorkspaceAction::InspectPresentation,
        ) => ControlResponse::Lifecycle(LifecycleResponse::Failure(error)),
        _ => ControlResponse::Workspace(Response::Failure(error)),
    }
}

/// Accepts a subscription, which changes no selection, shown workspace or
/// popup and never counts as an attached Venus (EON-C39).
fn subscribe(
    state: &mut SupervisorState,
    request: &Request,
    generation: &str,
) -> Result<Subscriber, Failure> {
    let Action::Subscribe { filter, after } = &request.action else {
        unreachable!("only a Subscribe subscribes");
    };
    let caller = caller_session(state, request)?;
    let projection = state.projection().ok_or_else(|| match state.workspaces {
        Some(_) => workspace::generation_ending(None),
        None => failure("session-unavailable", "eonbase has no Eon session"),
    })?;
    let window = state.window.clone();
    state.subscribers.subscribe(
        projection,
        filter,
        after.as_ref(),
        caller.as_deref(),
        generation,
        window,
        Instant::now(),
    )
}

/// Why generation `generation`, in independent window `window` or the
/// default namespace, refuses requests after a failed Stop. Eon names the
/// exact lifetime to retry (EON-C8); eonbase keeps its generation form.
fn stop_incomplete(mode: LaunchMode, window: Option<&str>, generation: &str) -> String {
    match mode {
        LaunchMode::Workspace => format!(
            "window cleanup is incomplete; retry `{}`",
            super::windows::stop_command(window, generation)
        ),
        LaunchMode::Terminal => {
            format!("generation cleanup is incomplete; retry `eonbase stop {generation}`")
        }
    }
}

/// Answers the Reserved Stop of `target`, also while an earlier Stop is
/// incomplete, so it retries that Stop (EON-C11).
fn stop_window(
    target: &str,
    state: &mut SupervisorState,
    runtime: &Path,
    generation: &str,
) -> Dispatched {
    if target != generation {
        let error = failure(
            "generation-mismatch",
            format!("supervisor owns generation {generation}, not {target}"),
        );
        return Dispatched::Stop(stop_failure(error), false);
    }
    let result = stop_generation_sessions(state, runtime, launch_mode(state));
    stop_reply(generation, result)
}

fn stop_reply(generation: &str, result: Result<Vec<String>, String>) -> Dispatched {
    let shutdown = result.is_ok();
    let reply = match result {
        Ok(terminals) => eon_workspace_protocol::stop::Reply::Stopped {
            generation: generation.into(),
            terminals,
        },
        Err(detail) => stop_failure(failure("stop-failed", detail)),
    };
    Dispatched::Stop(reply, shutdown)
}

fn launch_mode(state: &SupervisorState) -> LaunchMode {
    if state.workspaces.is_some() || state.running.is_some() {
        LaunchMode::Workspace
    } else {
        LaunchMode::Terminal
    }
}

fn dispatch_control_request(
    request: Request,
    state: &mut SupervisorState,
    inputs: &Inputs,
    config: &Path,
    runtime: &Path,
    generation: &str,
) -> (ControlResponse, bool) {
    structural::dispatch(request, state, inputs, config, runtime, generation, None)
}

fn dispatch_workspace_request(
    request: Request,
    state: &mut SupervisorState,
    inputs: &Inputs,
    config: &Path,
    runtime: &Path,
    generation: &str,
    registration: Option<Registration>,
) -> (ControlResponse, bool) {
    let mode = launch_mode(state);
    match request {
        Request {
            action:
                Action::Workspace(WorkspaceAction::ReloadPresentation {
                    venus,
                    eonw,
                    orbs,
                    orbf,
                }),
            ..
        } => {
            let result = if mode != LaunchMode::Workspace {
                Err(failure(
                    "reload-refused",
                    "Reload is available only for full Eon windows",
                ))
            } else {
                validate_reload(inputs, Path::new(&venus), [eonw, orbs, orbf])
                    .map_err(|detail| failure("reload-refused", detail))
                    .and_then(|()| {
                        reload_presentation(state, inputs, config, runtime, Path::new(&venus))
                    })
            };
            let response = match result {
                Ok(()) => runtime_status(inputs, generation, state, mode, None)
                    .map(LifecycleResponse::Runtime)
                    .unwrap_or_else(|detail| {
                        LifecycleResponse::Failure(failure("reload-presentation-failed", detail))
                    }),
                Err(error) => LifecycleResponse::Failure(error),
            };
            (ControlResponse::Lifecycle(response), false)
        }
        Request {
            action:
                Action::Workspace(
                    WorkspaceAction::InspectRuntime | WorkspaceAction::InspectPresentation,
                ),
            caller,
            ..
        } => {
            // The terminal running the inspection is not one it asks about.
            let exclude = caller.and_then(|caller| {
                state
                    .sessions
                    .iter()
                    .find(|session| session.is_terminal(&caller))
                    .map(|session| session.id.clone())
            });
            (
                ControlResponse::Lifecycle(runtime_reply(
                    inputs,
                    generation,
                    state,
                    mode,
                    exclude.as_deref(),
                )),
                false,
            )
        }
        Request {
            action:
                Action::Workspace(WorkspaceAction::Present {
                    workspace: expected,
                }),
            ..
        } => {
            if expected != (mode == LaunchMode::Workspace) {
                return (
                    ControlResponse::Lifecycle(LifecycleResponse::Failure(failure(
                        "launch-mode-mismatch",
                        format!("supervisor owns {} mode", mode.name()),
                    ))),
                    false,
                );
            }
            if state.sessions.is_empty() {
                return (
                    ControlResponse::Lifecycle(LifecycleResponse::Failure(failure(
                        "generation-ending",
                        "the last terminal exited while Eon Desktop was reopening",
                    ))),
                    !state.failed_starts.running(),
                );
            }
            let result = reap_presentation(state, inputs, config).and_then(|_| {
                if let Some(venus) = state.venus.as_mut() {
                    #[cfg(test)]
                    tests::before_present_write(venus);
                    let Err(detail) = venus.present() else {
                        return Ok(());
                    };
                    // The control peer can close before the child has an exit status.
                    if !venus.wait_for_exit()? || !reap_presentation(state, inputs, config)? {
                        return Err(detail);
                    }
                }
                let socket = if mode == LaunchMode::Workspace {
                    runtime.join("eon.sock")
                } else {
                    state
                        .sessions
                        .first()
                        .ok_or("eonbase has no live terminal")?
                        .endpoint
                        .clone()
                };
                let parsed = managed_environment::ParsedConfig::read(config)?;
                parsed.warn(Some(&state.log));
                let terminal = parsed.terminal_presentation(&inputs.defaults)?;
                let bar = window_bar(mode, &parsed, inputs)?;
                let venus = state.venus_path.as_deref().unwrap_or(&inputs.venus);
                let command = venus_command(
                    inputs,
                    venus,
                    config,
                    &socket,
                    mode,
                    &terminal,
                    &bar,
                    &state.application_id,
                    state.decorations,
                    parsed.warning_close_last_tab(&inputs.defaults),
                    parsed.animate_working_badge(&inputs.defaults),
                    parsed.number_keys(&inputs.defaults),
                );
                state.venus = Some(
                    PresentationProcess::start(
                        command,
                        true,
                        state.workspace_snapshot(),
                        PRESENTATION_ADMISSION_TIMEOUT,
                        &mut state.sessions,
                        &state.log,
                    )
                    .inspect_err(|_| state.venus_path = None)?,
                );
                if let Some(quotas) = &mut state.quotas {
                    quotas.show(&bar.widgets);
                }
                Ok(())
            });
            match result.and_then(|()| {
                state.notices.close();
                runtime_status(inputs, generation, state, mode, None)
            }) {
                Ok(runtime) => (
                    ControlResponse::Lifecycle(LifecycleResponse::Runtime(runtime)),
                    false,
                ),
                Err(detail) => (
                    ControlResponse::Lifecycle(LifecycleResponse::Failure(failure(
                        "presentation-unavailable",
                        detail,
                    ))),
                    false,
                ),
            }
        }
        Request {
            action: Action::Workspace(WorkspaceAction::CloseWorkspace { .. }),
            ..
        } => closed(close_target(
            &request,
            state,
            runtime,
            generation,
            "session-close-failed",
        )),
        Request {
            action: Action::Workspace(WorkspaceAction::CloseTab { .. }),
            ..
        } => closed(close_target(
            &request,
            state,
            runtime,
            generation,
            "tab-close-failed",
        )),
        Request {
            action: Action::CloseColumn { ref consent, .. },
            ..
        } => closed(close_workspace_column(
            &request,
            consent.as_ref(),
            state,
            runtime,
            generation,
        )),
        Request {
            action: Action::ClosePane { .. },
            ..
        } => closed(close_target(
            &request,
            state,
            runtime,
            generation,
            "pane-close-failed",
        )),
        Request {
            action:
                Action::ReadTerminal { .. }
                | Action::ReadTerminalHistory { .. }
                | Action::SendTerminal { .. },
            ..
        } => (
            ControlResponse::Workspace(
                terminal_access(request, state).unwrap_or_else(Response::Failure),
            ),
            false,
        ),
        Request {
            action: Action::EditTerminalHistory { .. },
            ..
        } => (
            ControlResponse::Workspace(
                edit_terminal_history(request, state, inputs, config)
                    .unwrap_or_else(Response::Failure),
            ),
            false,
        ),
        request => {
            if state.workspaces.is_none() {
                return (
                    ControlResponse::Workspace(Response::Failure(failure(
                        "session-unavailable",
                        "eonbase has no Eon session",
                    ))),
                    false,
                );
            }
            let caller = match caller_session(state, &request) {
                Ok(caller) => caller,
                Err(error) => return (ControlResponse::Workspace(Response::Failure(error)), false),
            };
            if matches!(
                request.action,
                Action::Workspace(WorkspaceAction::NewWorkspace { .. })
            ) && let Err(detail) =
                managed_environment::shell_command(config, &inputs.defaults, Some(&state.log))
            {
                return (
                    ControlResponse::Workspace(Response::Failure(failure(
                        "invalid-config",
                        detail,
                    ))),
                    false,
                );
            }
            let Some(workspace) = &mut state.workspaces else {
                unreachable!("reconciliation keeps the workspace owner");
            };
            let reply_workspace =
                match workspace
                    .caller_workspace_id(caller.as_deref())
                    .and_then(|caller| match &request.action {
                        Action::Workspace(WorkspaceAction::InspectWorkspace {
                            workspace: target,
                        }) => workspace.inspected_workspace_id(target).map(Some),
                        _ => Ok(caller),
                    }) {
                    Ok(workspace) => workspace,
                    Err(error) => {
                        return (ControlResponse::Workspace(Response::Failure(error)), false);
                    }
                };
            // A queue jump is the FocusAttention of its target in the target's
            // workspace, which it shows; an empty queue is rejected and changes
            // nothing (EON-C31, EON-C33).
            let (mut action, jump) = match (request.action, &state.attention) {
                (action @ (Action::NextAttention | Action::PreviousAttention), Some(attention)) => {
                    let Some((target_workspace, action, key)) = attention.jump(
                        &workspace.snapshots(),
                        matches!(action, Action::NextAttention),
                    ) else {
                        return (
                            ControlResponse::Workspace(Response::Failure(failure(
                                "no-attention",
                                "No agent needs attention",
                            ))),
                            false,
                        );
                    };
                    (action, Some((target_workspace, key)))
                }
                (action, _) => (action, None),
            };
            if matches!(
                action,
                Action::ToggleSidebar | Action::SetSidebar { open: true }
            ) && state.attention.as_ref().is_none_or(|owner| {
                owner.sidebar() == eon_workspace_protocol::current::Sidebar::Off
            }) {
                return (
                    ControlResponse::Workspace(Response::Failure(failure(
                        "unavailable",
                        "the agent sidebar is off; set [sidebar] enabled = true",
                    ))),
                    false,
                );
            }
            if let Err(error) =
                workspace.preflight_popup_show(&request.id, caller.as_deref(), &action)
            {
                return (ControlResponse::Workspace(Response::Failure(error)), false);
            }
            let previous_terminal = matches!(
                action,
                Action::Workspace(WorkspaceAction::FocusId(_)) | Action::RevealFiles { .. }
            )
            .then(|| workspace.shown_terminal());
            let accepted = matches!(
                action,
                Action::ToggleSidebar | Action::SetSidebar { .. } | Action::FocusAttention { .. }
            )
            .then(|| action.clone());
            let visit = match &action {
                Action::Workspace(WorkspaceAction::SetTabDirectory { directory, .. }) => {
                    Some(directory.clone())
                }
                _ => None,
            };
            // Alt+Z and Alt+Shift+Y on a live pair switch its screen or hide it
            // (EON-C18).
            let pair_switch = match &mut action {
                Action::InvokePopup {
                    tab, entry, intent, ..
                } => workspace
                    .pair(caller.as_deref(), tab, entry)
                    .and_then(|(session, shown)| {
                        // The identity the pair was launched with (pair_command).
                        let endpoint = &state
                            .sessions
                            .iter()
                            .find(|running| running.id == session)?
                            .endpoint;
                        let id = pair::client_id(endpoint);
                        let marker = pair::marker(endpoint);
                        let (quick, starting) =
                            pair::quick_search_state(&marker, Instant::now(), &state.log);
                        let (dispatched, switch) =
                            pair::plan(entry, *intent, shown, quick, starting);
                        *intent = dispatched;
                        let cancel_leave = entry.as_str() == PROJECT_ENTRY && starting;
                        Some((switch, id, session.to_owned(), marker, cancel_leave))
                    }),
                _ => None,
            };
            // The shown Workspaces picker's own key keeps it shown and presses Enter in it, so
            // it confirms the highlighted row instead of hiding the picker (EON-C33).
            let picker_confirm = match &mut action {
                Action::InvokePopup {
                    tab, entry, intent, ..
                } if *intent == InvokeIntent::Toggle => workspace
                    .shown_picker(caller.as_deref(), tab, entry)
                    .inspect(|_| *intent = InvokeIntent::Focus),
                _ => None,
            };
            // Scrollback reads the tab's shown terminal and writes its
            // snapshot before its popup starts the editor on it (EON-C10).
            // The window key is the person's; a terminal's request is an
            // agent's read, which `[agents] terminal_access` governs.
            let snapshot = match &action {
                Action::InvokePopup {
                    tab, entry, intent, ..
                } => match workspace.scrollback_source(caller.as_deref(), tab, entry, *intent) {
                    Some((target, terminal)) => match scrollback_snapshot(
                        &mut state.sessions,
                        &mut state.scrollback,
                        &target,
                        &terminal,
                        &state.log,
                    ) {
                        Ok(snapshot) => Some(snapshot),
                        Err(detail) => {
                            return (
                                ControlResponse::Workspace(Response::Failure(failure(
                                    "popup-start",
                                    detail,
                                ))),
                                false,
                            );
                        }
                    },
                    None => None,
                },
                _ => None,
            };
            // The terminal Scrollback's popup starts as, once its snapshot
            // records it.
            let mut marked = None;
            let direct_cross_workspace = jump.is_none()
                && accepted.as_ref().is_some_and(|action| {
                    matches!(action, Action::FocusAttention { tab, .. }
                    if workspace.attention_destination(caller.as_deref(), tab).is_some())
                });
            let dismissal = workspace.paneless_dismissal(caller.as_deref(), &action);
            if dismissal
                .as_ref()
                .is_some_and(|tab| workspace.last_popup(tab))
            {
                return closed(close_target(
                    &Request { action, ..request },
                    state,
                    runtime,
                    generation,
                    "popup-stop",
                ));
            }
            let mut edited = None;
            let can_start =
                workspace::required_effects(&action, Some((workspace, caller.as_deref())))
                    .effects
                    .contains(admission::Effect::Run);
            let log = Arc::clone(&state.log);
            let result = state
                .with_workspace_operations(
                    inputs,
                    config,
                    can_start,
                    Some(&request.id),
                    |workspace, operate| match (&jump, &action) {
                        (Some((target_workspace, _)), Action::FocusAttention { tab, target }) => {
                            workspace
                                .jump(
                                    &request.id,
                                    caller.as_deref(),
                                    target_workspace,
                                    tab,
                                    target,
                                    None,
                                )
                                .map(|()| None)
                        }
                        (_, Action::Edit { file }) => workspace
                            .edit(
                                &request.id,
                                caller.as_deref(),
                                file.clone(),
                                |directory, file, live, available| {
                                    managed_environment::prepare_edit(
                                        config,
                                        &inputs.defaults,
                                        &inputs.managed,
                                        directory,
                                        file,
                                        live,
                                        available,
                                        Some(&log),
                                    )
                                },
                                &mut *operate,
                            )
                            .map(Some),
                        _ => workspace
                            .apply_action(
                                &request.id,
                                caller.as_deref(),
                                action,
                                registration,
                                |command, directory| {
                                    managed_environment::prepare_popup_command(
                                        &snapshot_command(command, snapshot.as_ref()),
                                        &inputs.managed,
                                        directory,
                                        config,
                                        Some(runtime),
                                        &inputs.defaults,
                                        Some(&log),
                                    )
                                },
                                |operation| {
                                    mark_before_start(
                                        snapshot.as_ref(),
                                        &mut marked,
                                        operation,
                                        &mut *operate,
                                    )
                                },
                            )
                            .map(|()| None),
                    },
                )
                .and_then(|reuse| match reuse {
                    Some(workspace::EditOutcome::Reuse(reuse)) => {
                        enqueue_edit_reuse(&mut state.edit_queues, reuse)
                    }
                    Some(workspace::EditOutcome::Started(target)) => {
                        edited = Some(target);
                        Ok(())
                    }
                    None => Ok(()),
                });
            let workspace = state.workspaces.as_ref().unwrap();
            if let Some(snapshot) = snapshot {
                settle_snapshot(
                    &mut state.scrollback,
                    snapshot,
                    marked,
                    result.is_ok(),
                    &state.sessions,
                    &state.log,
                );
            }
            if result.is_ok()
                && let Some(directory) = visit
            {
                record_visit(inputs, config, &state.log, &directory, &mut state.visits);
            }
            if result.is_ok()
                && let Some((mut switch, id, session, marker, cancel_leave)) = pair_switch
            {
                if cancel_leave {
                    pair::forget_leave(&marker);
                }
                let sessions = &state.sessions;
                let blocked = pair::leave_pending(&marker)
                    || sessions
                        .iter()
                        .any(|r| r.id == session && r.leave_key_in_flight());
                if switch == pair::Switch::ShowQuickSearch && blocked {
                    pair::quick_search_reopen(&marker, Instant::now());
                    switch = pair::Switch::None;
                }
                let ya = inputs.managed.shell_bin.as_ref().map(|bin| bin.join("ya"));
                state
                    .pair_dispatches
                    .run(switch, ya.as_deref(), id, marker, &state.log);
                // A quick search already up is left in this turn, as the
                // picker's Enter is pressed in it; one still starting waits
                // for later turns.
                if switch == pair::Switch::LeaveQuickSearch
                    && let Some(running) = state
                        .sessions
                        .iter_mut()
                        .find(|running| running.id == session)
                {
                    pair::drive_leave(running, Instant::now(), &state.log);
                }
            }
            if result.is_ok()
                && let Some(picker) = picker_confirm
                && let Some(session) = state
                    .sessions
                    .iter_mut()
                    .find(|session| session.id == picker)
                && let Err(error) = sessions::send_input(session, LeaseInput::Enter, 0, &state.log)
            {
                state.log.record(&format!(
                    "session picker {picker} did not take its key: {}",
                    error.detail
                ));
            }
            if previous_terminal.is_some_and(|before| before != workspace.shown_terminal())
                && let Some(venus) = &mut state.venus
            {
                // Returning to a terminal must wait for a fresh native report.
                venus.focus.terminal = None;
            }
            // Only shown focus sees. A direct cross-workspace focus resets the cursor even
            // when a hidden caller named the terminal already focused in the shown workspace.
            if result.is_ok()
                && let (Some(action), Some(attention)) = (&accepted, &mut state.attention)
            {
                attention.handled(
                    action,
                    jump.map(|(_, key)| key),
                    &workspace.snapshots(),
                    state
                        .venus
                        .as_ref()
                        .is_some_and(PresentationProcess::viewing),
                    direct_cross_workspace,
                );
            }
            let ended = !workspace.has_sessions();
            if result.is_ok()
                && let Some(tab) = dismissal
            {
                state.settle_paneless(&[tab], false);
            }
            let reply = match result {
                Ok(()) if ended => {
                    return closed(scoped_close_response(
                        state,
                        runtime,
                        generation,
                        "popup-stop",
                        reply_workspace.as_deref(),
                    ));
                }
                Ok(()) => state
                    .workspace_snapshot_in(reply_workspace.as_deref())
                    .map_or_else(Response::Failure, |snapshot| match edited {
                        Some(target) => Response::Edited { snapshot, target },
                        None => Response::Snapshot(snapshot),
                    }),
                Err(error) => Response::Failure(error),
            };
            (ControlResponse::Workspace(reply), false)
        }
    }
}

/// Opens the retained history and live area of the pane or popup the
/// request names in the configured editor, in a Scrollback popup over its
/// tab, as the window's Scrollback key does for the terminal a tab shows
/// (EON-C35, EON-C10). Only in the shown workspace's active tab; it changes
/// no active tab, shown workspace or selection. Blocks the supervisor for the
/// read, as `eon pane history` does.
fn edit_terminal_history(
    request: Request,
    state: &mut SupervisorState,
    inputs: &Inputs,
    config: &Path,
) -> Result<Response, Failure> {
    if state.workspaces.is_none() {
        return Err(failure("session-unavailable", "eonbase has no Eon session"));
    }
    let caller = caller_session(state, &request)?;
    let Some(workspace) = &mut state.workspaces else {
        unreachable!("reconciliation keeps the workspace owner");
    };
    let caller = caller.and_then(|caller| workspace.session_target(&caller));
    let Action::EditTerminalHistory { target: id } = &request.action else {
        unreachable!("dispatch routes only history edits here");
    };
    let (target, entry) = workspace.scrollback_target(&request.id, id)?;
    let Some(session) = state
        .sessions
        .iter_mut()
        .find(|session| session.id == target.terminal)
    else {
        return Err(sessions::ended(&target.terminal, false));
    };
    let history = sessions::read_history(session, &state.log)?;
    let (TargetId::Pane(source) | TargetId::Popup(source)) = &target.id;
    let snapshot = state
        .scrollback
        .write(source, &history)
        .map_err(|detail| failure("popup-start", detail))?;
    let mut marked = None;
    let log = Arc::clone(&state.log);
    let result = state.with_workspace_operations(
        inputs,
        config,
        true,
        Some(&request.id),
        |workspace, operate| {
            workspace.apply_action(
                &request.id,
                None,
                Action::InvokePopup {
                    tab: target.tab.clone(),
                    entry,
                    expected_instance: None,
                    intent: InvokeIntent::Toggle,
                },
                None,
                |command, directory| {
                    managed_environment::prepare_popup_command(
                        &snapshot_command(command, Some(&snapshot)),
                        &inputs.managed,
                        directory,
                        config,
                        None,
                        &inputs.defaults,
                        Some(&log),
                    )
                },
                |operation| {
                    mark_before_start(Some(&snapshot), &mut marked, operation, &mut *operate)
                },
            )
        },
    );
    let sessions = &mut state.sessions;
    let log = &state.log;
    let workspace = state.workspaces.as_ref().unwrap();
    let popup = marked.as_ref().map(|session| session.id.clone());
    settle_snapshot(
        &mut state.scrollback,
        snapshot,
        marked,
        result.is_ok(),
        sessions,
        log,
    );
    result.map_err(|error| failure(error.code, error.detail))?;
    let popup = popup
        .and_then(|session| workspace.session_target(&session))
        .ok_or_else(|| failure("popup-start", "the Scrollback popup did not start"))?;
    Ok(Response::Editing(Editing {
        target,
        caller,
        popup,
    }))
}

/// Scrollback's command for one press: `[editor] command` on its
/// `snapshot`, as `eon edit` builds it (EON-C10). Any other command is
/// itself.
fn snapshot_command<'a>(
    command: &'a PopupCommand,
    snapshot: Option<&scrollback::Snapshot>,
) -> Cow<'a, PopupCommand> {
    match (command, snapshot) {
        (PopupCommand::Scrollback, Some(snapshot)) => {
            Cow::Owned(PopupCommand::Edit(snapshot.file.clone().into_os_string()))
        }
        _ => Cow::Borrowed(command),
    }
}

/// Records in Scrollback's `snapshot` the terminal its editor starts as
/// before `start` runs that Start, so a recovery that adopts the editor
/// adopts its snapshot too; a failed record starts nothing (EON-C10).
fn mark_before_start(
    snapshot: Option<&scrollback::Snapshot>,
    marked: &mut Option<workspace::Session>,
    operation: SessionOperation,
    start: impl FnOnce(SessionOperation) -> Result<(), String>,
) -> Result<(), String> {
    if let (
        Some(snapshot),
        SessionOperation::Start {
            session,
            command: LaunchCommand::Tool(argv),
            ..
        },
    ) = (snapshot, &operation)
        && argv
            .last()
            .is_some_and(|last| last.as_os_str() == snapshot.file.as_os_str())
    {
        snapshot.mark(&session.id)?;
        *marked = Some(session.clone());
    }
    start(operation)
}

/// Gives a press's snapshot to the terminal its record names, or removes it
/// when no terminal can be using it. A failed start whose rollback could not
/// confirm cleanup keeps its launch record and may leave the editor running,
/// so its snapshot stays until that record goes, as a stop that ends the
/// terminal removes it, or for the recovery that adopts it (EON-C10).
fn settle_snapshot(
    store: &mut Snapshots,
    snapshot: scrollback::Snapshot,
    marked: Option<workspace::Session>,
    started: bool,
    running: &[RunningSession],
    log: &DiagnosticLog,
) {
    match marked {
        Some(session) if started || running.iter().any(|running| running.id == session.id) => {
            store.own(snapshot, session.id, None);
        }
        Some(session) if sessions::launch_record_remains(&session.endpoint) => {
            log.record(&format!(
                "keeping scrollback snapshot {} of terminal {}, which may still run",
                snapshot.file.display(),
                session.id
            ));
            store.own(snapshot, session.id, Some(session.endpoint));
        }
        _ => {
            if let Err(error) = store.discard(snapshot) {
                log.record(&error);
            }
        }
    }
}

/// Reads `terminal`'s history for Scrollback and writes it to a new
/// snapshot of the pane or popup `target` (EON-C10).
fn scrollback_snapshot(
    running: &mut [RunningSession],
    store: &mut Snapshots,
    target: &str,
    terminal: &str,
    log: &DiagnosticLog,
) -> Result<scrollback::Snapshot, String> {
    let session = running
        .iter_mut()
        .find(|session| session.id == terminal)
        .ok_or_else(|| format!("terminal {terminal} has ended"))?;
    let history = sessions::read_history(session, log)
        .map_err(|error| format!("cannot read the terminal's history: {}", error.detail))?;
    store.write(target, &history)
}

/// What a terminal request does to its target.
enum Operation {
    Read,
    History,
    Send(TerminalInput, bool),
}

/// Reads the screen or history of, or sends to, a pane or popup terminal in
/// any workspace of the window, shown or hidden, without changing any
/// workspace, selection or focus (EON-C35, EON-C36). Blocks the supervisor
/// until Orbit answers or the lease's deadline passes.
fn terminal_access(request: Request, state: &mut SupervisorState) -> Result<Response, Failure> {
    if state.workspaces.is_none() {
        return Err(failure("session-unavailable", "eonbase has no Eon session"));
    }
    let caller = caller_session(state, &request)?;
    if matches!(
        &request.action,
        Action::SendTerminal {
            target: SendTarget::Focused { .. },
            ..
        }
    ) && let Some(venus) = &mut state.venus
    {
        venus.read_native_focus();
    }
    let focus = state.keyboard_focus();
    let Some(workspaces) = &mut state.workspaces else {
        unreachable!("reconciliation keeps the workspace owner");
    };
    let caller = caller.and_then(|caller| workspaces.session_target(&caller));
    let (id, operation) = match request.action {
        Action::ReadTerminal { target } => (target, Operation::Read),
        Action::ReadTerminalHistory { target } => (target, Operation::History),
        Action::SendTerminal {
            target,
            input,
            force,
        } => {
            let id = match target {
                SendTarget::Id(id) => id,
                SendTarget::Focused { expected_terminal } => {
                    if focus.window_focused != Some(true) {
                        return Err(failure(
                            "window-unfocused",
                            "focused targets the person's terminal, but the Eon window is unfocused or its focus is unknown",
                        ));
                    }
                    let target = focus.target.ok_or_else(|| {
                        failure(
                            "terminal-unfocused",
                            "the Eon window has no verified keyboard-focused terminal",
                        )
                    })?;
                    if expected_terminal
                        .as_ref()
                        .is_some_and(|expected| expected != &target.terminal)
                    {
                        return Err(failure(
                            "focus-changed",
                            if matches!(input, TerminalInput::Key(_)) {
                                "keyboard focus moved to another terminal after the earlier \
                                 keys; this key was not sent"
                            } else {
                                "keyboard focus changed after the paste; Enter was not sent"
                            },
                        ));
                    }
                    match target.id {
                        TargetId::Pane(id) | TargetId::Popup(id) => id,
                    }
                }
            };
            (id, Operation::Send(input, force))
        }
        _ => unreachable!("dispatch routes only terminal reads and sends here"),
    };
    let target =
        workspaces.terminal_target(&request.id, matches!(operation, Operation::Send(..)), &id)?;
    let Some(session) = state
        .sessions
        .iter_mut()
        .find(|session| session.id == target.terminal)
    else {
        let unsent = matches!(operation, Operation::Send(..));
        return Err(sessions::ended(&target.terminal, unsent));
    };
    let screen = |screen| match screen {
        OrbitScreen::Primary => Screen::Primary,
        OrbitScreen::Alternate => Screen::Alternate,
    };
    Ok(match operation {
        Operation::Read => {
            let visible = sessions::read_visible(session, &state.log)?;
            Response::Text(TerminalText {
                target,
                caller,
                revision: visible.revision,
                screen: screen(visible.screen),
                rows: visible.rows,
                columns: visible.columns,
                title: visible.title,
                directory: visible.directory,
                omitted_rows: visible.omitted_rows,
                text: visible.text,
            })
        }
        Operation::History => {
            let history = sessions::read_history(session, &state.log)?;
            Response::History(TerminalHistory {
                target,
                caller,
                revision: history.revision,
                screen: screen(history.screen),
                rows: history.rows,
                columns: history.columns,
                title: history.title,
                directory: history.directory,
                omitted_lines: history.omitted_lines,
                cut_bytes: history.cut_bytes,
                text: history.text,
            })
        }
        Operation::Send(input, force) => {
            let input = match input {
                TerminalInput::Paste(text) => LeaseInput::Paste(text),
                TerminalInput::Enter => LeaseInput::Enter,
                TerminalInput::Key(key) => lease_key(&key),
            };
            Response::Sent(Sent {
                target,
                caller,
                bracketed: sessions::send_input(
                    session,
                    input,
                    if force {
                        0
                    } else {
                        state.agents.send_typing_quiet_ms
                    },
                    &state.log,
                )?,
                enter_delay_ms: state.agents.send_enter_delay_ms,
            })
        }
    })
}

/// The Orbit lease key that a validated EONW terminal key names; EONW and
/// Orbit share the modifier bits (EON-C36, ORB-C5).
fn lease_key(key: &TerminalKey) -> LeaseInput {
    use orbit_protocol::session::PhysicalKey as K;
    let nth = |first: K, index: u8| K::from_raw(first.raw() + u16::from(index));
    let physical = match key.key.as_bytes() {
        [b'K', b'e', b'y', letter @ b'A'..=b'Z'] => nth(K::A, letter - b'A'),
        [b'D', b'i', b'g', b'i', b't', digit @ b'0'..=b'9'] => nth(K::DIGIT_0, digit - b'0'),
        [b'F', number @ ..] => (1..=12u8)
            .find(|n| number == n.to_string().as_bytes())
            .and_then(|n| nth(K::F1, n - 1)),
        _ => [
            ("Escape", K::ESCAPE),
            ("Tab", K::TAB),
            ("Enter", K::ENTER),
            ("Backspace", K::BACKSPACE),
            ("Space", K::SPACE),
            ("Insert", K::INSERT),
            ("Delete", K::DELETE),
            ("Home", K::HOME),
            ("End", K::END),
            ("PageUp", K::PAGE_UP),
            ("PageDown", K::PAGE_DOWN),
            ("ArrowLeft", K::ARROW_LEFT),
            ("ArrowRight", K::ARROW_RIGHT),
            ("ArrowUp", K::ARROW_UP),
            ("ArrowDown", K::ARROW_DOWN),
            ("Backquote", K::BACKQUOTE),
            ("Backslash", K::BACKSLASH),
            ("BracketLeft", K::BRACKET_LEFT),
            ("BracketRight", K::BRACKET_RIGHT),
            ("Comma", K::COMMA),
            ("Equal", K::EQUAL),
            ("Minus", K::MINUS),
            ("Period", K::PERIOD),
            ("Quote", K::QUOTE),
            ("Semicolon", K::SEMICOLON),
            ("Slash", K::SLASH),
        ]
        .into_iter()
        .find_map(|(name, physical)| (name == key.key).then_some(physical)),
    };
    // A key that names nothing reaches Orbit as one it refuses.
    LeaseInput::Key {
        key: physical.unwrap_or(K::UNIDENTIFIED).raw(),
        modifiers: key.modifiers.into(),
    }
}

/// A close reply; one that ended the generation shuts the supervisor down.
fn closed(result: Result<Response, Failure>) -> (ControlResponse, bool) {
    let response = result.unwrap_or_else(Response::Failure);
    let ended = matches!(response, Response::Ended(_));
    (ControlResponse::Workspace(response), ended)
}

/// The live terminals lifecycle inspection counts: all but pending tabs'
/// pairs, which are popups and not durable terminals (EON-C18).
fn live_sessions<'a>(
    sessions: &'a [RunningSession],
    workspaces: Option<&WorkspaceSet>,
) -> impl Iterator<Item = &'a RunningSession> + 'a {
    let pending = workspaces.map_or_else(Vec::new, WorkspaceSet::pending_pair_sessions);
    sessions
        .iter()
        .filter(move |session| !session.is_finished() && !pending.contains(&session.id))
}

/// The reply to a runtime or presentation inspection.
fn runtime_reply(
    inputs: &Inputs,
    generation: &str,
    state: &SupervisorState,
    mode: LaunchMode,
    exclude: Option<&str>,
) -> LifecycleResponse {
    match runtime_status(inputs, generation, state, mode, exclude) {
        Ok(mut runtime) => {
            if state.stopping.is_some() {
                runtime.attach = Availability {
                    available: false,
                    reason: stop_incomplete(mode, state.window.as_deref(), generation),
                };
            }
            LifecycleResponse::Runtime(runtime)
        }
        Err(detail) => LifecycleResponse::Failure(failure("unrepresentable-state", detail)),
    }
}

/// What a start pump answers while `state`'s next operation starts a
/// terminal (eon-pimct): the replies normal dispatch gives now to a callerless
/// or live-caller `Inspect` and, given the supervisor's `generation`, to a
/// callerless runtime inspection. `None` holds every read.
fn capture_reads(
    state: &mut SupervisorState,
    inputs: &Inputs,
    generation: Option<&str>,
) -> Option<Capture> {
    if state.stopping.is_some() {
        return None;
    }
    // Sampled before any reply below computes its busy terminals, so every
    // terminal those replies count idle is still idle at `now`, and
    // `fresh_until` bounds it: an answer can only fail closed (EON-C11).
    let now = Instant::now();
    let ids = state
        .workspaces
        .as_ref()?
        .snapshots()
        .into_iter()
        .map(|snapshot| snapshot.workspace)
        .collect::<Vec<_>>();
    let reply = |snapshot: Result<Snapshot, Failure>| {
        snapshot.map_or_else(Response::Failure, Response::Snapshot)
    };
    let shown = reply(state.workspace_snapshot_in(None));
    let workspaces = ids
        .into_iter()
        .map(|id| {
            let snapshot = reply(state.workspace_snapshot_in(Some(&id)));
            (id, snapshot)
        })
        .collect();
    let callers = match &state.workspaces {
        Some(set) => state
            .sessions
            .iter()
            .filter_map(|session| {
                let identity = sessions::terminal_identity(&session.id, session.run_id());
                let id = live_caller(state, &identity)?;
                Some((identity, set.caller_workspace_id(Some(&id)).ok()??))
            })
            .collect(),
        None => Vec::new(),
    };
    let runtime = generation
        .map(|generation| runtime_reply(inputs, generation, state, launch_mode(state), None));
    let (stale_busy, fresh_until) = match &state.attention {
        Some(attention) => (
            state.busy_at(None, now + attention::STALE_AFTER),
            attention.fresh_until(now),
        ),
        None => (None, None),
    };
    Some(Capture {
        shown,
        workspaces,
        callers,
        runtime,
        stale_busy,
        fresh_until,
    })
}

fn runtime_status(
    inputs: &Inputs,
    generation: &str,
    state: &SupervisorState,
    mode: LaunchMode,
    exclude: Option<&str>,
) -> Result<Runtime, String> {
    if mode == LaunchMode::Terminal && state.sessions.is_empty() && state.stopping.is_none() {
        return Err("supervisor has no live terminals".into());
    }
    Ok(Runtime {
        venus: state
            .venus
            .as_ref()
            .map(|venus| venus.executable.to_string_lossy().into_owned()),
        generation: generation.into(),
        created_build: state.created_build.clone(),
        active_build: state.active_build.clone(),
        terminal_inventory: live_sessions(&state.sessions, state.workspaces.as_ref())
            .map(RunningSession::inventory)
            .collect(),
        name: state.workspaces.as_ref().map(WorkspaceSet::window_name),
        started_at: state.started_at,
        eon_version: inputs.version.into(),
        workspace_protocol: VERSION,
        component_report: inputs.component_report()?.to_owned(),
        sessions: live_sessions(&state.sessions, state.workspaces.as_ref())
            .map(|session| session.id.clone())
            .collect(),
        attach: Availability {
            available: true,
            reason: match mode {
                LaunchMode::Workspace => {
                    format!("supervisor accepts EONW v{VERSION} presentation requests")
                }
                LaunchMode::Terminal => "supervisor owns one eonbase terminal".into(),
            },
        },
        stop: Availability {
            available: true,
            reason: "generation-aware supervisor owns these terminals".into(),
        },
        busy: state.busy(exclude),
    })
}

pub(super) fn stop(child: &mut Child) {
    if child.try_wait().ok().flatten().is_none() {
        let _ = child.kill();
        let _ = child.wait();
    }
}

pub(super) fn status_code(status: ExitStatus) -> i32 {
    status.code().unwrap_or(1)
}

#[cfg(test)]
mod tests {
    mod update_endpoint;

    thread_local! {
        pub(super) static ENDING_OWNER: std::cell::Cell<Option<EndingOwner>> = const { std::cell::Cell::new(None) };
        pub(super) static CHECK_REPLACEMENT: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
        /// Pending pairs this thread settled through `MarkPair { pending: false }`.
        pub(super) static SETTLED_PAIRS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
        /// The idle cap of this thread's control loop, instead of `IDLE`.
        pub(super) static IDLE_CAP: std::cell::Cell<Option<Duration>> = const { std::cell::Cell::new(None) };
        /// Holds this thread's control loop once, at its first idle entry, when its
        /// listener is bound and the loop owns `accept`: it signals, then waits for
        /// the release.
        static IDLE_ENTRY: std::cell::RefCell<Option<IdleEntry>> = const { std::cell::RefCell::new(None) };
        static EXHAUSTED_TURN: std::cell::RefCell<Option<mpsc::Sender<Instant>>> = const { std::cell::RefCell::new(None) };
        static CLOSE_BEFORE_PRESENT: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
        static PRESENT_EXIT_WAIT: std::cell::Cell<Option<ExitWait>> = const { std::cell::Cell::new(None) };
    }

    type EndingOwner = (PathBuf, PathBuf, super::LifecycleLock);
    type IdleEntry = (mpsc::Sender<()>, mpsc::Receiver<()>);

    pub(super) fn idle_entered() {
        if let Some((entered, release)) = IDLE_ENTRY.with(|entry| entry.borrow_mut().take()) {
            entered.send(()).unwrap();
            release.recv().unwrap();
        }
    }

    pub(super) fn exhausted_turned() {
        EXHAUSTED_TURN.with(|t| _ = t.borrow().as_ref().map(|tx| tx.send(Instant::now())));
    }

    #[cfg(target_os = "macos")]
    use crate::platform::{test_children as children, test_program as program};
    use rustix::process::{Pid, Resource, Signal, getrlimit, kill_process, setrlimit};
    fn focus_frame(window_focused: bool) -> Vec<u8> {
        eon_workspace_protocol::current::encode_focus_report(
            &eon_workspace_protocol::current::FocusReport {
                window_focused,
                terminal: None,
            },
        )
        .unwrap()
    }

    pub(super) const ADMITTED_VENUS: &str = "#!/bin/sh\nprintf ready-v1\nexec cat >/dev/null\n";

    #[cfg(target_os = "linux")]
    fn ready_focus() -> String {
        use std::fmt::Write;

        let mut command = String::from("printf 'ready-v1");
        for byte in focus_frame(true) {
            write!(command, "\\{byte:03o}").unwrap();
        }
        command.push('\'');
        command
    }

    use super::WorkspaceAction;
    #[cfg(target_os = "linux")]
    use super::answer_detach_notice as notice_answer;
    use super::apply_session_operation;
    use super::{
        Action, DiagnosticLog, Dispatched, LaunchMode, PairStart, SESSION_CLEANUP_TIMEOUT,
        StopReason, SupervisorState, WorkspaceSet, current_generation, effective_uid,
        mark_before_start, pair_command, prepare_configuration, prepare_runtime,
        reap_finished_sessions, reap_finished_sessions_at, settle_snapshot,
        stop_generation_sessions, stop_owned_session, stop_owned_sessions, temporary_directory,
        venus_command, window_bar, xdg_path,
    };
    use crate::admission::Principal;
    use crate::editor::Sockets;
    #[cfg(target_os = "linux")]
    use crate::notification::{Command as NoticeCommand, Event as NoticeEvent, Notices};
    use crate::scrollback::{Snapshots, tests::history};
    use crate::sessions::{
        self,
        tests::{leased_orbit, orbit_pid, script},
    };
    use crate::start_pump::tests::{pump, reply, silent};
    use crate::test_support::{ChildGuard, TempDir, wait_until};
    use crate::workspace::{LaunchCommand, Session, SessionOperation};
    use orbit_protocol::management::Screen;
    #[cfg(target_os = "linux")]
    use orbit_protocol::management::{
        ClientMessage, FailureCode, ServerMessage, TerminationReason,
    };
    use std::{
        ffi::OsString,
        fs,
        io::Read,
        os::unix::{
            fs::{MetadataExt, PermissionsExt},
            net::UnixStream,
        },
        path::{Path, PathBuf},
        process::Command,
        sync::mpsc::{self, RecvTimeoutError},
        time::{Duration, Instant},
    };

    #[test]
    fn lifecycle_lock_creation_claims_short_ids_only_once() {
        let root = TempDir::new();
        let path = root.join("lifecycle.lock");
        let first = super::try_lock_supervisor_lifecycle(&path)
            .unwrap()
            .unwrap();
        assert!(first.created);
        assert!(
            super::try_lock_supervisor_lifecycle(&path)
                .unwrap()
                .is_none()
        );
        // The first attempt publishes nothing; its claim still cannot be reused.
        drop(first);
        let replacement = super::lock_supervisor_lifecycle(&path).unwrap();
        assert!(!replacement.created);
        let range = super::replacement_id_range(crate::platform::boot_time).unwrap();
        assert!(range > 0);
        drop(replacement);
        let next = super::lock_supervisor_lifecycle(&path).unwrap();
        assert!(!next.created);
        assert!(super::replacement_id_range(crate::platform::boot_time).unwrap() > range);
        drop(next);
    }

    #[test]
    fn replacement_range_waits_for_the_clock_before_publication() {
        let mut samples = [1000, 1000, 1001].into_iter();
        assert_eq!(
            super::replacement_id_range(|| Ok(Duration::from_millis(samples.next().unwrap())))
                .unwrap(),
            1000
        );
        assert!(samples.next().is_none());
        assert!(
            super::replacement_id_range(|| Ok(Duration::ZERO))
                .unwrap_err()
                .starts_with("capacity:")
        );
        assert!(
            super::replacement_id_range(|| Err(std::io::Error::other("clock unavailable")))
                .unwrap_err()
                .contains("clock unavailable")
        );
    }

    pub(super) fn owner_request(id: String, action: Action) -> super::Request {
        super::Request {
            id,
            action,
            caller: None,
            consent: None,
        }
    }

    fn consent_of(scope: &super::CloseScope) -> super::CloseConsent {
        scope.consent().unwrap()
    }

    fn grant(generation: &str, tab: Option<String>, end: super::CloseEnd) -> super::CloseConsent {
        super::CloseConsent {
            stopped: vec![],
            workspace: "s1".into(),
            tab,
            check_busy: false,
            override_ids: vec![],
            generation: generation.into(),
            runs: vec![],
            end,
        }
    }

    /// Scrollback's record names its editor's terminal before that Start
    /// runs, and the started popup owns the snapshot. A record that cannot be
    /// written starts nothing and leaves no snapshot. A failed start keeps
    /// its snapshot only while its launch record says the editor may still
    /// run (EON-C10).
    #[test]
    fn stop_reaches_live_terminals_before_refusing_a_locked_start() {
        use orbit_protocol::management::{ClientMessage, ServerMessage, TerminationReason};
        let root = TempDir::private();
        let (mut state, peer, _, end) = leased_window_at(&root, 1, TerminationReason::ExplicitStop);
        let path = root.join("terminal-2.sock.record");
        let claim = crate::private_file::create(&path).unwrap();
        claim.try_lock().unwrap();
        let orbit = sessions::tests::answer(&peer, vec![ServerMessage::Stopped(end)]);
        let mut stop = || stop_generation_sessions(&mut state, &root, LaunchMode::Workspace);
        let error = stop().unwrap_err();
        assert!(error.contains("unconfirmed"), "{error}");
        assert!(
            error.contains("stopped [terminal-1]") && !error.contains("terminal-2]"),
            "{error}"
        );
        assert_eq!(orbit.join().unwrap(), [ClientMessage::Stop]);
        drop(claim);
        assert!(stop().unwrap_err().contains("invalid terminal record"));
        fs::remove_file(path).unwrap();
        assert!(stop().unwrap().is_empty());
    }

    #[test]
    fn retained_starts_keep_an_empty_owner_alive_and_make_stop_retryable() {
        let root = TempDir::new();
        let (failed_starts, input, pid, _) = sessions::tests::retained_start(&root, false);
        let mut state = admission_state(&root, None, Vec::new());
        state.failed_starts = failed_starts;
        assert!(!state.terminals_finished());
        let short = Instant::now() + Duration::from_millis(20);
        let stopped =
            super::stop_generation_sessions_until(&mut state, &root, LaunchMode::Terminal, short);
        assert!(
            stopped
                .unwrap_err()
                .contains("retained children are still running")
        );
        assert!(state.stopping.is_some() && !state.terminals_finished());
        assert!(crate::platform::process(pid).unwrap().is_some());
        drop(input);
        wait_until("child exited", SESSION_CLEANUP_TIMEOUT, || {
            state.terminals_finished()
        });
        assert!(!state.may_exit());
        let long = Instant::now() + SESSION_CLEANUP_TIMEOUT;
        let ok =
            super::stop_generation_sessions_until(&mut state, &root, LaunchMode::Terminal, long);
        assert!(ok.unwrap().is_empty() && state.terminals_finished());
        assert!(crate::platform::process(pid).unwrap().is_none());

        // EON-C15: a reaped start whose marked claim stays locked still fails
        // Reserved Stop's discovery until the claim is unlocked.
        let (locked_starts, input, _, claim_lock) = sessions::tests::retained_start(&root, true);
        let record = root.join("orbit.sock.record");
        (state.failed_starts, state.stopping) = (locked_starts, None);
        drop(input);
        wait_until("child exited", SESSION_CLEANUP_TIMEOUT, || {
            state.terminals_finished()
        });
        assert!(!state.failed_starts.is_empty() && record.exists());
        let stop = |s: &mut SupervisorState| {
            super::stop_window(ADMISSION_GENERATION, s, &root, ADMISSION_GENERATION)
        };
        assert!(matches!(
            stop(&mut state),
            Dispatched::Stop(eon_workspace_protocol::stop::Reply::Failure { code, detail }, false)
                if code == "stop-failed" && detail.contains("invalid terminal record")
        ));
        drop(claim_lock);
        assert!(matches!(
            stop(&mut state),
            Dispatched::Stop(eon_workspace_protocol::stop::Reply::Stopped { terminals, .. }, true)
                if terminals.is_empty()
        ));
        assert!(state.failed_starts.is_empty() && !record.exists());
    }

    #[test]
    fn an_unconfirmed_initial_start_exits_when_its_child_is_reaped() {
        const GENERATION: &str = "g1-00000000000000000000000000000001";
        let root = TempDir::new();
        let runtime = root.join("generations").join(GENERATION);
        prepare_runtime(&runtime).unwrap();
        let gate = root.join("child-exit");
        let (supervisor, release) = spawn_terminal_supervisor(&root, GENERATION, None);
        release.send(()).unwrap();
        let pid = fs::read_to_string(root.join("child.pid"))
            .unwrap()
            .parse::<u32>()
            .unwrap();
        let socket = runtime.join("eon.sock");
        let inspected = crate::control::send_action_from_until(
            &socket,
            None,
            Action::Workspace(eon_workspace_protocol::current::WorkspaceAction::InspectRuntime),
            Instant::now() + SESSION_CLEANUP_TIMEOUT,
        )
        .unwrap();
        assert!(
            matches!(inspected, crate::control::ControlResponse::Lifecycle(
            eon_workspace_protocol::current::LifecycleResponse::Runtime(runtime)
        ) if !runtime.attach.available && runtime.attach.reason.contains("cleanup is incomplete"))
        );
        assert!(
            !supervisor.is_finished(),
            "startup failure discarded its owner"
        );
        assert!(crate::platform::process(pid).unwrap().is_some());
        fs::remove_file(runtime.join("orbit.sock.record")).unwrap();
        fs::write(gate, "exit").unwrap();
        wait_until(
            "bootstrap owner did not exit after reaping its child",
            SESSION_CLEANUP_TIMEOUT,
            || supervisor.is_finished(),
        );
        assert_eq!(supervisor.join().unwrap().unwrap(), 1);
        assert!(crate::platform::process(pid).unwrap().is_none());
        assert!(!socket.exists());
    }

    /// Holds a Terminal supervisor at its first idle turn after a malformed
    /// Orbit record leaves it responsible for the still-running child.
    fn spawn_terminal_supervisor(
        root: &Path,
        generation: &'static str,
        idle_cap: Option<Duration>,
    ) -> (
        std::thread::JoinHandle<Result<i32, String>>,
        mpsc::Sender<()>,
    ) {
        let launcher = root.join("marked-orbit");
        script(
            &launcher,
            &format!(
                "#!/bin/sh\nset -e\numask 077\nprintf '%s' \"$$\" > '{}'\nprintf 1 > \"$2.record.tmp\"\nmv -f \"$2.record.tmp\" \"$2.record\"\ncount=0\nwhile [ ! -e '{}' ] && [ \"$count\" -lt 3000 ]; do count=$((count+1)); sleep 0.01; done\n",
                root.join("child.pid").display(),
                root.join("child-exit").display(),
            ),
        );
        let (entered, idle_entry) = mpsc::channel();
        let (release, released) = mpsc::channel();
        let root = root.to_path_buf();
        let supervisor = std::thread::spawn(move || {
            IDLE_CAP.with(|idle| idle.set(idle_cap));
            IDLE_ENTRY.with(|entry| *entry.borrow_mut() = Some((entered, released)));
            let runtime = root.join("generations").join(generation);
            let mut inputs = crate::fixtures::inputs();
            let venus = root.join("venus");
            script(&venus, "#!/bin/sh\nprintf ready-v1\nexec cat >/dev/null\n");
            inputs.orbit = launcher;
            inputs.venus = venus;
            let log = DiagnosticLog::open_in(Ok(root.join("logs")), generation, "eonbase");
            let lock = super::lock_supervisor_lifecycle(&root.join("lifecycle.lock"))?;
            let settings = super::WindowSettings::read(
                root.clone(),
                LaunchMode::Terminal,
                &inputs,
                &super::LaunchOptions::default(),
                Some(&log),
            )?;
            super::supervise(
                &inputs,
                settings,
                lock,
                None,
                &root,
                &runtime,
                &mut None,
                &[],
                Some(root.clone()),
                generation,
                LaunchMode::Terminal,
                "",
                false,
                &log,
                super::TERMINAL_START_TIMEOUT,
            )
            .map(|status| status.expect("terminal supervisor cannot retire a workspace"))
        });
        let idle_budget =
            super::TERMINAL_START_TIMEOUT + 2 * SESSION_CLEANUP_TIMEOUT + Duration::from_secs(5);
        match idle_entry.recv_timeout(idle_budget) {
            Ok(()) => (supervisor, release),
            Err(RecvTimeoutError::Timeout) => panic!("supervisor stalled before first idle wait"),
            Err(RecvTimeoutError::Disconnected) => match supervisor.join() {
                Ok(Err(error)) => panic!("supervisor failed before first idle wait: {error}"),
                Ok(Ok(status)) => panic!("supervisor exited before first idle wait: {status}"),
                Err(payload) => std::panic::resume_unwind(payload),
            },
        }
    }

    #[test]
    fn a_request_written_during_the_idle_wait_is_served_without_waiting_it_out() {
        use eon_workspace_protocol::current::{
            LifecycleResponse, Request, decode_lifecycle_response, encode_request,
        };
        use std::io::Write;
        const GENERATION: &str = "g1-00000000000000000000000000000001";
        let root = TempDir::new();
        let runtime = root.join("generations").join(GENERATION);
        prepare_runtime(&runtime).unwrap();
        let gate = root.join("child-exit");
        let (supervisor, release) =
            spawn_terminal_supervisor(&root, GENERATION, Some(Duration::from_secs(5)));
        let socket = runtime.join("eon.sock");
        let inspect = || Action::Workspace(WorkspaceAction::InspectRuntime);

        // Queue the whole request before releasing the idle hook. A wait that
        // ignores the client would delay the reply by the full 5 s cap.
        let mut client = UnixStream::connect(&socket).unwrap();
        client
            .set_read_timeout(Some(Duration::from_secs(10)))
            .unwrap();
        let request = encode_request(&Request {
            consent: None,
            id: super::request_id(),
            caller: None,
            action: inspect(),
        })
        .unwrap();
        client.write_all(&request).unwrap();
        let started = Instant::now();
        release.send(()).unwrap();
        let mut reply = Vec::new();
        client.read_to_end(&mut reply).unwrap();
        let elapsed = started.elapsed();
        assert!(matches!(
            decode_lifecycle_response(&reply),
            Ok(LifecycleResponse::Runtime(_))
        ));
        assert!(
            elapsed < Duration::from_secs(2),
            "answered after {elapsed:?}"
        );

        fs::remove_file(runtime.join("orbit.sock.record")).unwrap();
        fs::write(gate, "exit").unwrap();
        let deadline = Instant::now() + Duration::from_secs(30);
        // Each request wakes the loop to notice the reaped Orbit.
        while !supervisor.is_finished() {
            assert!(Instant::now() < deadline, "the supervisor did not exit");
            let _ = crate::control::send_action_from_until(
                &socket,
                None,
                inspect(),
                Instant::now() + Duration::from_secs(1),
            );
            std::thread::sleep(Duration::from_millis(10));
        }
        assert_eq!(supervisor.join().unwrap().unwrap(), 1);
    }

    #[test]
    fn soak_a_supervisor_out_of_descriptors_retries_its_accept() {
        use super::{ControlResponse::Lifecycle, LifecycleResponse::Runtime};
        use eon_workspace_protocol::current::{decode_lifecycle_response as dec, encode_request};
        use libc::{ECONNRESET, EMFILE, ENFILE, EPIPE, EPROTOTYPE};
        use rustix::net::{AddressFamily as Af, SocketAddrUnix, SocketType as St, connect, socket};
        use std::io::Write;
        if std::env::var_os("EON_TEST_DESCRIPTORS").is_none() {
            let name = "supervisor::tests::soak_a_supervisor_out_of_descriptors_retries_its_accept";
            let out = Command::new(std::env::current_exe().unwrap())
                .args(["--exact", name, "--nocapture"])
                .env("EON_TEST_DESCRIPTORS", "1")
                .output()
                .unwrap();
            let s = String::from_utf8_lossy(&out.stdout);
            assert!(out.status.success() && s.contains("1 passed"), "{out:?}");
            return;
        }
        let (root, t) = (TempDir::new(), Duration::from_secs(10));
        let (d, g) = (Duration::from_millis(20), ADMISSION_GENERATION);
        let (rt, cfg) = (root.join("generations").join(g), root.to_path_buf());
        prepare_runtime(&rt).unwrap();
        let (m, sock) = (LaunchMode::Workspace, rt.join("eon.sock"));
        let ((e, ie), (r, rl)) = (mpsc::channel(), mpsc::channel());
        let ((tx, rx), (ptx, prx)) = (mpsc::channel(), mpsc::channel());
        let sup = std::thread::spawn(move || {
            let (st, peer, _) = leased_window(&cfg);
            let lis = super::ControlListener::bind(&rt.join("eon.sock")).unwrap();
            let lock = super::lock_supervisor_lifecycle(&cfg.join("lifecycle.lock")).unwrap();
            ptx.send(peer).unwrap();
            IDLE_CAP.with(|c| c.set(Some(d)));
            IDLE_ENTRY.with(|x| *x.borrow_mut() = Some((e, rl)));
            EXHAUSTED_TURN.with(|x| *x.borrow_mut() = Some(tx));
            let (i, log) = (crate::fixtures::inputs(), st.log.clone());
            let cleanup = super::GenerationCleanup::new(&rt, &log, None);
            super::service(
                &i, &cfg, &lock, &cfg, &cleanup, &rt, g, m, &log, st, lis, None, None, None,
            )
        });
        let inspect = || Action::Workspace(WorkspaceAction::InspectRuntime);
        let is_rt = |r: &Result<super::ControlResponse, _>| matches!(r, Ok(Lifecycle(Runtime(_))));
        ie.recv_timeout(t).unwrap();
        drop(UnixStream::connect(&sock).unwrap());
        r.send(()).unwrap();
        assert!(is_rt(&crate::control::send_action(&sock, inspect())));
        let (id, caller, action) = (super::request_id(), None, inspect());
        let req = encode_request(&super::Request {
            consent: None,
            id,
            caller,
            action,
        })
        .unwrap();
        let raw = [0; 3].map(|_| UnixStream::from(socket(Af::UNIX, St::STREAM, None).unwrap()));
        let addr = SocketAddrUnix::new(&sock).unwrap();
        let (mut l, c) = (getrlimit(Resource::Nofile), 256);
        l.current = Some(u64::min(l.current.unwrap_or(c), l.maximum.unwrap_or(c)).min(c));
        setrlimit(Resource::Nofile, l).unwrap();
        let fillers: Vec<_> = std::iter::from_fn(|| fs::File::open("/dev/null").ok()).collect();
        // A worker can close a socket after the fill. Only allow the child's three stdio
        // slots, which stay occupied, so accept still fails and poll can watch the listener.
        let mut exhausted = l;
        exhausted.current = Some(3);
        setrlimit(Resource::Nofile, exhausted).unwrap();
        let err = fs::File::open("/dev/null").unwrap_err().raw_os_error();
        assert!(!fillers.is_empty() && matches!(err, Some(EMFILE | ENFILE)));
        let mac = cfg!(target_os = "macos");
        let send = |mut s: &UnixStream| {
            let ok = |e: std::io::Error| {
                mac && matches!(e.raw_os_error(), Some(EPIPE | ECONNRESET | EPROTOTYPE))
            };
            s.set_read_timeout(Some(t)).unwrap();
            connect(s, &addr).is_ok() && s.write_all(&req).map_or_else(ok, |()| true)
        };
        let clients: Vec<_> = raw.into_iter().take_while(|s| send(s)).collect();
        let turns: Vec<_> = (0..3).map_while(|_| rx.recv_timeout(t).ok()).collect();
        drop(fillers);
        setrlimit(Resource::Nofile, l).unwrap();
        let ended = rx.try_recv() == Err(mpsc::TryRecvError::Disconnected) || sup.is_finished();
        if turns.len() < 3 || clients.len() < 3 || ended {
            panic!("turns={}, {:?}", turns.len(), ended.then(|| sup.join()));
        }
        assert!(turns.windows(2).all(|w| w[1] >= w[0] + d));
        // On macOS, XNU drops queued clients on EMFILE (rdar 8554930); check a fresh client too.
        for mut s in clients {
            let mut buf = Vec::new();
            let ok = s.read_to_end(&mut buf).is_ok() && matches!(dec(&buf), Ok(Runtime(_)));
            assert!(ok || (mac && buf.is_empty()));
        }
        assert!(is_rt(&crate::control::send_action(&sock, inspect())));
        drop(prx.recv_timeout(t).unwrap());
        assert_eq!(sup.join().unwrap().unwrap(), 0);
        let msg = "cannot accept Eon control client: ";
        assert_eq!(read_logs(&root.join("logs")).matches(msg).count(), 1);
    }

    fn column_request(
        state: &mut SupervisorState,
        root: &Path,
        pane: &str,
        consent: Option<&super::CloseConsent>,
    ) -> Result<super::Response, super::Failure> {
        let request = owner_request(
            super::request_id(),
            Action::CloseColumn {
                pane: pane.into(),
                consent: consent.cloned(),
            },
        );
        super::close_workspace_column(&request, consent, state, root, "g1-test")
    }

    fn column_scope(state: &mut SupervisorState, root: &Path, pane: &str) -> super::CloseScope {
        let super::Response::Confirm(scope) = column_request(state, root, pane, None).unwrap()
        else {
            panic!("every close asks")
        };
        scope
    }

    fn start_column_run(
        state: &SupervisorState,
        root: &Path,
        id: &str,
        endpoint: &Path,
    ) -> sessions::RunningSession {
        let mut inputs = crate::fixtures::inputs();
        inputs.orbit = std::env::var_os("ORBIT_BIN").unwrap().into();
        super::start_orbit(
            &super::new_run_id(),
            &inputs,
            root,
            endpoint,
            id,
            "g1-00000000000000000000000000000001",
            root,
            &["sh".into(), "-c".into(), "exec sleep 300".into()],
            true,
            None,
            &state.log,
            Instant::now() + SESSION_CLEANUP_TIMEOUT,
            &mut sessions::FailedStarts::default(),
            &mut sessions::sleep_until,
        )
        .unwrap()
    }

    fn column_mutate(state: &mut SupervisorState, root: &Path, action: Action) {
        let mut starts = Vec::new();
        state
            .workspaces
            .as_mut()
            .unwrap()
            .dispatch(
                &super::request_id(),
                None,
                action,
                |_, _| Ok(Default::default()),
                |operation| {
                    if let SessionOperation::Start { session, .. } = operation {
                        starts.push(session);
                    }
                    Ok(())
                },
            )
            .unwrap();
        for session in starts {
            let run = start_column_run(state, root, &session.id, &session.endpoint);
            state.sessions.push(run);
        }
    }

    #[test]
    fn a_column_consent_matches_generation_place_runs_and_end() {
        use eon_workspace_protocol::current::{
            CloseEnd, CloseScope, CloseTerminal, TargetId, TerminalTarget, UntrackedRun,
        };
        let mut scope = CloseScope {
            workspace: "s1".into(),
            tab: Some("t1".into()),
            stopped: vec![],
            conditional: false,
            required_ids: Vec::new(),
            generation: "g1".into(),
            pane: Some("p1".into()),
            end: CloseEnd::Window,
            session: "s1".into(),
            terminals: vec![CloseTerminal {
                target: TerminalTarget {
                    workspace: "s1".into(),
                    tab: "t1".into(),
                    id: TargetId::Pane("p1".into()),
                    terminal: "terminal-1".into(),
                },
                run: "run-a".into(),
                name: "shell".into(),
                busy: false,
            }],
            untracked: vec![UntrackedRun {
                terminal: "terminal-9".into(),
                run: "run-b".into(),
            }],
        };
        let consent = consent_of(&scope);
        assert!(super::consent_matches(&consent, &scope, "g1"));
        let mut reversed = consent.clone();
        reversed.runs.reverse();
        assert!(super::consent_matches(&reversed, &scope, "g1"));
        scope.terminals[0].name = "cargo".into();
        scope.terminals[0].busy = true;
        assert!(super::consent_matches(&consent, &scope, "g1"));
        for bad in [
            super::CloseConsent {
                workspace: "s2".into(),
                ..consent.clone()
            },
            super::CloseConsent {
                tab: Some("t2".into()),
                ..consent.clone()
            },
            super::CloseConsent {
                generation: "g1-00000000000000000000000000000002".into(),
                ..consent.clone()
            },
            super::CloseConsent {
                end: CloseEnd::Session,
                ..consent.clone()
            },
            super::CloseConsent {
                runs: vec!["run-a".into()],
                ..consent.clone()
            },
            super::CloseConsent {
                runs: vec!["run-a".into(), "run-b".into(), "run-c".into()],
                ..consent.clone()
            },
            super::CloseConsent {
                runs: vec!["run-a".into(), "run-b".into(), "run-a".into()],
                ..consent.clone()
            },
        ] {
            assert!(!super::consent_matches(&bad, &scope, "g1"));
        }
        assert!(!super::consent_matches(&consent, &scope, "g2"));
        scope.terminals[0].run = "replacement".into();
        assert!(!super::consent_matches(&consent, &scope, "g1"));
    }

    fn closing_window(root: &Path) -> FinishingWindow {
        let (mut state, _peer, _) = leased_window(root);
        fs::remove_file(sessions::tests::record(&state.sessions[0])).unwrap();
        state.sessions[0] = leased_orbit(root, "exec sleep 300");
        state.attention = Some(crate::attention::Attention::new(true));
        FinishingWindow {
            state,
            root: root.into(),
        }
    }

    #[test]
    fn a_final_column_close_refuses_a_pending_start_from_another_supervisor() {
        let root = temporary_directory();
        let mut state = closing_window(&root);
        let path = root.join("terminal-2.sock.record");
        let claim = crate::private_file::create(&path).unwrap();
        claim.try_lock().unwrap();
        let scope = column_scope(&mut state, &root, "p1");
        let error = column_request(&mut state, &root, "p1", Some(&consent_of(&scope))).unwrap_err();
        assert_eq!(error.code, "column-close-failed");
        assert!(
            error
                .detail
                .contains("terminal start cleanup is unconfirmed (pending: 1)"),
            "{error:?}"
        );
        assert_eq!(state.stopping, Some(StopReason::StopRequired));
        assert!(state.sessions.is_empty() && path.exists());
    }

    #[test]
    fn a_final_close_waits_for_its_own_start_before_discovery() {
        let root = TempDir::private();
        let (starts, input, _, claim_lock) = sessions::tests::retained_start(&root, true);
        let mut state = admission_state(&root, None, Vec::new());
        state.failed_starts = starts;
        sessions::tests::FINISH_GATE.set(Some(input));
        drop(claim_lock);
        assert!(root.join("orbit.sock.record").exists());
        let response = super::scoped_close_response(
            &mut state,
            &root,
            ADMISSION_GENERATION,
            "column-close-failed",
            None,
        )
        .unwrap();
        assert!(matches!(response, super::Response::Ended(_)));
        assert!(state.failed_starts.is_empty() && !root.join("orbit.sock.record").exists());
    }

    #[test]
    fn a_timed_out_start_still_names_its_late_run_for_stop() {
        let root = temporary_directory();
        let mut state = closing_window(&root);
        let request = owner_request(
            super::request_id(),
            Action::CloseColumn {
                pane: "p1".into(),
                consent: None,
            },
        );
        let code = "column-close-failed";
        let (scope, runs) =
            super::close_scope(&request, &mut state, &root, "g1-test", code).unwrap();
        assert!(runs.is_empty());
        super::stop_consented(&mut state, &scope, runs, code).unwrap();
        let late = start_column_run(&state, &root, "terminal-2", &root.join("terminal-2.sock"));
        state.failed_starts = sessions::tests::retain_published(late);
        let error =
            super::scoped_close_response(&mut state, &root, "g1-test", code, None).unwrap_err();
        let stopping = state.stopping;
        stop_generation_sessions(&mut state, &root, LaunchMode::Workspace).unwrap();
        assert_eq!(stopping, Some(StopReason::StopRequired));
        assert_eq!(error.code, code);
        let detail = error.detail;
        assert!(
            detail.contains("terminal start cleanup is unconfirmed"),
            "{detail}"
        );
        assert!(
            detail.contains("terminal-2 started while the close ran and was not stopped"),
            "{detail}"
        );
    }

    #[test]
    fn a_busy_tab_consent_covers_fewer_runs_but_never_an_addition() {
        let root = temporary_directory();
        let mut state = closing_window(&root);
        let add = |state: &mut SupervisorState| {
            column_mutate(
                state,
                &root,
                Action::CreatePane {
                    tab: None,
                    argv: vec![],
                    focus: false,
                },
            )
        };
        add(&mut state);
        for run in &mut state.sessions {
            run.default_shell = false;
        }
        let close = |state: &mut SupervisorState, consent: Option<super::CloseConsent>| {
            let mut request = owner_request(
                super::request_id(),
                Action::Workspace(WorkspaceAction::CloseTab { tab: "t1".into() }),
            );
            request.consent = consent.map(Box::new);
            super::close_target(&request, state, &root, "g1-test", "tab-close-failed").unwrap()
        };
        let super::Response::Confirm(scope) = close(&mut state, None) else {
            panic!()
        };
        assert_eq!(scope.terminals.iter().filter(|t| t.busy).count(), 2);
        let yes = crate::cli::close_answer(&scope, "tab t1", "rerun with --yes", false).unwrap();
        add(&mut state);
        let super::Response::Confirm(changed) = close(&mut state, Some(yes.clone())) else {
            panic!()
        };
        assert_eq!(state.sessions.len(), 3);
        assert_eq!(
            crate::cli::close_answer(&changed, "tab t1", "rerun with --yes", true)
                .unwrap_err()
                .code,
            "close-changed"
        );
        let gone = state
            .sessions
            .iter()
            .skip(1)
            .map(|s| s.id.clone())
            .collect();
        super::stop_closed_sessions(&mut state, gone, "tab-close-failed", &[], None).unwrap();
        assert!(matches!(
            close(&mut state, Some(yes)),
            super::Response::Ended(_)
        ));
        assert!(state.sessions.is_empty());
    }

    fn check_late_run(state: &mut SupervisorState, root: &Path, code: &str) {
        let mut late = start_column_run(state, root, "terminal-10", &root.join("terminal-10.sock"));
        state.window = Some("w-abcd1234".into());
        let lifetime = ADMISSION_GENERATION;
        let error = super::scoped_close_response(state, root, lifetime, code, None).unwrap_err();
        assert_eq!(error.code, code);
        assert!(
            error
                .detail
                .contains("terminal-10 started while the close ran and was not stopped")
        );
        let stop = format!("eon window stop w-abcd1234 --generation {lifetime}");
        assert!(error.detail.contains(&stop));
        assert!(state.stopping.is_some());
        assert!(sessions::session_finished(&mut late).unwrap().is_none());
        state.sessions.push(late);
        stop_generation_sessions(state, root, LaunchMode::Workspace).unwrap();
    }

    #[test]
    fn idle_pane_cleanup_leaves_a_new_run_for_stop() {
        let root = temporary_directory();
        let mut state = closing_window(&root);
        state.sessions[0].default_shell = true;
        wait_until(
            "no idle foreground observation",
            Duration::from_secs(10),
            || {
                state.tend(Instant::now(), None);
                !column_scope(&mut state, &root, "p1").terminals[0].busy
            },
        );
        let req = owner_request(super::request_id(), Action::ClosePane { pane: "p1".into() });
        let code = "pane-close-failed";
        let (scope, runs) = super::close_scope(&req, &mut state, &root, "g1-test", code).unwrap();
        assert!(!scope.terminals[0].busy);
        super::stop_consented(&mut state, &scope, runs, code).unwrap();
        check_late_run(&mut state, &root, code);
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn a_column_close_never_runs_without_a_consent_that_names_its_runs() {
        use eon_workspace_protocol::current::{CloseEnd, Side};
        let root = temporary_directory();
        let (mut state, _) = finishing_window(&root);
        // A one-pane final column always asks, even once the default shell is idle.
        state.sessions[0].default_shell = true;
        let deadline = Instant::now() + Duration::from_secs(10);
        let idle = loop {
            state.tend(Instant::now(), None);
            let scope = column_scope(&mut state, &root, "p1");
            if !scope.terminals[0].busy {
                break scope;
            }
            assert!(Instant::now() < deadline, "no idle foreground observation");
            std::thread::sleep(Duration::from_millis(20));
        };
        assert_eq!(idle.end, CloseEnd::Window);
        assert_eq!(state.sessions.len(), 1);
        // A changed busy mark alone does not change consent.
        state.sessions[0].default_shell = false;
        let busy = column_scope(&mut state, &root, "p1");
        assert!(busy.terminals[0].busy);
        assert!(super::consent_matches(&consent_of(&idle), &busy, "g1-test"));
        column_mutate(
            &mut state,
            &root,
            Action::CreatePane {
                tab: None,
                argv: Vec::new(),
                focus: true,
            },
        );
        let changed = column_request(&mut state, &root, "p1", Some(&consent_of(&idle))).unwrap();
        assert!(matches!(changed, super::Response::Confirm(_)));
        assert_eq!(state.sessions.len(), 2);
        let two = column_scope(&mut state, &root, "p1");
        column_mutate(&mut state, &root, Action::CreateColumn);
        let moved = column_request(&mut state, &root, "p1", Some(&consent_of(&two))).unwrap();
        assert!(
            matches!(moved, super::Response::Confirm(_)),
            "end changed to column"
        );
        column_mutate(
            &mut state,
            &root,
            Action::Workspace(WorkspaceAction::FocusId("p1".into())),
        );
        let before_move = column_scope(&mut state, &root, "p1");
        column_mutate(&mut state, &root, Action::MovePaneSideways(Side::Right));
        assert!(matches!(
            column_request(&mut state, &root, "p1", Some(&consent_of(&before_move))).unwrap(),
            super::Response::Confirm(_)
        ));
        // A listed pane exits: the old set is refused.
        let before_exit = column_scope(&mut state, &root, "p1");
        let exited = before_exit
            .terminals
            .iter()
            .find(|terminal| terminal.target.id != super::TargetId::Pane("p1".into()))
            .unwrap()
            .target
            .terminal
            .clone();
        stop_owned_session(&mut state.state.sessions, &exited, &state.state.log).unwrap();
        state
            .workspaces
            .as_mut()
            .unwrap()
            .session_ended(&exited, crate::workspace::SessionEnd::Closed, |_| Ok(()))
            .unwrap();
        assert!(matches!(
            column_request(&mut state, &root, "p1", Some(&consent_of(&before_exit))).unwrap(),
            super::Response::Confirm(_)
        ));
        // Match closes precisely this column and leaves the other live column alone.
        let scope = column_scope(&mut state, &root, "p1");
        let expected = state.sessions.len() - scope.terminals.len();
        assert!(matches!(
            column_request(&mut state, &root, "p1", Some(&consent_of(&scope))).unwrap(),
            super::Response::Snapshot(_)
        ));
        assert_eq!(state.sessions.len(), expected);
        // A final close that gains another session asks again.
        let anchor = state.workspaces.as_ref().unwrap().snapshot().tabs[0]
            .panes()
            .next()
            .unwrap()
            .id
            .clone();
        column_mutate(
            &mut state,
            &root,
            Action::LaunchTab {
                directory: root.as_os_str().as_encoded_bytes().to_vec(),
                argv: Vec::new(),
                focus: false,
            },
        );
        let nonfinal = column_scope(&mut state, &root, &anchor);
        assert_eq!(nonfinal.end, CloseEnd::Column);
        let tab = state
            .workspaces
            .as_ref()
            .unwrap()
            .snapshot()
            .tabs
            .last()
            .unwrap()
            .id
            .clone();
        let mut request = owner_request(
            super::request_id(),
            Action::Workspace(WorkspaceAction::CloseTab { tab: tab.clone() }),
        );
        request.consent = Some(Box::new(grant("g1-test", Some(tab), CloseEnd::Target)));
        super::close_target(&request, &mut state, &root, "g1-test", "tab-close-failed").unwrap();
        assert!(
            matches!(column_request(&mut state, &root, &anchor, Some(&consent_of(&nonfinal))).unwrap(),
            super::Response::Confirm(scope) if scope.end == CloseEnd::Window)
        );
        let final_scope = column_scope(&mut state, &root, &anchor);
        assert_eq!(final_scope.end, CloseEnd::Window);
        column_mutate(
            &mut state,
            &root,
            Action::Workspace(WorkspaceAction::NewWorkspace {
                name: None,
                focus: false,
            }),
        );
        let changed =
            column_request(&mut state, &root, &anchor, Some(&consent_of(&final_scope))).unwrap();
        assert!(
            matches!(changed, super::Response::Confirm(scope) if scope.end == CloseEnd::Session)
        );
        let scope = column_scope(&mut state, &root, &anchor);
        let record = sessions::tests::record(&state.sessions[0]).to_path_buf();
        fs::set_permissions(&record, fs::Permissions::from_mode(0o644)).unwrap();
        let error =
            column_request(&mut state, &root, &anchor, Some(&consent_of(&scope))).unwrap_err();
        assert_eq!(error.code, "column-close-failed");
        assert!(
            state
                .workspaces
                .as_ref()
                .unwrap()
                .snapshot()
                .tabs
                .iter()
                .any(|tab| tab.panes().any(|pane| pane.id == anchor)),
            "a failed stop keeps its pane"
        );
        fs::set_permissions(&record, fs::Permissions::from_mode(0o600)).unwrap();
        wait_until(
            "failed-stop terminal never reconciled",
            Duration::from_secs(5),
            || {
                reap_finished_sessions(&mut state, &crate::fixtures::inputs(), &root);
                state.sessions.len() == 1
            },
        );
        stop_generation_sessions(&mut state, &root, LaunchMode::Workspace).unwrap();
        drop(state);
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn a_consent_does_not_cover_a_run_that_reused_its_terminal_number() {
        let root = temporary_directory();
        let (mut state, _) = finishing_window(&root);
        let endpoint = root.join("terminal-9.sock");
        let a = start_column_run(&state, &root, "terminal-9", &endpoint);
        let run_a = a.run_id().to_owned();
        let first = column_scope(&mut state, &root, "p1");
        assert_eq!(first.untracked[0].run, run_a);
        let mut leased = vec![a];
        sessions::stop_managed_sessions(&mut leased, SESSION_CLEANUP_TIMEOUT).unwrap();
        drop(leased);
        column_scope(&mut state, &root, "p1"); // retires A before the number is reused
        let b = start_column_run(&state, &root, "terminal-9", &endpoint);
        let run_b = b.run_id().to_owned();
        assert_ne!(run_a, run_b);
        assert!(
            matches!(column_request(&mut state, &root, "p1", Some(&consent_of(&first))).unwrap(), super::Response::Confirm(scope) if scope.untracked[0].run == run_b)
        );
        assert!(
            sessions::session_finished(&mut state.sessions[0])
                .unwrap()
                .is_none()
        );
        state.sessions.push(b);
        stop_generation_sessions(&mut state, &root, LaunchMode::Workspace).unwrap();
        drop(state);
        // A failed pane start leaves its number free while its run can still be live.
        let root = temporary_directory();
        let (mut state, _) = finishing_window(&root);
        let mut workspace = state.workspaces.take().unwrap();
        let mut failed = Vec::new();
        assert!(
            workspace
                .dispatch(
                    &super::request_id(),
                    None,
                    Action::CreatePane {
                        tab: None,
                        argv: Vec::new(),
                        focus: false,
                    },
                    |_, _| Ok(Default::default()),
                    |operation| {
                        if let SessionOperation::Start { session, .. } = operation {
                            failed.push(start_column_run(
                                &state,
                                &root,
                                &session.id,
                                &session.endpoint,
                            ));
                            return Err("start timed out and rollback failed".into());
                        }
                        Ok(())
                    }
                )
                .is_err()
        );
        state.workspaces = Some(workspace);
        let first = column_scope(&mut state, &root, "p1");
        assert_eq!(first.untracked[0].terminal, "terminal-2");
        sessions::stop_managed_sessions(&mut failed, SESSION_CLEANUP_TIMEOUT).unwrap();
        drop(failed);
        column_scope(&mut state, &root, "p1");
        column_mutate(
            &mut state,
            &root,
            Action::CreatePane {
                tab: None,
                argv: Vec::new(),
                focus: false,
            },
        );
        assert!(
            matches!(column_request(&mut state, &root, "p1", Some(&consent_of(&first))).unwrap(), super::Response::Confirm(scope)
                if scope.untracked.is_empty() && scope.terminals.iter().any(|terminal|
                    terminal.target.terminal == "terminal-2" && terminal.run != first.untracked[0].run))
        );
        stop_generation_sessions(&mut state, &root, LaunchMode::Workspace).unwrap();
        drop(state);
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn a_final_column_close_stops_only_the_runs_it_listed() {
        let root = temporary_directory();
        let (mut state, _) = finishing_window(&root);
        let held = start_column_run(&state, &root, "terminal-9", &root.join("terminal-9.sock"));
        let scope = column_scope(&mut state, &root, "p1");
        assert_eq!(scope.untracked.len(), 1);
        let mut missing = consent_of(&scope);
        missing.runs.pop();
        assert!(matches!(
            column_request(&mut state, &root, "p1", Some(&missing)).unwrap(),
            super::Response::Confirm(_)
        ));
        // A lease held elsewhere fails before any tracked terminal is stopped.
        assert_eq!(
            column_request(&mut state, &root, "p1", Some(&consent_of(&scope)))
                .unwrap_err()
                .code,
            "column-close-failed"
        );
        assert!(
            sessions::session_finished(&mut state.sessions[0])
                .unwrap()
                .is_none()
        );
        sessions::tests::release_lease(held);
        fs::write(root.join("bad.record"), "malformed").unwrap();
        assert_eq!(
            column_request(&mut state, &root, "p1", None)
                .unwrap_err()
                .code,
            "column-close-failed"
        );
        assert!(
            sessions::session_finished(&mut state.sessions[0])
                .unwrap()
                .is_none()
        );
        fs::remove_file(root.join("bad.record")).unwrap();
        let request = owner_request(
            super::request_id(),
            Action::CloseColumn {
                pane: "p1".into(),
                consent: Some(consent_of(&scope)),
            },
        );
        let (scope, candidates) = super::close_scope(
            &request,
            &mut state,
            &root,
            "g1-test",
            "column-close-failed",
        )
        .unwrap();
        super::stop_consented(&mut state, &scope, candidates, "column-close-failed").unwrap();
        assert!(state.sessions.is_empty());
        check_late_run(&mut state, &root, "column-close-failed");
        drop(state);
        let root = temporary_directory();
        let (mut state, _) = finishing_window(&root);
        let extra = start_column_run(&state, &root, "terminal-9", &root.join("terminal-9.sock"));
        let extra_run = extra.run_id().to_owned();
        sessions::tests::release_lease(extra);
        let scope = column_scope(&mut state, &root, "p1");
        assert_eq!(
            scope.untracked,
            [super::UntrackedRun {
                terminal: "terminal-9".into(),
                run: extra_run,
            }]
        );
        assert!(matches!(
            column_request(&mut state, &root, "p1", Some(&consent_of(&scope))).unwrap(),
            super::Response::Ended(_)
        ));
        assert!(state.stopping.is_some() && state.sessions.is_empty());
        drop(state);

        let root = temporary_directory();
        let (mut state, _) = finishing_window(&root);
        state.window = Some("w-abcd1234".into());
        let failed = TempDir::private();
        let (starts, input, pid, _) = sessions::tests::retained_start(&failed, false);
        state.failed_starts = starts;
        let scope = column_scope(&mut state, &root, "p1");
        let reply = super::closed(column_request(
            &mut state,
            &root,
            "p1",
            Some(&consent_of(&scope)),
        ));
        drop(input);
        let pid = Pid::from_raw(pid.try_into().unwrap()).unwrap();
        rustix::process::waitpid(Some(pid), rustix::process::WaitOptions::empty()).unwrap();
        let (super::ControlResponse::Workspace(super::Response::Failure(error)), false) = reply
        else {
            panic!("final close with a retained child returned {reply:?}");
        };
        assert_eq!(error.code, "column-close-failed");
        assert!(error.detail.contains(&crate::windows::stop_command(
            state.window.as_deref(),
            "g1-test"
        )));
        assert_eq!(state.stopping, Some(StopReason::StopRequired));
        assert!(matches!(
            super::stop_window("g1-test", &mut state, &root, "g1-test"),
            Dispatched::Stop(eon_workspace_protocol::stop::Reply::Stopped { .. }, true)
        ));
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn a_close_after_a_failed_column_stop_retries_the_old_leases_busy() {
        for stop in [false, true] {
            let root = temporary_directory();
            let (mut state, _) = finishing_window(&root);
            sessions::stop_managed_sessions(&mut state.sessions, SESSION_CLEANUP_TIMEOUT).unwrap();
            state.sessions.clear();
            let tracked = sessions::tests::lease_race_host(&root, 1, "column");
            let untracked = sessions::tests::lease_race_host(&root, 9, "column");
            let mut runs = sessions::acquire_generation_sessions(
                &root,
                LaunchMode::Workspace,
                "g1-00000000000000000000000000000001",
                &[],
                None,
                Instant::now() + SESSION_CLEANUP_TIMEOUT,
            )
            .unwrap();
            let extra = runs.pop().unwrap();
            state.sessions = runs;
            let scope = column_scope(&mut state, &root, "p1");
            assert_eq!(scope.untracked.len(), 1);
            assert_eq!(
                super::stop_consented_runs(&mut state, &scope, vec![extra], "column-close-failed")
                    .unwrap_err()
                    .code,
                "column-close-failed"
            );
            assert_eq!(state.sessions.len(), 1);
            // The next request runs immediately; the peer still owns the old lease until after Busy.
            if stop {
                assert_eq!(
                    stop_generation_sessions(&mut state, &root, LaunchMode::Workspace).unwrap(),
                    ["terminal-1", "terminal-9"]
                );
            } else {
                assert!(matches!(
                    column_request(&mut state, &root, "p1", Some(&consent_of(&scope))).unwrap(),
                    super::Response::Ended(_)
                ));
            }
            assert!(state.sessions.is_empty());
            assert_eq!(tracked.finish(), ["leased", "stop-refused", "stopped"]);
            assert_eq!(
                untracked.finish(),
                [
                    "leased",
                    "stop-refused",
                    "busy",
                    "refused-closed",
                    "old-ended",
                    "leased",
                    "stopped"
                ]
            );
        }
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn failed_untracked_column_stops_stay_discoverable_and_keep_the_supervisor_available() {
        for keep_pane in [true, false] {
            let root = temporary_directory();
            let (mut state, _) = finishing_window(&root);
            if !keep_pane {
                let logs = (0..8).fold(root.join("logs"), |path, _| path.join("l".repeat(120)));
                state.log = DiagnosticLog::open_in(Ok(logs), "g1-test", "eon");
            }
            let endpoint = root.join("terminal-9.sock");
            let extra = start_column_run(&state, &root, "terminal-9", &endpoint);
            let extra_pid = sessions::tests::orbit_pid(&extra);
            let extra_run = extra.run_id().to_owned();
            let context = format!(
                "keep_pane={keep_pane}, Orbit pid {extra_pid}, run {extra_run}, endpoint {}",
                endpoint.display()
            );
            let scope = column_scope(&mut state, &root, "p1");
            assert_eq!(scope.untracked.len(), 1, "{context}: {scope:?}");
            assert_eq!(scope.untracked[0].run, extra_run, "{context}");
            sessions::tests::release_lease(extra);
            let deadline = Instant::now() + SESSION_CLEANUP_TIMEOUT;
            let acquired = sessions::acquire_generation_sessions(
                &root,
                LaunchMode::Workspace,
                "g1-00000000000000000000000000000001",
                &state.sessions,
                state.log.orbit_directory().ok(),
                deadline,
            )
            .unwrap_or_else(|error| panic!("{context}: discover and acquire before Stop: {error}"));
            kill_process(Pid::from_raw(extra_pid).unwrap(), Signal::STOP).unwrap();
            let pane_pid = sessions::tests::orbit_pid(&state.sessions[0]);
            if keep_pane {
                kill_process(Pid::from_raw(pane_pid).unwrap(), Signal::STOP).unwrap();
                // An unanswered poll prevents sending Stop to the surviving pane.
                assert!(sessions::send_program_status(&mut state.sessions[0], deadline).unwrap());
            }
            let Err(error) =
                super::stop_consented_runs(&mut state, &scope, acquired, "column-close-failed")
            else {
                panic!("{context}: Stop of frozen Orbit unexpectedly succeeded");
            };
            assert_eq!(error.code, "column-close-failed", "{context}: {error:?}");
            assert!(error.detail.contains("terminal-9"), "{context}: {error:?}");
            assert!(
                eon_workspace_protocol::current::encode_response(&super::Response::Failure(
                    error.clone()
                ))
                .is_ok(),
                "the close failure must fit EONW even with a long Orbit log path"
            );
            assert_eq!(state.sessions.len(), usize::from(keep_pane), "{context}");
            assert!(
                !state
                    .sessions
                    .iter()
                    .any(|session| session.run_id() == extra_run),
                "{context}: failed untracked run stayed in the supervisor's sessions"
            );
            if keep_pane {
                assert!(state.stopping.is_none());
                let retry = column_scope(&mut state, &root, "p1");
                assert_eq!(
                    retry.untracked, scope.untracked,
                    "{context}: retry must still list the live run"
                );
                kill_process(Pid::from_raw(pane_pid).unwrap(), Signal::CONT).unwrap();
            } else {
                assert!(
                    state.stopping.is_some(),
                    "an empty window stays for an explicit Stop"
                );
                assert!(error.detail.contains("eon window stop "), "{error:?}");
                assert_eq!(
                    super::scoped_close_response(
                        &mut state,
                        &root,
                        "g1-test",
                        "column-close-failed",
                        None
                    )
                    .unwrap_err()
                    .code,
                    "column-close-failed",
                    "a retry cannot answer Ended while the run lives"
                );
            }
            kill_process(Pid::from_raw(extra_pid).unwrap(), Signal::CONT)
                .unwrap_or_else(|error| panic!("{context}: resume failed: {error}"));
            let deadline = Instant::now() + SESSION_CLEANUP_TIMEOUT;
            // Wait for Orbit to finish changing its record and sockets, leaving discovery to reap it.
            let exited_start = crate::test_support::wait_for(
                &format!("{context}: resumed Orbit did not exit after {error:?}"),
                deadline.saturating_duration_since(Instant::now()),
                || {
                    let process = crate::platform::process(extra_pid as u32)
                        .unwrap_or_else(|error| panic!("{context}: observe resumed Orbit: {error}"))
                        .unwrap_or_else(|| panic!("{context}: child vanished before discovery"));
                    process.ended.then_some(process.start)
                },
            );
            let (untracked, pending) = sessions::untracked_runs(
                &root,
                LaunchMode::Workspace,
                "g1-00000000000000000000000000000001",
                &state.sessions,
                deadline,
            )
            .unwrap_or_else(|error| panic!("{context}: discover after Orbit exit: {error}"));
            assert!(
                untracked.is_empty() && pending == 0,
                "{context}: discovery still lists {:?}",
                untracked
                    .iter()
                    .map(|run| &run.identity)
                    .collect::<Vec<_>>()
            );
            let record = endpoint.with_extension("sock.record");
            assert!(
                !record
                    .try_exists()
                    .unwrap_or_else(|error| panic!("{context}: inspect record: {error}")),
                "{context}: discovery left {}",
                record.display()
            );
            assert!(
                crate::platform::process(extra_pid as u32)
                    .unwrap_or_else(|error| panic!("{context}: inspect reaping: {error}"))
                    .is_none_or(|process| process.start != exited_start),
                "{context}: discovery did not reap the ended child"
            );
            if keep_pane {
                assert!(
                    sessions::session_finished(&mut state.sessions[0])
                        .unwrap()
                        .is_none()
                );
                let (response, ended) = super::dispatch_control_request(
                    owner_request(
                        super::request_id(),
                        Action::Workspace(WorkspaceAction::Inspect),
                    ),
                    &mut state,
                    &crate::fixtures::inputs(),
                    &root,
                    &root,
                    "g1-test",
                );
                assert!(!ended);
                assert!(matches!(
                    response,
                    crate::control::ControlResponse::Workspace(super::Response::Snapshot(_))
                ));
                assert!(
                    matches!(column_request(&mut state, &root, "p1", Some(&consent_of(&scope))).unwrap(),
                    super::Response::Confirm(current) if current.untracked.is_empty())
                );
            }
            stop_generation_sessions(&mut state, &root, LaunchMode::Workspace).unwrap();
            drop(state);
        }
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn work_started_after_a_column_scope_is_stopped_by_its_consent() {
        let root = temporary_directory();
        let (mut state, gate) = finishing_window(&root);
        sessions::stop_managed_sessions(&mut state.sessions, SESSION_CLEANUP_TIMEOUT).unwrap();
        state.sessions.clear();
        let mut shell = leased_orbit(
            &root,
            &format!("set -m; read -r _ < '{}'; sleep 300", gate.display()),
        );
        shell.default_shell = true;
        state.sessions.push(shell);
        let deadline = Instant::now() + Duration::from_secs(10);
        let idle = loop {
            state.tend(Instant::now(), None);
            let scope = column_scope(&mut state, &root, "p1");
            if !scope.terminals[0].busy {
                break scope;
            }
            assert!(Instant::now() < deadline, "shell never reported idle");
            std::thread::sleep(Duration::from_millis(20));
        };
        fs::write(gate, "\n").unwrap();
        let deadline = Instant::now() + Duration::from_secs(10);
        loop {
            state.tend(Instant::now(), None);
            if column_scope(&mut state, &root, "p1").terminals[0].busy {
                break;
            }
            assert!(Instant::now() < deadline, "job never took the foreground");
            std::thread::sleep(Duration::from_millis(20));
        }
        assert!(matches!(
            column_request(&mut state, &root, "p1", Some(&consent_of(&idle))).unwrap(),
            super::Response::Ended(_)
        ));
        assert!(state.sessions.is_empty());
        drop(state);
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn sidebar_actions_in_off_answer_as_eon_c31_says() {
        let root = temporary_directory();
        let (mut state, _) = finishing_window(&root);
        state.attention = Some(crate::attention::Attention::new(false));
        for (action, code) in [
            (Action::SetSidebar { open: true }, Some("unavailable")),
            (Action::ToggleSidebar, Some("unavailable")),
            (Action::SetSidebar { open: false }, None),
        ] {
            let (response, _) = super::dispatch_control_request(
                owner_request(super::request_id(), action),
                &mut state,
                &crate::fixtures::inputs(),
                &root,
                &root,
                "g1-test",
            );
            match (code, response) {
                (
                    Some(code),
                    crate::control::ControlResponse::Workspace(super::Response::Failure(error)),
                ) => assert_eq!(error.code, code),
                (
                    None,
                    crate::control::ControlResponse::Workspace(super::Response::Snapshot(snapshot)),
                ) => assert_eq!(
                    snapshot.sidebar,
                    eon_workspace_protocol::current::Sidebar::Off
                ),
                _ => panic!("unexpected sidebar result"),
            }
        }
        state.workspaces = None;
        state.attention = None;
        for action in [
            Action::SetSidebar { open: true },
            Action::SetSidebar { open: false },
            Action::ToggleSidebar,
        ] {
            let (response, _) = super::dispatch_control_request(
                owner_request(super::request_id(), action),
                &mut state,
                &crate::fixtures::inputs(),
                &root,
                &root,
                "g1-test",
            );
            assert!(
                matches!(response, crate::control::ControlResponse::Workspace(super::Response::Failure(error)) if error.code == "session-unavailable")
            );
        }
        stop_generation_sessions(&mut state, &root, LaunchMode::Terminal).unwrap();
        drop(state);
    }

    #[test]
    fn a_scrollback_record_precedes_its_editor_and_only_a_confirmed_failure_discards() {
        let runtime = TempDir::new();
        let log = DiagnosticLog::open_in(Ok(runtime.join("logs")), "g1-test", "eon");
        let mut store = Snapshots::new(&runtime);
        let session = |id: &str| Session {
            id: id.into(),
            endpoint: crate::workspace::terminal_endpoint(
                &runtime,
                id.strip_prefix("terminal-").unwrap().parse().unwrap(),
            ),
        };
        let start = |file: &Path, id: &str| SessionOperation::Start {
            proposal: None,
            session: session(id),
            directory: runtime.clone(),
            command: LaunchCommand::Tool(vec!["editor".into(), file.as_os_str().to_owned()]),
            tab: Some("t1".into()),
        };
        let record = |file: &Path| file.with_file_name(".terminal");

        let started = store.write("p1", &history(Screen::Primary, 0, 0)).unwrap();
        let mut marked = None;
        mark_before_start(
            Some(&started),
            &mut marked,
            start(&started.file, "terminal-3"),
            |_| {
                assert_eq!(
                    fs::read_to_string(record(&started.file)).unwrap(),
                    "terminal-3"
                );
                Ok(())
            },
        )
        .unwrap();
        assert_eq!(marked, Some(session("terminal-3")));
        let directory = started.file.parent().unwrap().to_owned();
        settle_snapshot(&mut store, started, marked, true, &[], &log);
        assert!(directory.exists());
        store.retain(|_, _| false, &log);
        assert!(!directory.exists());

        let refused = store.write("p1", &history(Screen::Primary, 0, 0)).unwrap();
        fs::write(record(&refused.file), "planted").unwrap();
        let mut marked = None;
        assert!(
            mark_before_start(
                Some(&refused),
                &mut marked,
                start(&refused.file, "terminal-4"),
                |_| panic!("the editor started without its record"),
            )
            .is_err()
        );
        assert_eq!(marked, None);
        let directory = refused.file.parent().unwrap().to_owned();
        settle_snapshot(&mut store, refused, marked, false, &[], &log);
        assert!(!directory.exists());

        // A rollback that could not confirm its cleanup keeps the launch
        // record; the editor may run, so its snapshot stays until the record
        // goes, as a stop that ends the terminal removes it.
        let uncertain = |_: &str, endpoint: Option<&Path>| {
            endpoint.is_some_and(sessions::launch_record_remains)
        };
        for (id, unconfirmed) in [("terminal-5", false), ("terminal-6", true)] {
            let failed = store.write("p1", &history(Screen::Primary, 0, 0)).unwrap();
            if unconfirmed {
                fs::write(runtime.join(format!("{id}.sock.record")), "").unwrap();
            }
            let mut marked = None;
            assert!(
                mark_before_start(Some(&failed), &mut marked, start(&failed.file, id), |_| {
                    Err("start failed".into())
                })
                .is_err()
            );
            let file = failed.file.clone();
            settle_snapshot(&mut store, failed, marked, false, &[], &log);
            assert_eq!(
                fs::read_to_string(record(&file)).is_ok(),
                unconfirmed,
                "{id}"
            );
            store.retain(uncertain, &log);
            assert_eq!(file.exists(), unconfirmed, "{id}");
            if unconfirmed {
                fs::remove_file(runtime.join(format!("{id}.sock.record"))).unwrap();
                store.retain(uncertain, &log);
                assert!(!file.parent().unwrap().exists(), "{id}");
            }
        }
        assert!(!runtime.join("snapshots").exists());
    }

    #[test]
    fn fresh_launch_checks_packaged_nu_before_presentation() {
        use std::os::unix::fs::symlink;
        const ROOT: &str = "EON_TEST_NU_ROOT";
        if let Some(root) = std::env::var_os(ROOT).map(PathBuf::from) {
            let mut inputs = crate::fixtures::inputs();
            inputs.defaults.shell.command = vec!["eon-nu".into()];
            inputs.managed.shell_bin = Some(root.join("bin"));
            inputs.managed.nu = root.join("nu");
            inputs.venus = root.join("venus");
            let case = std::env::var("EON_TEST_NU_CASE").unwrap();
            let mut options = super::LaunchOptions::default();
            let mut child = Vec::new();
            if matches!(case.as_str(), "child" | "eon-nu" | "nu") {
                options.directory = Some(root.clone());
                let program = if case == "child" { "/bin/sh" } else { &case };
                child.push(program.into());
            } else if case == "retained" {
                let id = current_generation(&inputs).unwrap();
                let runtime = root.join("run/generations").join(id);
                super::prepare_runtime(&runtime).unwrap();
                super::record_launcher(&inputs, &runtime).unwrap();
            }
            let result = super::launch_current(
                &inputs,
                LaunchMode::Workspace,
                &child,
                false,
                false,
                "eon",
                &options,
            );
            fs::write(root.join("result"), result.unwrap_err()).unwrap();
            return;
        }
        let mut failures = Vec::new();
        for case in [
            "missing",
            "nonexec",
            "directory",
            "dangling",
            "linked",
            "own",
            "child",
            "eon-nu",
            "nu",
            "retained",
        ] {
            let root = TempDir::private();
            let nu = root.join("nu");
            script(&root.join("venus"), "#!/bin/sh\n: > \"$HOME/presented\"\n");
            match case {
                "nonexec" => fs::write(&nu, "").unwrap(),
                "directory" => fs::create_dir(&nu).unwrap(),
                "dangling" | "linked" => {
                    if case == "linked" {
                        script(&root.join("target"), "#!/bin/sh\n: > \"$HOME/ran\"\n");
                    }
                    symlink("target", &nu).unwrap();
                }
                _ => {}
            }
            if matches!(case, "own" | "directory" | "nu") {
                let name = if case == "directory" {
                    "nu"
                } else {
                    "/opt/bin/nu"
                };
                fs::write(
                    root.join("config.toml"),
                    format!("[shell]\ncommand = ['{name}']"),
                )
                .unwrap();
            }
            let output = Command::new(std::env::current_exe().unwrap())
                .args([
                    "--exact",
                    std::thread::current().name().unwrap(),
                    "--nocapture",
                ])
                .env_clear()
                .env(ROOT, &root)
                .env("EON_TEST_NU_CASE", case)
                .env("HOME", &root)
                .env("EON_CONFIG_HOME", &root)
                .env("EON_RUNTIME_DIR", root.join("run"))
                .current_dir(&root)
                .output()
                .unwrap();
            assert!(output.status.success(), "{output:?}");
            let error = fs::read_to_string(root.join("result")).unwrap();
            let presented = root.join("presented").exists();
            let allowed = matches!(case, "linked" | "own" | "child");
            if presented != allowed || (!allowed && !error.contains(nu.to_str().unwrap())) {
                failures.push((case, presented, error));
            }
            assert!(!root.join("ran").exists());
        }
        assert!(failures.is_empty(), "{failures:?}");
    }

    // Environment-sensitive startup runs in its own process, never changing the test runner.
    #[test]
    fn c38_supervisor_startup_process() {
        let Some(root) = std::env::var_os("EON_C38_STARTUP_ROOT").map(PathBuf::from) else {
            return;
        };
        let mut inputs = crate::fixtures::inputs();
        if root.join("venus").exists() {
            inputs.venus = root.join("venus");
        }
        if root.join("shell").exists() {
            inputs.orbit = std::env::var_os("ORBIT_BIN").unwrap().into();
            inputs.managed.shell_bin = Some(root.join("own/libexec/eon/bin"));
            inputs.managed.atuin_fallback_bin = Some(root.join("own/libexec/eon/atuin-fallback"));
            let shell = root.join("shell").to_str().unwrap().into();
            inputs.defaults.shell.command = vec![shell];
        } else if std::env::var_os("EON_C38_RECOVER_DIR").is_some() {
            inputs.orbit = std::env::var_os("ORBIT_BIN").unwrap().into();
        }
        let generation = std::env::var("EON_C38_GENERATION")
            .unwrap_or_else(|_| current_generation(&inputs).unwrap());
        let log = DiagnosticLog::open_in(
            Ok(root.join("logs")),
            "g1-00000000000000000000000000000001",
            "eon",
        );
        let lock = super::lock_supervisor_lifecycle(&root.join("startup.lock")).unwrap();
        let mode = if std::env::var_os("EON_C38_BASE").is_some() {
            LaunchMode::Terminal
        } else {
            LaunchMode::Workspace
        };
        // As in a launch, a configuration the start cannot read is the
        // start's failure.
        let result = super::WindowSettings::read(
            root.clone(),
            mode,
            &inputs,
            &super::LaunchOptions::default(),
            Some(&log),
        )
        .and_then(|settings| {
            super::supervise(
                &inputs,
                settings,
                lock,
                None,
                &root,
                &crate::generation::generation_directory(&root, &generation),
                &mut None,
                &[],
                std::env::var_os("EON_C38_RECOVER_DIR").map(PathBuf::from),
                &generation,
                mode,
                "",
                false,
                &log,
                super::TERMINAL_START_TIMEOUT,
            )
            .and_then(|status| {
                status.ok_or_else(|| "no live recovery: the named lifetime has ended".into())
            })
        });
        fs::write(
            root.join("startup-result"),
            match result {
                Ok(status) => format!("exit {status}"),
                Err(error) => error,
            },
        )
        .unwrap();
    }

    /// EON-C9: PATH folders that never answer hold neither a new terminal nor the window, and
    /// stay in the PATH. The folders before them keep their answer (eon-yaujl).
    #[test]
    fn a_silent_path_folder_does_not_hold_a_new_terminal() {
        use crate::{control, test_support::HANG};
        use eon_workspace_protocol::{current::Response::Snapshot, stop::Reply};
        use std::{env, os::unix::fs::symlink};
        let root = TempDir::private();
        let [other, drive, second_name, bin, tail] = [
            "other/libexec/eon/bin",
            "drive",
            "second-name",
            "own/libexec/eon/bin",
            "own/libexec/eon/atuin-fallback",
        ]
        .map(|folder| root.join(folder));
        for folder in [&other, &drive, &tail] {
            fs::create_dir_all(folder).unwrap();
        }
        let silent: Vec<_> = (0..40).map(|id| drive.join(id.to_string())).collect();
        symlink("../../../bin/eon-nu", other.join("nu")).unwrap();
        symlink(&tail, &second_name).unwrap();
        let venus = "#!/bin/sh\necho \"$HOME\"/drive/* >\"$HOME/asked\"\nprintf ready-v1\nexec cat >/dev/null\n";
        script(&root.join("venus"), venus);
        let report = "#!/bin/sh\nprintf '%s\\n' \"$PATH\" >>\"$HOME/paths\"\nexec sleep 60\n";
        script(&root.join("shell"), report);
        let host = env::var_os("PATH").unwrap();
        let mut host = env::split_paths(&host);
        let programs = host.find(|folder| folder.join("sleep").is_file()).unwrap();
        let with_silent = |before: &[&PathBuf], after: &[&PathBuf]| {
            let before = before.iter().copied().chain(&silent);
            env::join_paths(before.chain(after.iter().copied())).unwrap()
        };
        let expected = with_silent(&[&bin], &[&programs, &tail]);
        let expected = format!("{}\n", expected.to_str().unwrap());
        let inherited = with_silent(&[&other, &second_name], &[&programs]);
        let generation = current_generation(&crate::fixtures::inputs()).unwrap();
        let runtime = crate::generation::generation_directory(&root, &generation);
        prepare_runtime(&runtime).unwrap();
        let mut supervisor = Command::new(env::current_exe().unwrap());
        supervisor
            .args(["--exact", "--nocapture"])
            .arg("supervisor::tests::c38_supervisor_startup_process")
            .env("EON_C38_STARTUP_ROOT", &root)
            .env("EON_C38_GENERATION", &generation)
            .env("EON_SILENT_DRIVE", &drive)
            .env("HOME", &root)
            .env("XDG_STATE_HOME", root.join("state"))
            .env("EON_RUNTIME_DIR", root.join("runtime"))
            .env("PATH", inherited)
            .current_dir(&root)
            .stdin(std::process::Stdio::null());
        let mut supervisor = ChildGuard::new(supervisor.spawn().unwrap());
        let socket = runtime.join("eon.sock");
        // The lookups on the silent drive hang all this time.
        let tabs = |action| match control::send_action(&socket, action).unwrap() {
            control::ControlResponse::Workspace(Snapshot(snapshot)) => snapshot.tabs.len(),
            refused => panic!("{refused:?}"),
        };
        let started = |count| {
            let paths = || fs::read_to_string(root.join("paths")).unwrap_or_default();
            let what = format!("terminal {count} waits for the silent drive");
            wait_until(&what, HANG, || paths().lines().count() == count);
            assert_eq!(paths(), expected.repeat(count));
            assert_eq!(tabs(Action::Workspace(WorkspaceAction::Inspect)), count);
        };
        started(1);
        let launch = Action::LaunchTab {
            directory: b"/".to_vec(),
            argv: Vec::new(),
            focus: true,
        };
        assert_eq!(tabs(launch), 2);
        started(2);
        let stream = UnixStream::connect(&socket).unwrap();
        let stopped = control::send_stop_on(stream, &generation).unwrap();
        assert!(matches!(stopped, Reply::Stopped { .. }));
        let ended = || supervisor.try_wait().unwrap().is_some();
        wait_until("the supervisor does not end", HANG, ended);
        // Venus saw the first parked lookup. No later terminal asked the drive again.
        let before = fs::read_to_string(root.join("asked")).unwrap();
        assert!(!before.contains('*'), "{before}");
        for entry in fs::read_dir(drive).unwrap() {
            assert_eq!(fs::read(entry.unwrap().path()).unwrap(), b"asked\n");
        }
    }

    // Fresh launches retain committed metadata; eonbase does not register.
    #[test]
    fn c38_supervisor_startup_gates_recovery_and_retains_identity() {
        use crate::session_registry::Registry;
        for case in ["config", "launch", "base", "busy"] {
            let root = TempDir::private();
            let runtime = root
                .join("generations")
                .join(current_generation(&crate::fixtures::inputs()).unwrap());
            prepare_runtime(&runtime).unwrap();
            let registry = Registry::in_test_directory(root.join("state/eon/sessions"));
            let release = if case == "busy" {
                registry.create(None).unwrap();
                let lock = fs::File::open(root.join("state/eon/sessions/registry.lock")).unwrap();
                lock.lock().unwrap();
                let marker = root.join("state/eon/sessions/.tmp-test-retrying");
                Some(std::thread::spawn(move || {
                    wait_until("startup did not retry busy", Duration::from_secs(5), || {
                        marker.exists()
                    });
                    lock.unlock().unwrap();
                }))
            } else {
                None
            };
            if case == "config" {
                fs::write(root.join("config.toml"), "[shell]\ncommand = []\n").unwrap();
            }
            let mut command = Command::new(std::env::current_exe().unwrap());
            command
                .args([
                    "--exact",
                    "supervisor::tests::c38_supervisor_startup_process",
                    "--nocapture",
                ])
                .env("EON_C38_STARTUP_ROOT", &root)
                .env("HOME", &root)
                .env("XDG_STATE_HOME", root.join("state"))
                .env("EON_RUNTIME_DIR", root.join("runtime"))
                .current_dir(&root)
                .stdin(std::process::Stdio::null());
            if case == "base" {
                command.env("EON_C38_BASE", "1");
            }
            if case == "busy" {
                command.env("EON_C38_OBSERVE_BUSY_RETRY", "1");
            }
            let output = command.output().unwrap();
            if let Some(release) = release {
                release.join().unwrap();
            }
            assert!(
                output.status.success(),
                "{}",
                String::from_utf8_lossy(&output.stderr)
            );
            let error = fs::read_to_string(root.join("startup-result")).unwrap();
            match case {
                "config" => {
                    assert!(error.contains("shell.command"), "{error}");
                    assert!(registry.list().unwrap().is_empty());
                }
                "launch" | "busy" => {
                    let records = registry.list().unwrap();
                    assert_eq!(records.len(), if case == "busy" { 2 } else { 1 });
                    assert!(error.contains(&records.last().unwrap().id), "{error}");
                }
                "base" => {
                    assert!(registry.list().unwrap().is_empty());
                    assert!(!runtime.join("identity").exists());
                }
                _ => unreachable!(),
            }
        }
    }

    fn fixture_runtime(
        inputs: &super::Inputs,
        generation: &str,
        available: bool,
    ) -> super::Runtime {
        super::Runtime {
            created_build: generation.into(),
            active_build: generation.into(),
            generation: generation.into(),
            terminal_inventory: Vec::new(),
            venus: None,
            name: None,
            started_at: 1,
            eon_version: inputs.version.into(),
            workspace_protocol: super::VERSION,
            component_report: inputs.component_report().unwrap().into(),
            sessions: Vec::new(),
            attach: super::Availability {
                available,
                reason: "registering".into(),
            },
            stop: super::Availability {
                available: true,
                reason: "starting".into(),
            },
            busy: None,
        }
    }

    pub(super) fn check_replacement(runtime: &Path, generation: &str) {
        let mut state = admission_state(runtime, None, vec![]);
        let reply = super::stop_window(ADMISSION_GENERATION, &mut state, runtime, generation);
        assert_ne!(generation, ADMISSION_GENERATION);
        assert_eq!(refusal(&reply), Some("generation-mismatch"));
    }

    #[test]
    fn a_launch_reselects_when_its_selected_lifetime_ends() {
        let root = TempDir::private();
        let status = Command::new(std::env::current_exe().unwrap())
            .args(["--exact", "supervisor::tests::busy_launch_process"])
            .env("EON_TEST_BUSY_LAUNCH_ROOT", &root)
            .env("EON_TEST_BUSY_LAUNCH_CASE", "vanished")
            .env("EON_RUNTIME_DIR", &root)
            .env("EON_CONFIG_HOME", &root)
            .env_remove(crate::windows::WINDOW_RUNTIME)
            .status()
            .unwrap();
        assert!(status.success());
        assert!(root.join("checked").exists());
    }

    #[test]
    fn busy_launch_process() {
        let Some(root) = std::env::var_os("EON_TEST_BUSY_LAUNCH_ROOT").map(PathBuf::from) else {
            return;
        };
        let case = std::env::var("EON_TEST_BUSY_LAUNCH_CASE").unwrap();
        let inputs = crate::fixtures::inputs();
        if case == "vanished" {
            let id = ADMISSION_GENERATION;
            let runtime = crate::generation::generation_directory(&root, id);
            let path = super::supervisor_lock_path(&root, id);
            let owner = super::lock_supervisor_lifecycle(&path).unwrap();
            prepare_runtime(&runtime).unwrap();
            super::Identity::initial(id, &current_generation(&inputs).unwrap(), None)
                .publish(&runtime)
                .unwrap();
            ENDING_OWNER.set(Some((path, runtime, owner)));
            super::launch_current(
                &inputs,
                LaunchMode::Workspace,
                &[],
                false,
                false,
                "eon",
                &Default::default(),
            )
            .unwrap();
            fs::write(root.join("checked"), b"").unwrap();
            return;
        }
        let result = super::launch_current(
            &inputs,
            LaunchMode::Terminal,
            &[],
            matches!(case.as_str(), "reuse" | "present"),
            false,
            "eon",
            &super::LaunchOptions::default(),
        );
        fs::write(root.join("launch-result"), format!("{result:?}")).unwrap();
        if matches!(case.as_str(), "inspection" | "expiration" | "overloaded") {
            let window = crate::report::diagnostic_window(&inputs, true);
            let facts = crate::report::report_facts(&inputs, window);
            let tail = facts.log.map(|(_, tail)| tail).unwrap_or_default();
            fs::write(root.join("report-result"), tail).unwrap();
        }
        if case != "inspection" {
            let generation = current_generation(&inputs).unwrap();
            let (_, tail, _) = crate::diagnostics::newest_log(Some(&generation), true, 40).unwrap();
            assert_eq!(tail, "existing supervisor log\n");
        }
    }

    #[test]
    fn launch_reprobes_a_busy_supervisor_that_keeps_its_lifecycle_lock() {
        use eon_workspace_protocol::current::{
            LifecycleResponse, encode_lifecycle_response, encode_response,
        };
        use std::{io::Write, thread};
        for (case, expected, reason) in [
            ("inspection", "inspection: private", "inspection failed"),
            ("expiration", "timed out waiting", "lifecycle wait expired"),
            ("overloaded", "private-peer", "lifecycle wait expired"),
            ("reuse", "Ok(0)", ""),
            ("refusal", "already has a live Eon supervisor", ""),
            ("present", "cannot present", "presentation failed"),
        ] {
            let root = TempDir::new();
            let inputs = crate::fixtures::inputs();
            let generation = current_generation(&inputs).unwrap();
            let logs = root.join("state/eon/logs");
            let live = matches!(case, "reuse" | "refusal" | "present");
            if case != "inspection" {
                fs::create_dir_all(&logs).unwrap();
                let existing = logs.join(format!("{generation}-1-1.log"));
                fs::write(existing, "existing supervisor log\n").unwrap();
            }
            let runtime = root.join("runtime");
            let directory = crate::generation::generation_directory(&runtime, &generation);
            super::prepare_runtime(&directory).unwrap();
            let socket = directory.join("eon.sock");
            let (listener, queued) = eon_process::testing::busy_listener(&socket);
            fs::set_permissions(&socket, fs::Permissions::from_mode(0o600)).unwrap();
            let lock = super::supervisor_lock_path(&runtime, &generation);
            let _held = super::lock_supervisor_lifecycle(&lock).unwrap();
            let mut child = ChildGuard::new(
                Command::new(std::env::current_exe().unwrap())
                    .args(["--exact", "supervisor::tests::busy_launch_process"])
                    .env("EON_TEST_BUSY_LAUNCH_ROOT", &root)
                    .env("EON_TEST_BUSY_LAUNCH_CASE", case)
                    .env("EON_TEST_LIFECYCLE_MARKER", root.join("locking"))
                    .env("EON_RUNTIME_DIR", &runtime)
                    .env("XDG_STATE_HOME", root.join("state"))
                    .env_remove("EON_TERMINAL")
                    .spawn()
                    .unwrap(),
            );
            let deadline = Instant::now() + Duration::from_secs(20);
            // The launch met the full queue and reached the held lifecycle lock.
            while !root.join("locking").exists() {
                if child.try_wait().unwrap().is_some() {
                    let result = fs::read_to_string(root.join("launch-result"));
                    panic!("the launch returned before locking: {result:?}");
                }
                assert!(Instant::now() < deadline, "the launch never locked");
                thread::sleep(Duration::from_millis(1));
            }
            drop(queued);
            listener.set_nonblocking(true).unwrap();
            let listener = (case != "expiration").then_some(listener);
            let status = fixture_runtime(&inputs, &generation, true);
            let mut requests = 0;
            let left = || {
                Some(
                    deadline
                        .saturating_duration_since(Instant::now())
                        .max(Duration::from_millis(1)),
                )
            };
            loop {
                if let Some(status) = child.try_wait().unwrap() {
                    assert!(status.success(), "{case}: {status}");
                    break;
                }
                assert!(Instant::now() < deadline, "the launch did not return");
                let Some((mut stream, _)) = listener
                    .as_ref()
                    .and_then(|listener| listener.accept().ok())
                else {
                    thread::sleep(Duration::from_millis(5));
                    continue;
                };
                stream.set_nonblocking(false).unwrap();
                // I/O ends by the test's deadline; Darwin refuses the option only
                // once the peer has hung up, which bound_io allows.
                super::bound_io(&stream, stream.set_read_timeout(left())).unwrap();
                // A drained client closed without a request.
                if stream.read(&mut [0; 4096]).is_ok_and(|read| read > 0) {
                    requests += 1;
                    // Probes ask status then mode (2 and 5), and 3 is present_at.
                    let reply = if live && matches!(requests, 2 | 5) {
                        encode_response(&super::Response::Failure(super::failure(
                            "session-unavailable",
                            "",
                        )))
                    } else if live && !(case == "present" && requests == 3) {
                        encode_lifecycle_response(&LifecycleResponse::Runtime(status.clone()))
                    } else {
                        encode_lifecycle_response(&LifecycleResponse::Failure(super::failure(
                            if case == "overloaded" {
                                "supervisor-unavailable"
                            } else {
                                "fixture"
                            },
                            "private-peer",
                        )))
                    };
                    super::bound_io(&stream, stream.set_write_timeout(left())).unwrap();
                    let _ = stream.write_all(&reply.unwrap());
                }
            }
            let result = fs::read_to_string(root.join("launch-result")).unwrap();
            assert!(result.contains(expected), "{case}: {result}");
            let files: Vec<_> = fs::read_dir(&logs).unwrap().flatten().collect();
            let expected = usize::from(case != "inspection") + usize::from(!reason.is_empty());
            assert_eq!(files.len(), expected, "{case}");
            if !reason.is_empty() {
                let record = files
                    .iter()
                    .find(|entry| entry.file_name().to_string_lossy().starts_with("launch-"))
                    .unwrap();
                let raw = fs::read_to_string(record.path()).unwrap();
                assert!(raw.contains(reason) && raw.contains(&generation), "{raw}");
                assert!(raw.contains("eonbase mode, pid "), "{raw}");
                assert!(!raw.contains("private-peer") && !raw.contains("supervisor started"));
                if !live {
                    let report = fs::read_to_string(root.join("report-result")).unwrap();
                    if case == "overloaded" {
                        assert_eq!(report, "existing supervisor log\n");
                    } else {
                        assert_eq!(report, raw);
                    }
                }
            }
        }
    }

    #[test]
    fn deferred_recovered_launch_does_not_follow_a_pruned_workspace() {
        let root = TempDir::private();
        let config = root.join("config.toml");
        fs::write(
            &config,
            "[shell]\ncommand = [\"sh\", \"-c\", \"exec sleep 60\"]\n",
        )
        .unwrap();
        let mut inputs = crate::fixtures::inputs();
        inputs.orbit = std::env::var_os("ORBIT_BIN").unwrap().into();
        let (mut state, peer, _) = leased_window(&root);
        let set = state.workspaces.as_mut().unwrap();
        let expected = set.snapshot().workspace;
        set.dispatch(
            "add-survivor",
            None,
            Action::Workspace(WorkspaceAction::NewWorkspace {
                name: None,
                focus: false,
            }),
            crate::workspace::tests::prepared,
            |_| Ok(()),
        )
        .unwrap();
        let pair = set.pairs().next().unwrap().0.to_owned();
        set.session_ended(&pair, crate::workspace::SessionEnd::Exited, |_| Ok(()))
            .unwrap();
        let survivor = set
            .snapshots()
            .into_iter()
            .find(|s| s.workspace != expected)
            .unwrap();
        let terminal = survivor.tabs[0].panes().next().unwrap().session.clone();
        let number = terminal.strip_prefix("terminal-").unwrap().parse().unwrap();
        let live = sessions::tests::leased_orbit_at(
            &root,
            number,
            "exec sleep 60",
            Duration::from_secs(5),
        );
        let run = live.run_id().to_owned();
        state.sessions.push(live);
        state.recovered_launch = Some(super::RecoveredLaunch {
            workspace: expected.clone(),
            directory: root.clone(),
            deadline: Instant::now() + Duration::from_secs(5),
        });
        assert_eq!(
            state.workspaces.as_ref().unwrap().snapshot().workspace,
            expected
        );
        // A is still the shown session in the snapshot, but its last pane's
        // exit is already known to Orbit. The common dispatch must reconcile
        // that exit, which makes B shown before the deferred request is admitted.
        drop(peer);
        sessions::tests::finish(&mut state.sessions[0]);
        state.poll_recovered_launch(&inputs, &root, &root, ADMISSION_GENERATION);
        let after = state.workspaces.as_ref().unwrap().snapshot();
        let rows: Vec<_> = state
            .sessions
            .iter()
            .map(|s| (s.id.clone(), s.run_id().to_owned()))
            .collect();
        sessions::stop_managed_sessions(&mut state.sessions, Duration::from_secs(5)).unwrap();
        assert!(state.recovered_launch.is_none());
        assert_eq!(after.workspace, survivor.workspace);
        assert_eq!(after.workspaces.len(), 1);
        assert_eq!(
            after.tabs, survivor.tabs,
            "deferred launch must not start a tab in B"
        );
        assert_eq!(rows, [(terminal, run)]);
    }

    #[test]
    fn c38_restart_keeps_live_terminals_reachable_when_registry_is_unavailable() {
        use crate::{
            control,
            session_registry::{Registry, SetAside},
        };
        let generation = current_generation(&crate::fixtures::inputs()).unwrap();
        for case in [
            "corrupt",
            "permissions",
            "held",
            "state-root",
            "worker",
            "recover-dir",
        ] {
            let root = TempDir::private();
            let runtime = root
                .join("generations")
                .join(current_generation(&crate::fixtures::inputs()).unwrap());
            prepare_runtime(&runtime).unwrap();
            fs::set_permissions(&runtime, fs::Permissions::from_mode(0o700)).unwrap();
            let registry_root = root.join("state/eon/sessions");
            let registry = Registry::in_test_directory(registry_root.clone());
            registry.create(None).unwrap();
            let mut held = if matches!(case, "held" | "recover-dir") {
                let lock = fs::File::open(registry_root.join("registry.lock")).unwrap();
                lock.lock().unwrap();
                Some(lock)
            } else {
                None
            };
            if case == "corrupt" {
                fs::write(registry_root.join("allocator.json"), b"{").unwrap();
            }
            if case == "permissions" {
                fs::set_permissions(&registry_root, fs::Permissions::from_mode(0o755)).unwrap();
            }
            script(&root.join("venus"), ADMITTED_VENUS);
            let mut inputs = crate::fixtures::inputs();
            inputs.orbit = std::env::var_os("ORBIT_BIN").unwrap().into();
            super::record_launcher(&inputs, &runtime).unwrap();
            let log = DiagnosticLog::open_in(Ok(root.join("orbit-logs")), &generation, "eon");
            let live = super::start_orbit(
                &super::new_run_id(),
                &inputs,
                &root,
                &runtime.join("orbit.sock"),
                "terminal-1",
                &generation,
                &root,
                &[
                    "sh".into(),
                    "-c".into(),
                    "printf 'recovered-terminal\\n'; exec sleep 60".into(),
                ],
                true,
                None,
                &log,
                Instant::now() + Duration::from_secs(5),
                &mut sessions::FailedStarts::default(),
                &mut sessions::sleep_until,
            )
            .unwrap();
            let pid = orbit_pid(&live);
            sessions::tests::release_lease(live);
            let mut command = Command::new(std::env::current_exe().unwrap());
            command
                .args([
                    "--exact",
                    "supervisor::tests::c38_supervisor_startup_process",
                    "--nocapture",
                ])
                .env("EON_C38_STARTUP_ROOT", &root)
                .env("HOME", &root)
                .env("EON_C38_GENERATION", &generation)
                .env("XDG_STATE_HOME", root.join("state"))
                .env("EON_RUNTIME_DIR", root.join("runtime"))
                .current_dir(&root)
                .stdin(std::process::Stdio::null())
                .stdout(std::process::Stdio::piped())
                .stderr(std::process::Stdio::piped());
            if case == "state-root" {
                command
                    .env("HOME", "relative")
                    .env("XDG_STATE_HOME", "relative");
            }
            if case == "worker" {
                command.env("EON_C38_FAIL_WORKER", "1");
            }
            if case == "recover-dir" {
                command.env("EON_C38_RECOVER_DIR", &root);
                fs::write(
                    root.join("config.toml"),
                    "[shell]\ncommand = [\"sh\", \"-c\", \"exec sleep 60\"]\n",
                )
                .unwrap();
            }
            let mut child = command.spawn().unwrap();
            let socket = runtime.join("eon.sock");
            let deadline = Instant::now() + Duration::from_secs(10);
            let snapshot = loop {
                if socket.exists()
                    && let Ok(control::ControlResponse::Workspace(super::Response::Snapshot(
                        snapshot,
                    ))) =
                        control::send_action(&socket, Action::Workspace(WorkspaceAction::Inspect))
                    && snapshot.workspaces[0]
                        .registration_error
                        .as_ref()
                        .is_some_and(|error| case != "corrupt" || error.code == "session-registry")
                {
                    break snapshot;
                }
                if Instant::now() >= deadline || child.try_wait().unwrap().is_some() {
                    let _ = child.kill();
                    let output = child.wait_with_output().unwrap();
                    let pid = Pid::from_raw(pid).unwrap();
                    let _ = kill_process(pid, Signal::KILL);
                    let _ =
                        rustix::process::waitpid(Some(pid), rustix::process::WaitOptions::empty());
                    panic!(
                        "{case}: recovery unavailable: {} {}",
                        String::from_utf8_lossy(&output.stdout),
                        String::from_utf8_lossy(&output.stderr)
                    );
                }
                std::thread::sleep(Duration::from_millis(10));
            };
            assert_eq!(snapshot.workspaces[0].id, "s1");
            assert_eq!(snapshot.workspaces[0].persistent_id, None);
            if case == "state-root" {
                assert!(
                    snapshot.workspaces[0]
                        .registration_error
                        .as_ref()
                        .unwrap()
                        .detail
                        .contains("cannot resolve session state directory")
                );
            }
            if case == "worker" {
                assert!(
                    snapshot.workspaces[0]
                        .registration_error
                        .as_ref()
                        .unwrap()
                        .detail
                        .contains("worker spawn failure")
                );
            }
            let pane = snapshot.tabs[0].panes().next().unwrap();
            assert_eq!(pane.session, "terminal-1");
            assert_eq!(
                pane.endpoint,
                runtime.join("orbit.sock").as_os_str().as_encoded_bytes()
            );
            assert!(matches!(
                control::send_action(
                    &socket,
                    Action::ReadTerminal {
                        target: "p1".into()
                    }
                )
                .unwrap(),
                control::ControlResponse::Workspace(super::Response::Text(_))
            ));
            assert!(matches!(
                control::send_action(
                    &socket,
                    Action::Workspace(WorkspaceAction::NewWorkspace {
                        name: None,
                        focus: false
                    })
                )
                .unwrap(),
                control::ControlResponse::Workspace(super::Response::Failure(_))
            ));
            // EON-C38: a member whose registration completed unsuccessfully
            // stays unregistered after set-aside.
            if case == "recover-dir" {
                // These calls must complete while the registry worker is still
                // blocked, not after startup's five-second wait and refusal.
                assert_eq!(
                    snapshot.workspaces[0]
                        .registration_error
                        .as_ref()
                        .unwrap()
                        .code,
                    "registry-busy"
                );
                drop(held.take());
                let started = crate::test_support::wait_for(
                    "deferred recovery --dir tab",
                    Duration::from_secs(10),
                    || {
                        let Ok(control::ControlResponse::Workspace(super::Response::Snapshot(s))) =
                            control::send_action(
                                &socket,
                                Action::Workspace(WorkspaceAction::Inspect),
                            )
                        else {
                            return None;
                        };
                        (s.tabs.len() == 2).then_some(s)
                    },
                );
                assert_eq!(
                    started.tabs[1].directory,
                    root.as_os_str().as_encoded_bytes()
                );
                assert_eq!(
                    started.tabs[0].panes().next().unwrap().session,
                    "terminal-1"
                );
                assert!(started.tabs[1].panes().next().unwrap().live);
            }
            let mut kept = registry_root.clone();
            if case == "corrupt" {
                let Ok(SetAside::Moved { destination, .. }) = registry.set_aside() else {
                    panic!("the corrupt registry was not set aside");
                };
                kept = destination;
                let Ok(control::ControlResponse::Workspace(super::Response::Snapshot(after))) =
                    control::send_action(&socket, Action::Workspace(WorkspaceAction::Inspect))
                else {
                    panic!("no snapshot after set-aside");
                };
                assert_eq!(after.workspaces[0].persistent_id, None);
                assert_eq!(
                    after.workspaces[0].registration_error,
                    snapshot.workspaces[0].registration_error
                );
                assert!(matches!(
                    control::send_action(
                        &socket,
                        Action::ReadTerminal {
                            target: "p1".into()
                        }
                    )
                    .unwrap(),
                    control::ControlResponse::Workspace(super::Response::Text(_))
                ));
            }
            let stopped =
                control::send_stop_on(UnixStream::connect(&socket).unwrap(), &generation).unwrap();
            assert!(matches!(
                stopped,
                eon_workspace_protocol::stop::Reply::Stopped { .. }
            ));
            let output = child.wait_with_output().unwrap();
            assert!(
                output.status.success(),
                "{}",
                String::from_utf8_lossy(&output.stderr)
            );
            let _ = rustix::process::waitpid(
                Some(Pid::from_raw(pid).unwrap()),
                rustix::process::WaitOptions::empty(),
            );
            let log = fs::read_dir(root.join("logs"))
                .unwrap()
                .map(|entry| entry.unwrap())
                .find(|entry| entry.file_type().unwrap().is_file())
                .unwrap();
            let log = fs::read_to_string(log.path()).unwrap();
            assert!(
                log.contains("Eon Desktop exited: exit status: 0"),
                "{case}: {log}"
            );
            drop(held);
            if case == "corrupt" {
                assert_eq!(fs::read(kept.join("allocator.json")).unwrap(), b"{");
            }
            if case == "permissions" {
                assert_eq!(fs::metadata(&registry_root).unwrap().mode() & 0o7777, 0o755);
            }
        }
    }

    #[test]
    fn refused_startups_preserve_recovered_terminals_for_later_attach() {
        use crate::control;
        use rustix::process::test_kill_process;

        struct ReapOnDrop(Vec<i32>);
        impl Drop for ReapOnDrop {
            fn drop(&mut self) {
                for &raw in &self.0 {
                    if let Some(pid) = Pid::from_raw(raw) {
                        let _ = kill_process(pid, Signal::KILL);
                        let _ = rustix::process::waitpid(
                            Some(pid),
                            rustix::process::WaitOptions::empty(),
                        );
                    }
                }
            }
        }

        let root = TempDir::private();
        let mut inputs = crate::fixtures::inputs();
        inputs.orbit = std::env::var_os("ORBIT_BIN").unwrap().into();
        let generation = current_generation(&inputs).unwrap();
        let runtime = crate::generation::generation_directory(&root, &generation);
        prepare_runtime(&runtime).unwrap();
        fs::set_permissions(&runtime, fs::Permissions::from_mode(0o700)).unwrap();
        let log = DiagnosticLog::open_in(Ok(root.join("orbit-logs")), &generation, "eon");

        let mut cleanup = ReapOnDrop(Vec::new());
        let mut leases = Vec::new();
        let mut expected = Vec::new();
        for number in [1usize, 2usize] {
            let endpoint = crate::workspace::terminal_endpoint(&runtime, number);
            let marker = root.join(format!("pty-{number}.pid"));
            let script_cmd = format!(
                "printf 'recovered-pty-{number}:%s\\n' \"$$\" && printf '%s' \"$$\" > '{}' && exec sleep 60",
                marker.display()
            );
            let live = super::start_orbit(
                &super::new_run_id(),
                &inputs,
                &root,
                &endpoint,
                &format!("terminal-{number}"),
                &generation,
                &root,
                &["sh".into(), "-c".into(), script_cmd.into()],
                true,
                None,
                &log,
                Instant::now() + Duration::from_secs(5),
                &mut sessions::FailedStarts::default(),
                &mut sessions::sleep_until,
            )
            .unwrap();
            let orbit = orbit_pid(&live);
            cleanup.0.push(orbit);
            let deadline = Instant::now() + Duration::from_secs(5);
            let shell_pid = loop {
                if let Ok(text) = fs::read_to_string(&marker)
                    && let Ok(pid) = text.trim().parse::<i32>()
                {
                    break pid;
                }
                assert!(
                    Instant::now() < deadline,
                    "terminal-{number} never wrote its PTY pid"
                );
                std::thread::sleep(Duration::from_millis(10));
            };
            leases.push(live);
            expected.push((number, endpoint, orbit, shell_pid));
        }

        let spawn_supervisor = || {
            Command::new(std::env::current_exe().unwrap())
                .args([
                    "--exact",
                    "supervisor::tests::c38_supervisor_startup_process",
                    "--nocapture",
                ])
                .env("EON_C38_STARTUP_ROOT", &root)
                .env("HOME", &root)
                .env("EON_C38_GENERATION", &generation)
                .env("XDG_STATE_HOME", root.join("state"))
                .env("EON_RUNTIME_DIR", root.join("runtime"))
                .current_dir(&root)
                .stdin(std::process::Stdio::null())
                .stdout(std::process::Stdio::piped())
                .stderr(std::process::Stdio::piped())
                .spawn()
                .unwrap()
        };

        // A refused replacement supervisor leaves every terminal running.
        let refuse = |refusal: &str| {
            let output = spawn_supervisor().wait_with_output().unwrap();
            assert!(
                output.status.success(),
                "{}",
                String::from_utf8_lossy(&output.stderr)
            );
            let result = fs::read_to_string(root.join("startup-result")).unwrap();
            assert!(
                result.contains(refusal),
                "expected {refusal:?}, got: {result}"
            );
            for &(number, ref endpoint, orbit, shell_pid) in &expected {
                assert!(
                    test_kill_process(Pid::from_raw(orbit).unwrap()).is_ok(),
                    "terminal-{number} Orbit PID {orbit} died on {refusal:?}"
                );
                assert!(
                    test_kill_process(Pid::from_raw(shell_pid).unwrap()).is_ok(),
                    "terminal-{number} PTY shell PID {shell_pid} died on {refusal:?}"
                );
                assert!(
                    endpoint.exists(),
                    "terminal-{number} endpoint disappeared on {refusal:?}"
                );
            }
        };

        // Held leases make any attempt to acquire management fail as busy
        // before the expected identity refusal, also for pending pairs.
        for pending in [true, false] {
            for (_, endpoint, ..) in &expected {
                if pending {
                    sessions::mark_pending_pair(endpoint).unwrap();
                } else {
                    sessions::settle_pending_pair(endpoint).unwrap();
                }
            }
            refuse(&format!(
                "lifetime {generation} has surviving terminals but no committed identity"
            ));
            assert!(
                !runtime.join("identity").exists(),
                "refused recordless recovery backfilled the identity (pending: {pending})"
            );
        }
        for lease in leases {
            sessions::tests::release_lease(lease);
        }

        // With the identity committed, Venus fails startup admission.
        super::record_launcher(&inputs, &runtime).unwrap();
        script(
            &root.join("venus"),
            "#!/bin/sh\necho 'missing Wayland display' >&2\nexit 1\n",
        );
        refuse("cannot admit Eon Desktop presentation");
        assert!(
            runtime.join("identity").exists(),
            "generation identity must survive refused admission"
        );

        // Venus admits, and the supervisor recovers the exact same PTYs and
        // text: both refused starts left the terminals answering.
        script(&root.join("venus"), ADMITTED_VENUS);
        let mut child = spawn_supervisor();
        let socket = runtime.join("eon.sock");
        let deadline = Instant::now() + Duration::from_secs(10);
        let snapshot = loop {
            if socket.exists()
                && let Ok(control::ControlResponse::Workspace(super::Response::Snapshot(snapshot))) =
                    control::send_action(&socket, Action::Workspace(WorkspaceAction::Inspect))
                && snapshot.tabs.iter().flat_map(|tab| tab.panes()).count() == 2
            {
                break snapshot;
            }
            if Instant::now() >= deadline || child.try_wait().unwrap().is_some() {
                let _ = child.kill();
                let output = child.wait_with_output().unwrap();
                panic!(
                    "second supervisor did not recover terminals: {} {}",
                    String::from_utf8_lossy(&output.stdout),
                    String::from_utf8_lossy(&output.stderr)
                );
            }
            std::thread::sleep(Duration::from_millis(10));
        };
        let panes: Vec<_> = snapshot.tabs.iter().flat_map(|tab| tab.panes()).collect();
        for &(number, ref endpoint, orbit, shell_pid) in &expected {
            let session = format!("terminal-{number}");
            let pane = panes
                .iter()
                .find(|pane| pane.session == session)
                .unwrap_or_else(|| panic!("missing recovered {session} in {panes:?}"));
            assert_eq!(pane.endpoint, endpoint.as_os_str().as_encoded_bytes());
            assert!(
                test_kill_process(Pid::from_raw(orbit).unwrap()).is_ok(),
                "recovered {session} Orbit PID {orbit} is no longer live"
            );
            assert!(
                test_kill_process(Pid::from_raw(shell_pid).unwrap()).is_ok(),
                "recovered {session} PTY shell PID {shell_pid} is no longer live"
            );
            let want = format!("recovered-pty-{number}:{shell_pid}");
            let read_deadline = Instant::now() + Duration::from_secs(5);
            loop {
                if let Ok(control::ControlResponse::Workspace(super::Response::Text(text))) =
                    control::send_action(
                        &socket,
                        Action::ReadTerminal {
                            target: pane.id.clone(),
                        },
                    )
                    && text.text.contains(&want)
                {
                    break;
                }
                assert!(
                    Instant::now() < read_deadline,
                    "recovered {session} did not contain {want:?}"
                );
                std::thread::sleep(Duration::from_millis(20));
            }
        }
        let stopped =
            control::send_stop_on(UnixStream::connect(&socket).unwrap(), &generation).unwrap();
        assert!(matches!(
            stopped,
            eon_workspace_protocol::stop::Reply::Stopped { .. }
        ));
        let output = child.wait_with_output().unwrap();
        assert!(
            output.status.success(),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        for raw in cleanup.0.drain(..) {
            let _ = rustix::process::waitpid(
                Some(Pid::from_raw(raw).unwrap()),
                rustix::process::WaitOptions::empty(),
            );
        }
    }

    fn window_agents() -> crate::managed_environment::Agents {
        crate::managed_environment::Agents {
            terminal_access: crate::managed_environment::TerminalAccess::Window,
            send_enter_delay_ms: 300,
            send_typing_quiet_ms: 2000,
        }
    }

    #[test]
    fn failed_submit_does_not_retry_another_session() {
        use crate::session_registry::{Registry, Worker};
        use eon_workspace_protocol::current::WorkspaceTarget;

        // A replacement worker opens the real registry. Give this child its own state.
        let Some(root) = std::env::var_os("EON_TEST_FAILED_SUBMIT").map(PathBuf::from) else {
            let root = TempDir::private();
            assert!(
                Command::new(std::env::current_exe().unwrap())
                    .args([
                        "--exact",
                        "supervisor::tests::failed_submit_does_not_retry_another_session",
                        "--nocapture"
                    ])
                    .env("EON_TEST_FAILED_SUBMIT", &root)
                    .env("XDG_STATE_HOME", &root)
                    .status()
                    .unwrap()
                    .success()
            );
            return;
        };
        let inputs = crate::fixtures::inputs();
        let mut saved = crate::checkpoint::tests::fixture();
        saved.header.namespace = root.to_str().unwrap().into();
        let generation = saved.header.generation.clone();
        let runtime = crate::generation::generation_directory(&root, &generation);
        prepare_runtime(&runtime).unwrap();
        saved.core.sessions.truncate(2);
        for member in &mut saved.core.sessions {
            member.persistent_id = None;
            member.tabs[0].directory = root.as_os_str().as_encoded_bytes().to_vec();
        }
        let (mut state, _lease, _) = leased_window(&runtime);
        saved.core.sessions[0].tabs[0].columns[0].panes[0]
            .run
            .run_id = state.sessions[0].run_id().into();
        let (members, _) = WorkspaceSet::restore_crashed(
            &saved.core,
            &state.sessions,
            crate::workspace::IdAllocator::new(runtime.clone(), 0).unwrap(),
            Some(Registry::new().unwrap()),
            None,
            &root,
            inputs.defaults.popups.clone(),
        )
        .unwrap();
        state.workspaces = Some(members);
        state
            .start_pump
            .open_checkpoint(saved.header, None)
            .unwrap();
        state.registry_worker = Some(Worker::disconnected());
        let poll = |state: &mut SupervisorState| {
            state.poll_registry(&inputs, &root, &runtime, &generation)
        };
        poll(&mut state);
        assert!(state.registry_worker.is_none());
        let snapshot = |state: &SupervisorState| state.workspaces.as_ref().unwrap().snapshot();
        let failure = snapshot(&state).workspaces[0]
            .registration_error
            .clone()
            .unwrap();
        assert!(failure.detail.contains("worker ended"), "{failure:?}");

        for (id, count) in [("s2", 1), ("s1", 2)] {
            for action in [
                Action::Workspace(WorkspaceAction::SwitchWorkspace {
                    workspace: WorkspaceTarget::LocalId(id.into()),
                }),
                Action::CreatePane {
                    tab: None,
                    argv: vec![],
                    focus: true,
                },
            ] {
                super::dispatch_control_request(
                    super::Request {
                        consent: None,
                        id: super::request_id(),
                        caller: None,
                        action,
                    },
                    &mut state,
                    &inputs,
                    &root,
                    &runtime,
                    &generation,
                );
            }
            assert!(
                matches!(&state.registry_pending, Some(super::RegistryPending::Recovery(target)) if target == id)
            );
            wait_until(
                "registration did not finish",
                Duration::from_secs(5),
                || {
                    poll(&mut state);
                    state.registry_pending.is_none()
                },
            );
            poll(&mut state);
            assert!(
                state.registry_pending.is_none(),
                "unexpected retry after Start {id}"
            );
            assert_eq!(Registry::new().unwrap().list().unwrap().len(), count);
            let view = snapshot(&state);
            assert!(
                view.workspaces
                    .iter()
                    .any(|w| w.id == id && w.persistent_id.is_some())
            );
            if id == "s2" {
                assert_eq!(
                    view.workspaces[0].registration_error.as_ref(),
                    Some(&failure)
                );
            }
        }
    }

    #[test]
    fn c38_registered_recovery_retries_and_publishes_the_confirmed_same_member() {
        use crate::session_registry::{Fault, Operation, Registry, SetAside, Worker};
        use eon_workspace_protocol::current::{Change, SubscriptionMessage, WorkspaceChange};
        for set_aside in [false, true] {
            let (root, inputs, mut state, old_peer) = subscribed_window();
            drop(old_peer);
            let registry_root = root.join("registry");
            let registry = Registry::in_test_directory(registry_root.clone());
            let old = registry.create(None).unwrap();
            state.workspaces = Some(
                WorkspaceSet::registered_recovered(
                    Some(registry.clone()),
                    None,
                    crate::workspace::IdAllocator::new(root.clone(), 0).unwrap(),
                    root.clone(),
                    Some(root.clone()),
                    vec![(
                        1,
                        Session {
                            id: "terminal-1".into(),
                            endpoint: root.join("orbit.sock"),
                        },
                    )],
                    inputs.defaults.popups.clone(),
                )
                .unwrap(),
            );
            state.subscribers =
                crate::subscriptions::Subscribers::new("g1-00000000000000000000000000000001");
            let before = state.workspace_snapshot_in(None).unwrap();
            let Dispatched::Subscribe(subscriber) = super::dispatch(
                super::Incoming::Request(owner_request(
                    "recovered-subscribe".into(),
                    Action::Subscribe {
                        filter: Default::default(),
                        after: None,
                    },
                )),
                &mut state,
                &inputs,
                &root,
                &root,
                "g1-00000000000000000000000000000001",
                None,
            ) else {
                panic!("subscription refused");
            };
            let (stream, mut peer) = UnixStream::pair().unwrap();
            state
                .subscribers
                .attach(stream, *subscriber, Instant::now());
            let initial = subscription_messages(&mut peer);
            assert!(
                matches!(&initial[0], SubscriptionMessage::Subscribed(subscribed)
                if subscribed.snapshot.as_ref().unwrap().workspaces[0].workspace.persistent_id.is_none())
            );
            let lock = fs::File::open(registry_root.join("registry.lock")).unwrap();
            lock.lock().unwrap();
            let mut worker_registry = registry.clone();
            if set_aside {
                worker_registry.inject(Some(Fault::HandOffBusyRetry));
            }
            let mut worker = Worker::start(worker_registry).unwrap();
            worker.submit(Operation::Register).unwrap();
            state.registry_worker = Some(worker);
            state.registry_pending = Some(super::RegistryPending::Recovery("s1".into()));
            std::thread::sleep(Duration::from_millis(100));
            state.poll_registry(&inputs, &root, &root, "g1-00000000000000000000000000000001");
            assert!(
                state.workspace_snapshot_in(None).unwrap().workspaces[0]
                    .persistent_id
                    .is_none()
            );
            // EON-C38: still pending while its registry is damaged and set aside,
            // the retry registers it in the fresh registry under a new namespace.
            // The lock is held until the retry pauses, so it always pauses.
            if set_aside {
                wait_until("registration did not retry", Duration::from_secs(5), || {
                    registry_root.join(".tmp-test-retrying").exists()
                });
            }
            drop(lock);
            if set_aside {
                fs::write(registry_root.join("junk.txt"), b"{}").unwrap();
                let moved = registry.set_aside();
                assert!(matches!(moved, Ok(SetAside::Moved { .. })), "{moved:?}");
                fs::create_dir(&registry_root).unwrap();
                fs::set_permissions(&registry_root, fs::Permissions::from_mode(0o700)).unwrap();
                fs::write(registry_root.join(".tmp-test-release"), b"go").unwrap();
            }
            let deadline = Instant::now() + Duration::from_secs(5);
            while state.registry_pending.is_some() {
                assert!(
                    Instant::now() < deadline,
                    "recovered registration did not retry"
                );
                state.poll_registry(&inputs, &root, &root, "g1-00000000000000000000000000000001");
                state.end_turn(Instant::now());
                std::thread::sleep(Duration::from_millis(1));
            }
            let after = state.workspace_snapshot_in(None).unwrap();
            let id = registry.list().unwrap().last().unwrap().id.clone();
            assert_eq!(id[..32] != old.id[..32], set_aside);
            let id = format!("ps-{id}");
            assert_eq!(
                after.workspaces[0].persistent_id.as_deref(),
                Some(id.as_str())
            );
            assert_eq!(after.workspaces[0].registration_error, None);
            assert_eq!(after.workspace, before.workspace);
            assert_eq!(after.tabs, before.tabs);
            let messages = subscription_messages(&mut peer);
            assert!(messages.iter().any(|message| matches!(message,
                SubscriptionMessage::Event(event) if matches!(&event.change,
                    Change::Workspace { change: WorkspaceChange::Registered, workspace }
                        if workspace.workspace.id == "s1" && workspace.workspace.persistent_id.as_deref() == Some(id.as_str())))), "{messages:?}");
            drop((peer, state));
        }
    }

    #[test]
    fn c38_fresh_start_services_lifecycle_and_stop_before_registration_finishes() {
        stop_during_initial_registration(false);
    }

    #[test]
    fn c38_registration_completing_during_failed_stop_requires_retry() {
        stop_during_initial_registration(true);
    }

    fn stop_during_initial_registration(complete_during_stop: bool) {
        use crate::{
            control,
            session_registry::{Fault, Operation, Registry, Worker},
        };
        let root = TempDir::private();
        let inputs = crate::fixtures::inputs();
        let registry_root = root.join("registry");
        let mut registry = Registry::in_test_directory(registry_root.clone());
        registry.create(None).unwrap();
        registry.inject(Some(Fault::WaitBeforeRecordPublication));
        let mut worker = Worker::start(registry.clone()).unwrap();
        worker.submit(Operation::Create { name: None }).unwrap();
        let socket = root.join("eon.sock");
        let listener = control::ControlListener::bind(&socket).unwrap();
        let generation = "g1-00000000000000000000000000000001";
        let starting = fixture_runtime(&inputs, generation, false);
        let (release_tx, release_rx) = std::sync::mpsc::channel();
        let log = super::DiagnosticLog::open_in(Ok(root.join("logs")), generation, "eon");
        let runtime = root.to_path_buf();
        let completing = registry.clone();
        let supervisor = std::thread::spawn(move || {
            if complete_during_stop {
                sessions::tests::ON_OBSERVE.set(Some(Box::new(move || {
                    fs::write(registry_root.join(".tmp-test-release"), b"release").unwrap();
                    wait_until("registration during Stop", Duration::from_secs(3), || {
                        completing.list().is_ok_and(|list| list.len() == 2)
                    });
                })));
            }
            let pump = listener.start_pump(log);
            let (reg, r) =
                super::await_initial_registration(&listener, &runtime, &mut worker, &starting)?;
            control::tests::hold_after_stop_reply(release_rx);
            control::ShutdownReply::finish((pump, listener), r);
            Ok::<_, String>(reg)
        });
        let deadline = Instant::now() + Duration::from_secs(5);
        let left = deadline.saturating_duration_since(Instant::now());
        wait_until("registration did not wait", left, || {
            root.join("registry/.tmp-test-waiting").exists()
        });
        let control::ControlResponse::Lifecycle(
            eon_workspace_protocol::current::LifecycleResponse::Runtime(status),
        ) = control::send_action(&socket, Action::Workspace(WorkspaceAction::InspectRuntime))
            .unwrap()
        else {
            panic!("starting runtime inspection failed");
        };
        assert!(!status.attach.available);
        assert!(status.stop.available);
        assert!(status.sessions.is_empty());
        let awaiting = super::probe_supervisor(&inputs, &socket, generation)
            .expect_err("starting supervisor is not attachable yet");
        assert_eq!(
            awaiting.kind,
            control::EndpointFailureKind::Starting,
            "a competing launch must retry the still-starting supervisor"
        );
        let stop = || control::send_stop_on(UnixStream::connect(&socket).unwrap(), generation);
        if complete_during_stop {
            let (parent, _host) = sessions::tests::paused_host(&root);
            let first = stop().unwrap();
            assert!(root.join("orbit.sock.record").exists());
            sessions::tests::release_host(parent);
            assert!(matches!(
                first, eon_workspace_protocol::stop::Reply::Failure { code, detail }
                    if code == "stop-failed" && detail.contains("terminal process reaping exceeded")
            ));
            assert_eq!(registry.list().unwrap().len(), 2);
            assert!(matches!(
                control::send_action(&socket, Action::Workspace(WorkspaceAction::InspectRuntime)),
                Ok(control::ControlResponse::Lifecycle(
                    eon_workspace_protocol::current::LifecycleResponse::Runtime(status)
                )) if !status.attach.available && status.sessions.is_empty()
            ));
        }
        assert!(matches!(
            stop().unwrap(),
            eon_workspace_protocol::stop::Reply::Stopped { .. }
        ));
        let probe = (!socket.exists()).then(|| control::probe_generation_runtime(&socket));
        drop(release_tx);
        assert_eq!(
            probe
                .expect("control socket survived Stop reply")
                .unwrap_err()
                .kind,
            control::EndpointFailureKind::Dead
        );
        assert_eq!(supervisor.join().unwrap().unwrap(), None);
        if !complete_during_stop {
            fs::write(root.join("registry/.tmp-test-release"), b"release").unwrap();
            wait_until(
                "registration after shutdown",
                deadline.saturating_duration_since(Instant::now()),
                || registry.list().is_ok(),
            );
            assert_eq!(registry.list().unwrap().len(), 2);
        }
        assert!(!root.join("orbit.sock.record").exists());
    }

    #[test]
    fn c38_pending_registry_io_services_inspection_and_stop_and_discards_late_creation() {
        use crate::{
            control,
            session_registry::{Fault, Registry, Worker},
        };
        use eon_workspace_protocol::current::{Request, encode_request};
        use std::io::Write;
        let (root, inputs, mut state, peer) = subscribed_window();
        let registry_root = root.join("registry");
        let mut registry = Registry::in_test_directory(registry_root.clone());
        let registration = registry.create(None).unwrap();
        state.workspaces = Some(
            WorkspaceSet::registered_pending(
                Some(registry.clone()),
                registration,
                crate::workspace::IdAllocator::new(root.clone(), 0).unwrap(),
                root.clone(),
                Some(root.clone()),
                inputs.defaults.popups.clone(),
                true,
                |_, _| Ok(Default::default()),
                |_| Ok(()),
            )
            .unwrap()
            .0,
        );
        registry.inject(Some(Fault::WaitBeforeRecordPublication));
        state.registry_worker = Some(Worker::start(registry.clone()).unwrap());
        let before = state.workspaces.as_ref().unwrap().snapshot();
        let listener = control::ControlListener::bind(&root.join("eon.sock")).unwrap();
        let request = Request {
            consent: None,
            id: "paused-create".into(),
            caller: None,
            action: Action::Workspace(WorkspaceAction::NewWorkspace {
                name: None,
                focus: true,
            }),
        };
        let mut client = UnixStream::connect(root.join("eon.sock")).unwrap();
        client
            .write_all(&encode_request(&request).unwrap())
            .unwrap();
        let super::Accepted::Deferred(stream) = listener
            .accept(|incoming, peer| {
                super::dispatch(
                    incoming,
                    &mut state,
                    &inputs,
                    &root,
                    &root,
                    "g1-00000000000000000000000000000001",
                    peer,
                )
            })
            .unwrap()
        else {
            panic!("registry request did not defer");
        };
        if let Some(super::RegistryPending::Action {
            stream: pending, ..
        }) = &mut state.registry_pending
        {
            *pending = Some(stream);
        }
        let deadline = Instant::now() + Duration::from_secs(5);
        wait_until(
            "worker did not reach the publication barrier",
            deadline.saturating_duration_since(Instant::now()),
            || registry_root.join(".tmp-test-waiting").exists(),
        );
        let replay = super::dispatch(
            super::Incoming::Request(request),
            &mut state,
            &inputs,
            &root,
            &root,
            "g1-00000000000000000000000000000001",
            None,
        );
        assert!(
            matches!(replay, Dispatched::Reply(control::ControlResponse::Workspace(super::Response::Failure(error)), false) if error.code == "duplicate-request")
        );
        // The first accept returned with the file lock still held; another real client is serviced.
        let socket = root.join("eon.sock");
        let inspect = std::thread::spawn(move || {
            control::send_action(&socket, Action::Workspace(WorkspaceAction::Inspect))
        });
        loop {
            let accepted = listener
                .accept(|incoming, peer| {
                    super::dispatch(
                        incoming,
                        &mut state,
                        &inputs,
                        &root,
                        &root,
                        "g1-00000000000000000000000000000001",
                        peer,
                    )
                })
                .unwrap();
            if !matches!(accepted, super::Accepted::None) {
                break;
            }
            assert!(Instant::now() < deadline);
            std::thread::sleep(Duration::from_millis(1));
        }
        assert!(matches!(
            inspect.join().unwrap().unwrap(),
            control::ControlResponse::Workspace(super::Response::Snapshot(_))
        ));
        let socket = root.join("eon.sock");
        let stop = std::thread::spawn(move || {
            control::send_stop_on(
                UnixStream::connect(socket).unwrap(),
                "g1-00000000000000000000000000000001",
            )
        });
        loop {
            let accepted = listener
                .accept(|incoming, peer| {
                    super::dispatch(
                        incoming,
                        &mut state,
                        &inputs,
                        &root,
                        &root,
                        "g1-00000000000000000000000000000001",
                        peer,
                    )
                })
                .unwrap();
            if accepted.finish_shutdown() {
                break;
            }
            assert!(Instant::now() < deadline);
            std::thread::sleep(Duration::from_millis(1));
        }
        assert!(matches!(
            stop.join().unwrap().unwrap(),
            eon_workspace_protocol::stop::Reply::Stopped { .. }
        ));
        assert!(state.stopping.is_some());
        fs::write(registry_root.join(".tmp-test-release"), b"release").unwrap();
        while state.registry_pending.is_some() {
            assert!(Instant::now() < deadline);
            state.poll_registry(&inputs, &root, &root, "g1-00000000000000000000000000000001");
            std::thread::sleep(Duration::from_millis(1));
        }
        assert!(state.sessions.is_empty());
        assert_eq!(state.workspaces.as_ref().unwrap().snapshot(), before);
        assert_eq!(
            registry.list().unwrap().len(),
            2,
            "only retained metadata may finish after Stop"
        );
        drop((client, listener, peer, state));
    }

    /// The window's last terminal exits in the same moment as a request. The
    /// request starts nothing and the window ends, or it fills the empty tab
    /// and the window goes on. It never stays open without an answer, and a
    /// request that fails anyway keeps its own error (eon-2p55v).
    #[test]
    fn a_request_after_the_last_terminal_exited_leaves_no_broken_window() {
        use crate::{
            control,
            managed_environment::PopupCommand,
            session_registry::{Fault, Operation, Registry, Worker},
        };
        use eon_workspace_protocol::current::{
            Direction, HEADER_BYTES, Response, WorkspaceTarget, declared_message_len,
            decode_response,
        };
        let sleep = ["sh", "-c", "exec sleep 30"];
        let mut inputs = crate::fixtures::inputs();
        inputs.orbit = std::env::var_os("ORBIT_BIN").unwrap().into();
        inputs.defaults.shell.command = sleep.map(String::from).into();
        let mut catalog = inputs.defaults.popups.clone();
        let files = catalog.entries.iter_mut().find(|entry| entry.id == "files");
        files.unwrap().command = PopupCommand::Argv(sleep.map(OsString::from).into());
        // The reply as a client reads it.
        let answer = |mut client: UnixStream| {
            let mut reply = vec![0; HEADER_BYTES];
            client.read_exact(&mut reply).unwrap();
            reply.resize(declared_message_len(&reply).unwrap(), 0);
            client.read_exact(&mut reply[HEADER_BYTES..]).unwrap();
            match decode_response(&reply).unwrap() {
                Response::Failure(error) => match error.detail.split_once(" persistent_id=ps-") {
                    Some((text, _)) => {
                        format!("{}, {}", error.code, text.rsplit("; ").next().unwrap())
                    }
                    None => error.code,
                },
                Response::Ended(_) => "ended".into(),
                _ => "served".into(),
            }
        };
        let launch = Action::LaunchTab {
            directory: b"/".to_vec(),
            argv: Vec::new(),
            focus: true,
        };
        let tab = Action::Workspace(WorkspaceAction::CreateTab);
        let create = Action::Workspace(WorkspaceAction::NewWorkspace {
            name: None,
            focus: false,
        });
        let rename = |workspace| {
            Action::Workspace(WorkspaceAction::RenameWorkspace {
                workspace,
                name: "renamed".into(),
            })
        };
        let missing = Some(WorkspaceTarget::LocalId("s9".into()));
        let subscribe = Action::Subscribe {
            filter: Default::default(),
            after: None,
        };
        let pane = Action::CreatePane {
            tab: None,
            argv: Vec::new(),
            focus: true,
        };
        let history = Action::EditTerminalHistory {
            target: "p1".into(),
        };
        let focus = Action::Workspace(WorkspaceAction::Focus(Direction::Right));
        let ending = "generation-ending";
        let created = "generation-ending, registered";
        let renamed = "generation-ending, new name saved for";
        // The registry when the terminal exits ("working" on this request),
        // whether that terminal sent the request, the reply, and the members
        // registered after it (EON-C10).
        let rows = [
            (launch.clone(), "idle", false, ending, 1),
            (tab, "idle", false, ending, 1),
            (create.clone(), "idle", false, ending, 1),
            (create.clone(), "working", false, created, 2),
            (create.clone(), "recovering", false, "registry-busy", 2),
            (rename(None), "idle", false, renamed, 1),
            (rename(None), "working", false, renamed, 1),
            (rename(None), "set aside", false, "unknown-session", 0),
            (subscribe.clone(), "idle", false, ending, 1),
            (launch, "idle", true, "unknown-caller", 1),
            (create, "working", true, "unknown-caller", 2),
            (subscribe, "idle", true, "unknown-caller", 1),
            (rename(missing), "idle", false, "unknown-session", 1),
            (history, "idle", false, "unknown-target", 1),
            (Action::NextAttention, "idle", false, "no-attention", 1),
            (focus, "idle", false, "ended", 1),
            (pane, "idle", false, "served", 1),
        ];
        let mut broken = Vec::new();
        for (action, at_exit, called, expected, members) in rows {
            let root = TempDir::private();
            let registry_root = root.join("registry");
            let mut registry = Registry::in_test_directory(registry_root.clone());
            let registration = registry.create(None).unwrap();
            let (mut state, peer, _) = leased_window(&root);
            let first = Session {
                id: state.sessions[0].id.clone(),
                endpoint: state.sessions[0].endpoint.clone(),
            };
            state.workspaces = Some(
                WorkspaceSet::registered_recovered(
                    Some(registry.clone()),
                    Some(registration),
                    crate::workspace::IdAllocator::new(root.clone(), 0).unwrap(),
                    root.clone(),
                    Some(root.clone()),
                    vec![(1, first)],
                    catalog.clone(),
                )
                .unwrap(),
            );
            if at_exit == "working" {
                registry.inject(Some(Fault::WaitBeforeRecordPublication));
            }
            let mut worker = Worker::start(registry.clone()).unwrap();
            if at_exit == "recovering" {
                worker.submit(Operation::Register).unwrap();
                state.registry_pending = Some(super::RegistryPending::Recovery("s1".into()));
            }
            if at_exit == "set aside" {
                fs::rename(&registry_root, root.join("aside")).unwrap();
            }
            state.registry_worker = Some(worker);
            state.attention = Some(crate::attention::Attention::new(true));
            let terminal = &state.sessions[0];
            let caller =
                called.then(|| sessions::terminal_identity(&terminal.id, terminal.run_id()));
            let serve = |state: &mut SupervisorState, id: &str, caller, action| {
                let incoming = super::Incoming::Request(super::Request {
                    consent: None,
                    id: id.into(),
                    caller,
                    action,
                });
                let (by, generation) = (Principal::Owner, ADMISSION_GENERATION);
                match super::dispatch_as(incoming, by, state, &inputs, &root, &root, generation) {
                    Dispatched::Reply(response, shutdown) => {
                        let (client, server) = UnixStream::pair().unwrap();
                        control::complete(server, response);
                        (answer(client), shutdown)
                    }
                    Dispatched::Deferred => ("deferred".into(), false),
                    _ => ("other".into(), false),
                }
            };
            // The terminal exits here, or once the registry works.
            let peer = (at_exit == "working").then_some(peer);
            let (mut reply, shutdown) = serve(&mut state, "request", caller, action.clone());
            let (client, server) = UnixStream::pair().unwrap();
            let mut deferred = false;
            if let Some(super::RegistryPending::Action { stream, .. }) = &mut state.registry_pending
            {
                *stream = Some(server);
                deferred = true;
            }
            let limit = Duration::from_secs(5);
            if peer.is_some() {
                wait_until("the registry did not reach its barrier", limit, || {
                    registry_root.join(".tmp-test-waiting").exists()
                });
                drop(peer);
                fs::write(registry_root.join(".tmp-test-release"), b"release").unwrap();
            }
            wait_until("the registry did not finish", limit, || {
                state.poll_registry(&inputs, &root, &root, ADMISSION_GENERATION);
                state.registry_pending.is_none()
            });
            if deferred {
                reply = answer(client);
            }
            let live = state.sessions.len();
            // The supervisor's loop ends on either.
            let ends = shutdown || state.may_exit();
            let inspect = Action::Workspace(WorkspaceAction::Inspect);
            let after = (!shutdown).then(|| serve(&mut state, "after", None, inspect).0);
            let registered = registry.list().unwrap().len();
            if live > 0 {
                stop_generation_sessions(&mut state, &root, LaunchMode::Workspace).unwrap();
            }
            let (goes_on, then) = match expected {
                "served" => (true, "served"),
                _ => (false, "ended"),
            };
            if (reply.as_str(), live, ends, registered)
                != (expected, usize::from(goes_on), !goes_on, members)
                || after.as_deref().is_some_and(|after| after != then)
            {
                broken.push(format!(
                    "{action:?}, {at_exit}, called {called}: {reply}, {live} live, ends {ends}, then {after:?}, {registered} registered"
                ));
            }
        }
        assert!(broken.is_empty(), "{}", broken.join("\n"));
    }

    /// A supervisor keeps a `Subscribe`'s connection for the stream, which
    /// changes nothing in the window; it refuses one it cannot serve with
    /// an ordinary failure reply (EON-C39).
    #[test]
    fn a_subscription_keeps_its_connection_and_changes_nothing() {
        let root = TempDir::new();
        let inputs = crate::fixtures::inputs();
        let workspace = WorkspaceSet::pending(
            root.clone(),
            root.clone(),
            Some(root.clone()),
            inputs.defaults.popups.clone(),
            |_, _| Ok(Default::default()),
            |_| Ok(()),
        )
        .unwrap();
        let mut state = admission_state(&root, Some(workspace), Vec::new());
        let subscribe = |state: &mut SupervisorState, caller: Option<&str>, filter| {
            super::dispatch(
                super::Incoming::Request(super::Request {
                    consent: None,
                    id: "subscribe-1".into(),
                    caller: caller.map(Into::into),
                    action: Action::Subscribe {
                        filter,
                        after: None,
                    },
                }),
                state,
                &inputs,
                &root,
                &root,
                "g1-00000000000000000000000000000001",
                None,
            )
        };
        let refusal = |dispatched| match dispatched {
            Dispatched::Reply(
                super::ControlResponse::Workspace(super::Response::Failure(failure)),
                false,
            ) => failure.code,
            _ => panic!("a subscription is refused"),
        };
        let before = state.workspace_snapshot_in(None).unwrap();
        let Dispatched::Subscribe(subscriber) = subscribe(&mut state, None, Default::default())
        else {
            panic!("a subscription is served");
        };
        let (stream, mut peer) = UnixStream::pair().unwrap();
        peer.set_read_timeout(Some(Duration::from_secs(2))).unwrap();
        state
            .subscribers
            .attach(stream, *subscriber, Instant::now());
        let mut message = vec![0; eon_workspace_protocol::current::HEADER_BYTES];
        peer.read_exact(&mut message).unwrap();
        message.resize(
            eon_workspace_protocol::current::declared_message_len(&message).unwrap(),
            0,
        );
        peer.read_exact(&mut message[eon_workspace_protocol::current::HEADER_BYTES..])
            .unwrap();
        let eon_workspace_protocol::current::SubscriptionMessage::Subscribed(subscribed) =
            eon_workspace_protocol::current::decode_subscription_message(&message).unwrap()
        else {
            panic!("no SUBSCRIBED");
        };
        assert_eq!(subscribed.generation, "g1-00000000000000000000000000000001");
        assert_eq!(
            subscribed.snapshot.unwrap().workspaces[0].workspace.id,
            before.workspace
        );
        // Serving turns changes no selection, shown workspace or popup.
        for _ in 0..3 {
            state.serve_subscribers(Instant::now());
        }
        assert_eq!(state.workspace_snapshot_in(None).unwrap(), before);
        assert!(state.venus.is_none());

        let missing = eon_workspace_protocol::current::Filter {
            workspaces: vec![eon_workspace_protocol::current::WorkspaceTarget::LocalId(
                "s9".into(),
            )],
            ..Default::default()
        };
        assert_eq!(
            refusal(subscribe(&mut state, None, missing)),
            "unknown-session"
        );
        assert_eq!(
            refusal(subscribe(&mut state, Some("orbit-9"), Default::default())),
            "unknown-caller"
        );
        // While a Stop is incomplete, a subscriber that hung up still
        // leaves.
        let Dispatched::Subscribe(hung_up) = subscribe(&mut state, None, Default::default()) else {
            panic!("a subscription is served");
        };
        let (stream, hung_up_peer) = UnixStream::pair().unwrap();
        state.subscribers.attach(stream, *hung_up, Instant::now());
        assert_eq!(state.subscribers.len(), 2);
        state.stopping = Some(StopReason::StopRequired);
        assert_eq!(
            refusal(subscribe(&mut state, None, Default::default())),
            "stop-incomplete"
        );
        let Dispatched::Reply(
            super::ControlResponse::Workspace(super::Response::Failure(stopping)),
            false,
        ) = subscribe(&mut state, None, Default::default())
        else {
            panic!("a subscription is refused");
        };
        assert_eq!(stopping.code, "stop-incomplete");
        assert!(
            stopping
                .detail
                .starts_with("window cleanup is incomplete; retry `eon window stop "),
            "{}",
            stopping.detail
        );
        crate::subscriptions::tests::hang_up(hung_up_peer);
        state.serve_subscribers(Instant::now());
        assert_eq!(state.subscribers.len(), 1);
        state.stopping = None;
        let mut peers: Vec<_> = (1..32)
            .map(|_| subscribe_window(&mut state, &inputs, &root, "watch", None).0)
            .collect();
        assert_eq!(state.subscribers.len(), 32);
        assert_eq!(
            refusal(subscribe(&mut state, None, Default::default())),
            "subscriber-limit"
        );
        crate::subscriptions::tests::hang_up(peers.pop().unwrap());
        let replacement = subscribe(&mut state, None, Default::default());
        let Dispatched::Subscribe(subscriber) = replacement else {
            panic!("replacement refused: {}", refusal(replacement));
        };
        let (stream, mut replacement) = UnixStream::pair().unwrap();
        state
            .subscribers
            .attach(stream, *subscriber, Instant::now());
        assert!(matches!(
            subscription_messages(&mut replacement).as_slice(),
            [
                eon_workspace_protocol::current::SubscriptionMessage::Subscribed(_),
                ..
            ]
        ));
        peers.push(peer);
        peers.push(replacement);
        assert_eq!(state.subscribers.len(), 32);
        // eonbase has no workspace to subscribe to.
        state.workspaces = None;
        assert_eq!(
            refusal(subscribe(&mut state, None, Default::default())),
            "session-unavailable"
        );
        // Stop, quit and the final close end the stream.
        state.subscribers.end("g1-00000000000000000000000000000001");
        for mut watcher in peers {
            assert!(matches!(
                subscription_messages(&mut watcher).last(),
                Some(eon_workspace_protocol::current::SubscriptionMessage::End(_))
            ));
        }
        drop(state);
    }

    /// EON-C39: the events of a change an action makes are written to a
    /// subscriber before the acting client can read its reply, so a client
    /// that learns of a change by subscription never learns of it later than
    /// the client that made it.
    #[test]
    fn an_actions_events_reach_subscribers_before_its_reply() {
        let (root, inputs, mut state, peer) = subscribed_window();
        let control = super::ControlListener::bind(&root.join("eon.sock")).unwrap();
        let client = rename_client(&root, peer);
        serve_turn(&control, &mut state, &inputs, &root);
        let (reply, held) = client.join().unwrap();
        assert!(matches!(reply, super::Response::Snapshot(_)), "{reply:?}");
        assert_eq!(renames(&held), [Some("renamed".to_owned())], "{held:?}");
        drop(control);
        drop(state);
    }

    #[test]
    fn a_subscriber_that_keeps_sending_cannot_hold_up_an_inspect() {
        use eon_workspace_protocol::current::{
            HEADER_BYTES, declared_message_len, decode_response,
        };
        use std::io::Write;

        let (root, inputs, mut state, mut peer) = subscribed_window();
        assert_eq!(state.subscribers.len(), 1);
        let socket = root.join("eon.sock");
        let control = super::ControlListener::bind(&socket).unwrap();
        let mut client =
            crate::control::test_send(&socket, None, Action::Workspace(WorkspaceAction::Inspect));

        // Keep the peer open so draining the burst cannot mistake EOF for rejection.
        peer.write_all(&[0; 1024]).unwrap();
        serve_turn(&control, &mut state, &inputs, &root);

        let mut reply = vec![0; HEADER_BYTES];
        client.read_exact(&mut reply).unwrap();
        reply.resize(declared_message_len(&reply).unwrap(), 0);
        client.read_exact(&mut reply[HEADER_BYTES..]).unwrap();
        let reply = decode_response(&reply).unwrap();
        assert!(matches!(reply, super::Response::Snapshot(_)), "{reply:?}");
        assert_eq!(state.subscribers.len(), 0);
    }

    /// EON-C39: disconnecting the last reader preserves bounded replay across
    /// workspace mutations so reconnecting with the saved cursor resumes.
    #[test]
    fn last_subscriber_disconnect_resumes_ordered_events_across_gap() {
        use eon_workspace_protocol::current::{Resume, SubscriptionMessage};
        let (root, inputs, mut state, first) = subscribed_window();
        let (second, messages) = subscribe_window(&mut state, &inputs, &root, "subscribe-2", None);
        let SubscriptionMessage::Subscribed(initial) = &messages[0] else {
            panic!("{messages:?}");
        };
        crate::subscriptions::tests::hang_up(first);
        crate::subscriptions::tests::hang_up(second);
        state.end_turn(Instant::now());
        assert_eq!(state.subscribers.len(), 0);
        for (id, name) in [("gap-1", "first"), ("gap-2", "second")] {
            rename_workspace(&mut state, id, name);
            state.end_turn(Instant::now());
        }
        let cursor = Resume {
            stream: initial.stream.clone(),
            seq: initial.seq,
        };
        let (_, messages) =
            subscribe_window(&mut state, &inputs, &root, "resubscribe-1", Some(cursor));
        let SubscriptionMessage::Subscribed(head) = &messages[0] else {
            panic!("{messages:?}");
        };
        assert_eq!(
            (head.stream.as_str(), head.seq, head.snapshot.is_none()),
            (initial.stream.as_str(), initial.seq, true)
        );
        let seqs: Vec<_> = messages[1..]
            .iter()
            .map(|m| match m {
                SubscriptionMessage::Event(e) => e.seq,
                other => panic!("{other:?}"),
            })
            .collect();
        assert_eq!(seqs, [initial.seq + 1, initial.seq + 2]);
        assert_eq!(
            renames(&messages),
            [Some("first".into()), Some("second".into())]
        );
    }

    /// A deferred registry action completes on a later turn; the tending
    /// change is published while it waits, then the confirmed rename follows.
    #[test]
    fn a_turn_with_an_action_publishes_once() {
        let (root, inputs, mut state, peer) = subscribed_window();
        let control = super::ControlListener::bind(&root.join("eon.sock")).unwrap();
        // Stands in for a change the turn's tending makes.
        rename_workspace(&mut state, "tend-1", "tended");
        let client = rename_client(&root, peer);
        serve_turn(&control, &mut state, &inputs, &root);
        let (_, held) = client.join().unwrap();
        assert_eq!(
            renames(&held),
            [Some("tended".to_owned()), Some("renamed".to_owned())],
            "{held:?}"
        );
        drop(control);
        drop(state);
    }

    fn rename_workspace(state: &mut SupervisorState, id: &str, name: &str) {
        let action = Action::Workspace(WorkspaceAction::RenameWorkspace {
            workspace: None,
            name: name.into(),
        });
        state
            .workspaces
            .as_mut()
            .unwrap()
            .dispatch(id, None, action, |_, _| Ok(Default::default()), |_| Ok(()))
            .unwrap();
    }

    fn subscribe_window(
        state: &mut SupervisorState,
        inputs: &crate::cli::Inputs,
        root: &Path,
        id: &str,
        after: Option<eon_workspace_protocol::current::Resume>,
    ) -> (
        UnixStream,
        Vec<eon_workspace_protocol::current::SubscriptionMessage>,
    ) {
        let request = owner_request(
            id.into(),
            Action::Subscribe {
                filter: Default::default(),
                after,
            },
        );
        let Dispatched::Subscribe(subscriber) = super::dispatch(
            super::Incoming::Request(request),
            state,
            inputs,
            root,
            root,
            "g1-00000000000000000000000000000001",
            None,
        ) else {
            panic!("a subscription is served");
        };
        state.end_turn(Instant::now());
        let (stream, mut peer) = UnixStream::pair().unwrap();
        state
            .subscribers
            .attach(stream, *subscriber, Instant::now());
        let messages = subscription_messages(&mut peer);
        (peer, messages)
    }

    /// A pending window with one unfiltered subscriber that has read its
    /// snapshot, and that subscriber's end of the connection.
    fn subscribed_window() -> (TempDir, crate::cli::Inputs, SupervisorState, UnixStream) {
        use eon_workspace_protocol::current::SubscriptionMessage;
        let root = TempDir::new();
        let inputs = crate::fixtures::inputs();
        let workspace = WorkspaceSet::pending(
            root.clone(),
            root.clone(),
            Some(root.clone()),
            inputs.defaults.popups.clone(),
            |_, _| Ok(Default::default()),
            |_| Ok(()),
        )
        .unwrap();
        let registry = workspace.registry().clone();
        let mut state = admission_state(&root, Some(workspace), Vec::new());
        state.registry_worker = Some(crate::session_registry::Worker::start(registry).unwrap());
        let (peer, messages) = subscribe_window(&mut state, &inputs, &root, "subscribe-1", None);
        assert!(matches!(
            messages[..],
            [SubscriptionMessage::Subscribed(_), ..]
        ));
        (root, inputs, state, peer)
    }

    /// A client that renames the shown workspace, sent before this returns so
    /// the next loop turn serves it, then reads its reply and at once what
    /// `peer` holds; no loop turn runs between.
    fn rename_client(
        root: &Path,
        mut peer: UnixStream,
    ) -> std::thread::JoinHandle<(
        super::Response,
        Vec<eon_workspace_protocol::current::SubscriptionMessage>,
    )> {
        use eon_workspace_protocol::current::{
            HEADER_BYTES, declared_message_len, decode_response, encode_request,
        };
        use std::io::Write;
        let mut stream = UnixStream::connect(root.join("eon.sock")).unwrap();
        stream
            .write_all(
                &encode_request(&owner_request(
                    "rename-1".into(),
                    Action::Workspace(WorkspaceAction::RenameWorkspace {
                        workspace: None,
                        name: "renamed".into(),
                    }),
                ))
                .unwrap(),
            )
            .unwrap();
        std::thread::spawn(move || {
            let mut reply = vec![0; HEADER_BYTES];
            stream.read_exact(&mut reply).unwrap();
            reply.resize(declared_message_len(&reply).unwrap(), 0);
            stream.read_exact(&mut reply[HEADER_BYTES..]).unwrap();
            let held = subscription_messages(&mut peer);
            (decode_response(&reply).unwrap(), held)
        })
    }

    /// Runs one supervisor loop turn as `run` does; it serves the waiting
    /// client.
    fn serve_turn(
        control: &super::ControlListener,
        state: &mut SupervisorState,
        inputs: &crate::cli::Inputs,
        root: &Path,
    ) {
        state.tend(Instant::now(), None);
        let accepted = control
            .accept(|request, peer| {
                super::dispatch(
                    request,
                    state,
                    inputs,
                    root,
                    root,
                    "g1-00000000000000000000000000000001",
                    peer,
                )
            })
            .unwrap();
        state.end_turn(Instant::now());
        assert!(!matches!(accepted, super::Accepted::None));
        if let super::Accepted::Deferred(stream) = accepted {
            if let Some(super::RegistryPending::Action {
                stream: pending, ..
            }) = &mut state.registry_pending
            {
                *pending = Some(stream);
            }
            let deadline = Instant::now() + Duration::from_secs(5);
            while state.registry_pending.is_some() {
                assert!(Instant::now() < deadline, "registry did not complete");
                state.poll_registry(inputs, root, root, "g1-00000000000000000000000000000001");
                std::thread::sleep(Duration::from_millis(1));
            }
        }
    }

    /// The names of the `workspace-renamed` events in `messages`.
    fn renames(
        messages: &[eon_workspace_protocol::current::SubscriptionMessage],
    ) -> Vec<Option<String>> {
        use eon_workspace_protocol::current::{Change, SubscriptionMessage, WorkspaceChange};
        messages
            .iter()
            .filter_map(|message| match message {
                SubscriptionMessage::Event(event) => match &event.change {
                    Change::Workspace {
                        change: WorkspaceChange::Renamed,
                        workspace,
                    } => Some(workspace.workspace.name.clone()),
                    _ => None,
                },
                _ => None,
            })
            .collect()
    }

    /// Every whole subscription message already written to `peer`.
    fn subscription_messages(
        peer: &mut UnixStream,
    ) -> Vec<eon_workspace_protocol::current::SubscriptionMessage> {
        use eon_workspace_protocol::current::{declared_message_len, decode_subscription_message};
        peer.set_nonblocking(true).unwrap();
        let mut bytes = Vec::new();
        let mut buffer = [0; 65536];
        loop {
            match peer.read(&mut buffer) {
                Ok(0) => break,
                Ok(read) => bytes.extend_from_slice(&buffer[..read]),
                Err(error) if error.kind() == std::io::ErrorKind::WouldBlock => break,
                Err(error) => panic!("{error}"),
            }
        }
        peer.set_nonblocking(false).unwrap();
        let mut messages = Vec::new();
        let mut rest = &bytes[..];
        while !rest.is_empty() {
            let length = declared_message_len(rest).unwrap();
            messages.push(decode_subscription_message(&rest[..length]).unwrap());
            rest = &rest[length..];
        }
        messages
    }

    /// EON-C39: attention the poller applies in a loop turn reaches
    /// subscribers in that turn, as a real Orbit terminal reports it.
    #[cfg(target_os = "linux")]
    #[test]
    fn attention_reaches_subscribers_in_the_loop_turn_that_polls_it() {
        use eon_workspace_protocol::current::{AttentionState, Change, SubscriptionMessage};
        let root = TempDir::new();
        let inputs = crate::fixtures::inputs();
        let session = leased_orbit(
            &root,
            "sleep 0.5; printf '\\033]7501;state=working:app=claude-code\\007'; sleep 1; \
             printf '\\033]7501;state=done:app=claude-code\\007'; exec sleep 30",
        );
        let workspace = WorkspaceSet::with_recovered_sessions(
            root.clone(),
            root.clone(),
            None,
            vec![(
                1,
                super::workspace::Session {
                    id: session.id.clone(),
                    endpoint: session.endpoint.clone(),
                },
            )],
            inputs.defaults.popups.clone(),
        )
        .unwrap();
        let mut state = admission_state(&root, Some(workspace), vec![session]);
        state.attention = Some(crate::attention::Attention::new(true));
        let Dispatched::Subscribe(subscriber) = super::dispatch(
            super::Incoming::Request(owner_request(
                "subscribe-1".into(),
                Action::Subscribe {
                    filter: eon_workspace_protocol::current::Filter {
                        kinds: vec![eon_workspace_protocol::current::EventKind::Attention],
                        ..Default::default()
                    },
                    after: None,
                },
            )),
            &mut state,
            &inputs,
            &root,
            &root,
            "g1-00000000000000000000000000000001",
            None,
        ) else {
            panic!("a subscription is served");
        };
        let (stream, mut peer) = UnixStream::pair().unwrap();
        state
            .subscribers
            .attach(stream, *subscriber, Instant::now());
        subscription_messages(&mut peer);

        // After every turn, the subscriber has read what Inspect shows.
        let deadline = Instant::now() + Duration::from_secs(20);
        let mut read = None;
        loop {
            state.tend(Instant::now(), None);
            state.end_turn(Instant::now());
            for message in subscription_messages(&mut peer) {
                if let SubscriptionMessage::Event(event) = message
                    && let Change::Attention { attention, .. } = event.change
                {
                    read = attention.map(|attention| attention.state);
                }
            }
            let shown = state
                .workspace_snapshot_in(None)
                .unwrap()
                .tabs
                .iter()
                .flat_map(|tab| tab.panes())
                .find_map(|pane| pane.attention.as_ref().map(|attention| attention.state));
            assert_eq!(read, shown, "Inspect shows what the turn did not send");
            if shown == Some(AttentionState::Finished) {
                break;
            }
            assert!(Instant::now() < deadline, "no finish within 20 s");
            std::thread::sleep(Duration::from_millis(25));
        }
        stop_generation_sessions(&mut state, &root, LaunchMode::Workspace).unwrap();
        drop(state);
    }

    struct FinishingWindow {
        state: SupervisorState,
        root: PathBuf,
    }

    impl std::ops::Deref for FinishingWindow {
        type Target = SupervisorState;

        fn deref(&self) -> &Self::Target {
            &self.state
        }
    }

    impl std::ops::DerefMut for FinishingWindow {
        fn deref_mut(&mut self) -> &mut Self::Target {
            &mut self.state
        }
    }

    impl Drop for FinishingWindow {
        fn drop(&mut self) {
            drop(self.state.venus.take());
            if let Err(error) =
                sessions::stop_managed_sessions(&mut self.state.sessions, SESSION_CLEANUP_TIMEOUT)
            {
                eprintln!("fixture cleanup {}: {error}", self.root.display());
            }
            if let Err(error) = fs::remove_dir_all(&self.root) {
                eprintln!("fixture directory cleanup {}: {error}", self.root.display());
            }
        }
    }

    /// A full-Eon window whose agent reports a finish for each FIFO pulse.
    #[cfg(target_os = "linux")]
    fn finishing_window(root: &Path) -> (FinishingWindow, PathBuf) {
        let defaults = crate::fixtures::inputs().defaults;
        let catalog = crate::managed_environment::ParsedConfig::read(root)
            .unwrap()
            .popup_catalog(&defaults)
            .unwrap();
        let mut state = admission_state(root, None, Vec::new());
        state.attention = Some(crate::attention::Attention::new(true));
        let mut fixture = FinishingWindow {
            state,
            root: root.to_path_buf(),
        };
        let gate = root.join("gate");
        let ready = root.join("agent.ready");
        assert!(
            Command::new("mkfifo")
                .arg(&gate)
                .status()
                .unwrap()
                .success()
        );
        // Retain a writer so a pulse's close cannot make the next read end the agent.
        fixture
            .state
            .sessions
            .push(sessions::tests::leased_orbit_with_program(
                root,
                &format!(
                    "set -eu; exec 3<> '{}'; : > '{}'; \
                 while read -r _ <&3; do \
                 printf '\\033]7501;state=working:app=claude-code\\007'; \
                 printf '\\033]7501;state=done:app=claude-code\\007'; done",
                    gate.display(),
                    ready.display()
                ),
                Path::new(&std::env::var_os("ORBIT_BIN").unwrap()),
            ));
        // Orbit Ready precedes the agent opening its FIFO; wait for that open before pulses.
        let deadline = Instant::now() + SESSION_CLEANUP_TIMEOUT;
        while !ready.exists() {
            assert!(
                Instant::now() < deadline,
                "fixture agent did not open {}: {}",
                gate.display(),
                sessions::tests::lease_diagnostics(&fixture.state.sessions[0])
            );
            std::thread::sleep(Duration::from_millis(10));
        }
        let session = &fixture.state.sessions[0];
        fixture.state.workspaces = Some(
            WorkspaceSet::with_recovered_sessions(
                root.to_path_buf(),
                root.to_path_buf(),
                Some(root.to_path_buf()),
                vec![(
                    1,
                    Session {
                        id: session.id.clone(),
                        endpoint: session.endpoint.clone(),
                    },
                )],
                catalog,
            )
            .unwrap(),
        );
        (fixture, gate)
    }

    /// Attaches a Venus whose native focus reports are what the returned
    /// peer writes. Its process runs until the returned control end closes.
    fn attach_reporting_venus(state: &mut SupervisorState) -> (UnixStream, UnixStream) {
        let mut command = Command::new("/bin/sh");
        command.args(["-c", "exec cat >/dev/null"]);
        let mut venus = super::PresentationProcess::start(
            command,
            false,
            None,
            super::PRESENTATION_ADMISSION_TIMEOUT,
            &mut [],
            &state.log,
        )
        .unwrap();
        let (control, peer) = UnixStream::pair().unwrap();
        let original = std::mem::replace(&mut venus.control, control);
        state.venus = Some(venus);
        (peer, original)
    }

    #[test]
    fn oversized_configuration_refuses_startup_and_preserves_the_running_window() {
        let (root, inputs, mut state, _subscriber) = subscribed_window();
        let path = root.join("config.toml");
        let target = root.join("venus");
        script(&target, ADMITTED_VENUS);
        let (_focus, control) = attach_reporting_venus(&mut state);
        let reload = |state: &mut SupervisorState| {
            state.venus.as_mut().unwrap().focus.focused = Some(true);
            super::reload_presentation(state, &inputs, &root, &root, &target)
        };
        fs::write(&path, "[session]\nnumber_keys = false\n").unwrap();
        reload(&mut state).unwrap();
        drop(control);
        let accepted = state.venus.as_ref().unwrap();
        let pid = accepted.child.id();
        let arguments = accepted.arguments.clone();
        let keys_off = ["--number-keys", "false"];
        assert!(arguments.windows(2).any(|pair| pair == keys_off));

        fs::write(&path, "#".repeat(1024 * 1024 + 1)).unwrap();
        let refusal = reload(&mut state).unwrap_err();
        assert_eq!(refusal.code, "reload-refused");
        let current = state.venus.as_mut().unwrap();
        assert_eq!(current.child.id(), pid);
        assert!(current.child.try_wait().unwrap().is_none());
        assert_eq!(current.arguments, arguments);

        let Err(error) = super::WindowSettings::read(
            root.clone(),
            LaunchMode::Workspace,
            &inputs,
            &super::LaunchOptions::default(),
            None,
        ) else {
            panic!("oversized configuration allowed startup");
        };
        assert!(error.contains(&path.display().to_string()), "{error}");
        assert!(error.contains("1 MiB"), "{error}");
        assert_eq!(refusal.detail, error);
    }

    #[cfg(target_os = "linux")]
    fn reload_venus(root: &Path, name: &str) -> PathBuf {
        let path = root.join(name);
        script(
            &path,
            &format!("#!/bin/sh\n{}\nexec cat >/dev/null\n", ready_focus()),
        );
        path
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn reload_same_build_rereads_config_and_rolls_back_to_accepted_arguments() {
        use eon_workspace_protocol::current::InputLock;

        if std::env::var_os("EON_TEST_RELOAD_FONTS").is_none() {
            let name = "supervisor::tests::reload_same_build_rereads_config_and_rolls_back_to_accepted_arguments";
            let out = Command::new(std::env::current_exe().unwrap())
                .args(["--exact", name, "--nocapture"])
                .env("EON_TEST_RELOAD_FONTS", "1")
                .env("EON_VENUS_UI_FONT_DEFAULT", "Inherited")
                .env("EON_VENUS_UI_FONT_FAMILY", " Font")
                .output()
                .unwrap();
            let stdout = String::from_utf8_lossy(&out.stdout);
            assert!(
                out.status.success() && stdout.contains("1 passed"),
                "{out:?}"
            );
            return;
        }

        let mut recovered = Vec::new();
        let mut expected = Vec::new();
        for (reject_connected, fallback, custom) in [
            (false, false, false),
            (true, false, true),
            (true, false, false),
            (true, true, true),
            (true, true, false),
        ] {
            let override_font = "[terminal]\nui_font_family = 'DejaVu Sans'\n";
            let accepted = if custom { override_font } else { "" };
            let candidate = if custom { "" } else { override_font };
            let root = temporary_directory();
            let config = root.join("config.toml");
            fs::write(
                &config,
                "[keys]\ninput_lock = 'Alt+Shift+P'\nrelease = ['Alt+W']\n",
            )
            .unwrap();
            let (mut fixture, _gate) = finishing_window(&root);
            fixture
                .state
                .workspaces
                .as_mut()
                .unwrap()
                .apply_action(
                    "lock-before-reload",
                    None,
                    Action::InputLock(InputLock::Lock),
                    None,
                    |_, _| panic!("input lock never prepares a popup"),
                    |_| panic!("input lock never operates a terminal"),
                )
                .unwrap();
            let mut inputs = crate::fixtures::inputs();
            inputs.venus = root.join("venus");
            script(
                &inputs.venus,
                &format!(
                    "#!/bin/sh\nprintf '%s\\n' \"$@\" >\"$0.$$.args\"\n\
                 printf '%s\\n' \"$EON_VENUS_UI_FONT_DEFAULT\" \"${{EON_VENUS_UI_FONT_FAMILY-unset}}\" >\"$0.$$.fonts\"\n\
                 if [ -e \"$0.reject-connected\" ]; then\n\
                   for arg; do [ \"$arg\" != connected ] || exit 9; done\n\
                 fi\n{}\nexec cat >/dev/null\n",
                    ready_focus()
                ),
            );
            let backend = root.join("codexbar");
            script(&backend, "printf broken");
            let initial_widgets: &[&str] = if reject_connected {
                &["codex_quota_5h"]
            } else {
                &[]
            };
            let initial_widgets = initial_widgets
                .iter()
                .map(|name| (*name).into())
                .collect::<Vec<_>>();
            fixture.state.quotas = Some(super::quota::Quotas::start(&backend, &initial_widgets));
            let quota_failure = |state: &SupervisorState| {
                let mut snapshot = state.workspaces.as_ref().unwrap().snapshot();
                state.quotas.as_ref().unwrap().apply(&mut snapshot);
                snapshot.codex_quota_failure
            };
            let wait_for_quota = |state: &SupervisorState| {
                let deadline = Instant::now() + Duration::from_secs(5);
                while quota_failure(state).is_none() {
                    assert!(Instant::now() < deadline, "quota provider did not start");
                    std::thread::sleep(Duration::from_millis(5));
                }
            };
            if reject_connected {
                wait_for_quota(&fixture.state);
            }
            fs::write(
                &config,
                format!("{accepted}[panels]\nheading = 'notch'\n[bar]\nwidgets = {initial_widgets:?}\n[keys]\nrelease = ['Alt+G']\n"),
            )
            .unwrap();
            let parsed = crate::managed_environment::ParsedConfig::read(&root).unwrap();
            parsed.warn(Some(&fixture.state.log));
            let terminal = parsed.terminal_presentation(&inputs.defaults).unwrap();
            let command = venus_command(
                &inputs,
                &inputs.venus,
                &root,
                &root.join("eon.sock"),
                LaunchMode::Workspace,
                &terminal,
                &window_bar(LaunchMode::Workspace, &parsed, &inputs).unwrap(),
                &fixture.state.application_id,
                fixture.state.decorations,
                true,
                true,
                true,
            );
            fixture.state.venus = Some(
                super::PresentationProcess::start(
                    command,
                    true,
                    fixture.state.workspace_snapshot(),
                    super::PRESENTATION_ADMISSION_TIMEOUT,
                    &mut fixture.state.sessions,
                    &fixture.state.log,
                )
                .unwrap(),
            );
            let arguments =
                |pid| fs::read_to_string(root.join(format!("venus.{pid}.args"))).unwrap();
            let old_pid = fixture.state.venus.as_ref().unwrap().child.id();
            let accepted_arguments = arguments(old_pid);
            let fonts = |pid| fs::read_to_string(root.join(format!("venus.{pid}.fonts"))).unwrap();
            let family = if custom { "DejaVu Sans" } else { "unset" };
            assert_eq!(fonts(old_pid), format!("Fixture UI Sans\n{family}\n"));
            if fallback {
                fixture.state.venus.as_mut().unwrap().executable = root.join("missing-venus");
            }
            assert!(accepted_arguments.contains("--panel-heading\nnotch\n"));
            let layout = fixture.state.workspaces.as_ref().unwrap().snapshot();
            assert!(
                layout
                    .released_shortcuts
                    .includes(eon_workspace_protocol::shortcuts::Action::ClosePane)
            );
            assert!(layout.input_locked);
            assert_eq!(layout.input_lock.key, "KeyP");
            let run = fixture.state.sessions[0].run_id().to_owned();
            let host = orbit_pid(&fixture.state.sessions[0]);
            if reject_connected {
                fs::write(root.join("venus.reject-connected"), "").unwrap();
            }
            let widgets: &[&str] = if reject_connected {
                &[]
            } else {
                &["codex_quota_5h"]
            };
            fs::write(
                &config,
                format!(
                    "{candidate}[panels]\nheading = 'connected'\n[bar]\nwidgets = {widgets:?}\n"
                ),
            )
            .unwrap();
            let result = super::reload_presentation(
                &mut fixture.state,
                &inputs,
                &root,
                &root,
                &inputs.venus,
            );
            if reject_connected {
                assert_eq!(result.unwrap_err().code, "reload-presentation-failed");
            } else {
                result.unwrap();
            }
            let reloaded = fixture.state.venus.as_ref().unwrap();
            let new_pid = reloaded.child.id();
            assert_ne!(new_pid, old_pid);
            assert_eq!(reloaded.executable, inputs.venus);
            let workspace = fixture.state.workspace_snapshot().unwrap();
            assert_eq!(workspace.released_shortcuts, layout.released_shortcuts);
            assert_eq!(workspace.input_lock, layout.input_lock);
            assert!(workspace.input_locked);
            if reject_connected {
                assert_eq!(arguments(new_pid), accepted_arguments);
                recovered.push((fallback, fonts(new_pid)));
                expected.push((fallback, fonts(old_pid)));
            } else {
                assert!(arguments(new_pid).contains("--panel-heading\nconnected\n"));
            }
            wait_for_quota(&fixture.state);
            let attempts: Vec<_> = fs::read_dir(&root)
                .unwrap()
                .map(|entry| entry.unwrap().path())
                .filter(|path| {
                    path.extension()
                        .is_some_and(|extension| extension == "args")
                })
                .map(|path| fs::read_to_string(path).unwrap())
                .collect();
            assert_eq!(attempts.len(), if reject_connected { 3 } else { 2 });
            assert!(
                attempts
                    .iter()
                    .any(|args| args.contains("--panel-heading\nconnected\n"))
            );
            for invalid in [
                "broken = [",
                "[panels]\nheading = 'invalid'",
                "[shell]\ncommand = []",
            ] {
                fs::write(&config, invalid).unwrap();
                let error = super::reload_presentation(
                    &mut fixture.state,
                    &inputs,
                    &root,
                    &root,
                    &inputs.venus,
                )
                .unwrap_err();
                assert_eq!(error.code, "reload-refused", "{invalid}: {error:?}");
                assert!(error.detail.contains(config.to_str().unwrap()), "{error:?}");
                assert_eq!(fixture.state.venus.as_ref().unwrap().child.id(), new_pid);
                assert!(quota_failure(&fixture.state).is_some());
            }
            if !reject_connected {
                fs::write(
                    &config,
                    "[panels]\nheading = 'connected'\n[bar]\nwidgets = []\n",
                )
                .unwrap();
                super::reload_presentation(
                    &mut fixture.state,
                    &inputs,
                    &root,
                    &root,
                    &inputs.venus,
                )
                .unwrap();
                assert!(quota_failure(&fixture.state).is_none());
            }
            assert_eq!(fixture.state.sessions[0].run_id(), run);
            assert_eq!(orbit_pid(&fixture.state.sessions[0]), host);
            assert_eq!(
                fixture.state.workspaces.as_ref().unwrap().snapshot(),
                layout
            );
        }
        assert_eq!(recovered, expected);
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn reload_keeps_terminals_and_layout_and_restores_the_accepted_venus() {
        use std::io::Write;
        let root = temporary_directory();
        let (mut fixture, _gate) = finishing_window(&root);
        fs::write(root.join("config.toml"), "[terminal]\nfont_size = 16\n").unwrap();
        let mut inputs = crate::fixtures::inputs();
        inputs.venus = reload_venus(&root, "venus-a");
        let newer = reload_venus(&root, "venus-b");
        let (mut focus, control) = attach_reporting_venus(&mut fixture.state);
        fixture.state.venus.as_mut().unwrap().executable = inputs.venus.clone();
        focus.write_all(&focus_frame(true)).unwrap();
        let (notices, _events, notice) = Notices::record_events();
        fixture.state.notices = notices;
        let mut expected = fixture.state.notice_window().unwrap();
        expected.unclean = true;
        let before = fixture.state.workspaces.as_ref().unwrap().snapshot();
        let run = fixture.state.sessions[0].run_id().to_owned();
        let host_pid = orbit_pid(&fixture.state.sessions[0]);
        let old_pid = fixture.state.venus.as_ref().unwrap().child.id();
        super::reload_presentation(&mut fixture.state, &inputs, &root, &root, &newer).unwrap();
        drop(control);
        assert_eq!(fixture.state.venus.as_ref().unwrap().executable, newer);
        assert_ne!(fixture.state.venus.as_ref().unwrap().child.id(), old_pid);
        assert_eq!(fixture.state.sessions[0].run_id(), run);
        assert_eq!(
            fixture.state.workspaces.as_ref().unwrap().snapshot(),
            before
        );
        let accepted_pid = fixture.state.venus.as_ref().unwrap().child.id();
        super::reload_presentation(&mut fixture.state, &inputs, &root, &root, &newer).unwrap();
        assert_ne!(
            fixture.state.venus.as_ref().unwrap().child.id(),
            accepted_pid
        );
        drop(fixture.state.venus.take());
        let (response, ended) = super::dispatch_control_request(
            owner_request(
                "reattach-after-reload".into(),
                Action::Workspace(WorkspaceAction::Present { workspace: true }),
            ),
            &mut fixture.state,
            &inputs,
            &root,
            &root,
            "g1-00000000000000000000000000000001",
        );
        assert!(!ended);
        assert!(
            matches!(response, super::ControlResponse::Lifecycle(eon_workspace_protocol::current::LifecycleResponse::Runtime(info)) if info.venus.as_deref() == newer.to_str())
        );
        assert_eq!(notice(), Some(NoticeCommand::Close));
        let failed = super::reload_presentation(
            &mut fixture.state,
            &inputs,
            &root,
            &root,
            &root.join("absent"),
        )
        .unwrap_err();
        assert_eq!(failed.code, "reload-presentation-failed");
        assert_eq!(fixture.state.venus_path.as_ref(), Some(&newer));
        assert_eq!(fixture.state.sessions[0].run_id(), run);
        assert_eq!(
            fixture.state.workspaces.as_ref().unwrap().snapshot(),
            before
        );
        // An unavailable last accepted artifact falls back to this supervisor's own Venus.
        fs::remove_file(&newer).unwrap();
        let failed = super::reload_presentation(
            &mut fixture.state,
            &inputs,
            &root,
            &root,
            &root.join("absent"),
        )
        .unwrap_err();
        assert_eq!(failed.code, "reload-presentation-failed");
        assert_eq!(fixture.state.venus_path.as_ref(), Some(&inputs.venus));
        assert_eq!(notice(), None);
        fs::remove_file(&inputs.venus).unwrap();
        let failed = super::reload_presentation(
            &mut fixture.state,
            &inputs,
            &root,
            &root,
            &root.join("absent"),
        )
        .unwrap_err();
        assert_eq!(failed.code, "reload-rollback-failed");
        assert_eq!(notice(), Some(NoticeCommand::Show(expected)));
        assert_eq!(notice(), None);
        assert!(fixture.state.venus.is_none());
        assert_eq!(fixture.state.sessions[0].run_id(), run);
        assert_eq!(orbit_pid(&fixture.state.sessions[0]), host_pid);
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn reload_refuses_unknown_or_unfocused_and_keeps_pending_pickers() {
        use std::io::Write;
        let (root, inputs, mut state, _subscriber) = subscribed_window();
        let (notices, shown) = crate::notification::Notices::record_shows();
        state.notices = notices;
        let mut attention = crate::attention::Attention::new(true);
        attention.handled(&Action::SetSidebar { open: false }, None, &[], false, false);
        state.attention = Some(attention);
        let (mut focus, control) = attach_reporting_venus(&mut state);
        let target = reload_venus(&root, "venus-b");
        let before = state.workspaces.as_ref().unwrap().snapshot();
        assert!(before.tabs[0].pending);
        let original = state.venus.as_ref().unwrap().child.id();
        for report in [None, Some(focus_frame(false))] {
            if let Some(report) = report {
                focus.write_all(&report).unwrap();
            }
            assert_eq!(
                super::reload_presentation(&mut state, &inputs, &root, &root, &target)
                    .unwrap_err()
                    .code,
                "reload-refused"
            );
            assert_eq!(state.venus.as_ref().unwrap().child.id(), original);
        }
        focus.write_all(&focus_frame(true)).unwrap();
        super::reload_presentation(&mut state, &inputs, &root, &root, &target).unwrap();
        drop(control);
        assert_eq!(state.workspaces.as_ref().unwrap().snapshot(), before);
        assert_eq!(
            state.attention.as_ref().unwrap().sidebar(),
            eon_workspace_protocol::current::Sidebar::Closed
        );
        assert!(shown().is_none());
        drop(state);
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn reload_crash_or_failed_reattach_returns_to_the_own_build() {
        use eon_workspace_protocol::current::LifecycleResponse;
        use std::{io::Write, os::unix::fs::OpenOptionsExt, thread};
        for outcome in [9, 0] {
            let root = temporary_directory();
            let (mut fixture, _agent_gate) = finishing_window(&root);
            let widgets = |items: &str| {
                let config = format!("[terminal]\nfont_size = 16\n[bar]\nwidgets = [{items}]\n");
                fs::write(root.join("config.toml"), config).unwrap();
            };
            widgets("'codex_quota_5h'");
            if outcome == 0 {
                let backend = root.join("codexbar");
                let provider = r#"#!/bin/sh
printf '[{"provider":"codex","source":"codex-cli","usage":{"updatedAt":"%s",
"primary":{"usedPercent":23,"windowMinutes":300}}}]' "$(date -u +%FT%TZ)""#;
                script(&backend, provider);
                fixture.state.quotas = Some(super::quota::Quotas::without_store(&backend));
            }
            let mut inputs = crate::fixtures::inputs();
            inputs.venus = reload_venus(&root, "own-venus");
            let command = venus_command(
                &inputs,
                &inputs.venus,
                &root,
                &root.join("eon.sock"),
                super::LaunchMode::Workspace,
                &inputs.defaults.terminal,
                &inputs.defaults.bar(),
                "eon",
                false,
                true,
                true,
                true,
            );
            fixture.state.venus = Some(
                super::PresentationProcess::start(
                    command,
                    true,
                    fixture.state.workspace_snapshot(),
                    super::PRESENTATION_ADMISSION_TIMEOUT,
                    &mut fixture.state.sessions,
                    &fixture.state.log,
                )
                .unwrap(),
            );
            let gate = root.join("venus-exit");
            assert!(
                Command::new("mkfifo")
                    .arg(&gate)
                    .status()
                    .unwrap()
                    .success()
            );
            let failed = root.join("fail-admission");
            let newer = root.join("newer-venus");
            script(
                &newer,
                &format!(
                    "#!/bin/sh\n[ ! -e '{}' ] || exit 7\n{}\nread -r _ <'{}'\nexit {outcome}\n",
                    failed.display(),
                    ready_focus(),
                    gate.display()
                ),
            );
            let layout = fixture.state.workspaces.as_ref().unwrap().snapshot();
            let run = fixture.state.sessions[0].run_id().to_owned();
            let host = orbit_pid(&fixture.state.sessions[0]);
            super::reload_presentation(&mut fixture.state, &inputs, &root, &root, &newer).unwrap();
            assert_eq!(fixture.state.venus_path.as_ref(), Some(&newer));
            let mut accepted = layout.clone();
            if let Some(quotas) = &fixture.state.quotas {
                let deadline = Instant::now() + Duration::from_secs(5);
                while !matches!(&accepted.codex_quota, Some(q) if q.windows[0].remaining_percent == 77)
                {
                    assert!(Instant::now() < deadline, "missing Codex reading");
                    thread::yield_now();
                    quotas.apply(&mut accepted);
                }
            }
            let unchanged = |state: &SupervisorState| {
                let quotas = state.quotas.as_ref().unwrap();
                assert_eq!(quotas.polled(), ["codex"]);
                let mut snapshot = state.workspaces.as_ref().unwrap().snapshot();
                quotas.apply(&mut snapshot);
                assert_eq!(snapshot, accepted);
                assert_eq!(state.sessions[0].run_id(), run);
                assert_eq!(orbit_pid(&state.sessions[0]), host);
            };
            if outcome == 0 {
                widgets("'claude_quota_5h', 'claude_quota_5h'");
                let pid = fixture.state.venus.as_ref().unwrap().child.id();
                let error =
                    super::reload_presentation(&mut fixture.state, &inputs, &root, &root, &newer)
                        .unwrap_err();
                assert!(error.detail.contains("bar.widgets repeats"));
                assert_eq!(fixture.state.venus.as_ref().unwrap().child.id(), pid);
                unchanged(&fixture.state);
            }
            let deadline = Instant::now() + Duration::from_secs(5);
            loop {
                match fs::OpenOptions::new()
                    .write(true)
                    .custom_flags(libc::O_NONBLOCK)
                    .open(&gate)
                {
                    Ok(mut writer) => {
                        writer.write_all(b"exit\n").unwrap();
                        break;
                    }
                    Err(error) if error.raw_os_error() == Some(libc::ENXIO) => {
                        assert!(
                            Instant::now() < deadline,
                            "Venus did not reach its exit gate"
                        );
                        thread::sleep(Duration::from_millis(5));
                    }
                    Err(error) => panic!("cannot release Venus: {error}"),
                }
            }
            while fixture
                .state
                .venus
                .as_mut()
                .unwrap()
                .exited()
                .unwrap()
                .is_none()
            {
                assert!(Instant::now() < deadline, "Venus did not exit");
                thread::sleep(Duration::from_millis(5));
            }
            assert!(super::reap_presentation(&mut fixture.state, &inputs, &root).unwrap());
            let present = |state: &mut SupervisorState| {
                super::dispatch_control_request(
                    owner_request(
                        super::request_id(),
                        Action::Workspace(WorkspaceAction::Present { workspace: true }),
                    ),
                    state,
                    &inputs,
                    &root,
                    &root,
                    "g1-00000000000000000000000000000001",
                )
            };
            if outcome == 0 {
                assert_eq!(
                    fixture.state.venus_path.as_ref(),
                    Some(&newer),
                    "clean detach keeps the accepted build"
                );
                let (response, ended) = present(&mut fixture.state);
                assert!(!ended && fixture.state.venus.is_none());
                assert!(matches!(response, super::ControlResponse::Lifecycle(
                    LifecycleResponse::Failure(e)) if e.detail.contains("bar.widgets repeats")));
                assert_eq!(fixture.state.venus_path.as_ref(), Some(&newer));
                unchanged(&fixture.state);
                widgets("'claude_quota_5h'");
                fs::write(&failed, "fail").unwrap();
                let (response, ended) = present(&mut fixture.state);
                assert!(!ended);
                assert!(matches!(
                    response,
                    super::ControlResponse::Lifecycle(LifecycleResponse::Failure(_))
                ));
                unchanged(&fixture.state);
            }
            assert!(
                fixture.state.venus_path.is_none(),
                "failed presentation must not pin a broken reload target"
            );
            let (response, ended) = present(&mut fixture.state);
            assert!(!ended);
            assert!(
                matches!(response, super::ControlResponse::Lifecycle(LifecycleResponse::Runtime(info)) if info.venus.as_deref() == inputs.venus.to_str())
            );
            if let Some(quotas) = &fixture.state.quotas {
                assert_eq!(quotas.polled(), ["claude"]);
                quotas.apply(&mut accepted);
                assert!(accepted.codex_quota.is_none());
            }
            assert_eq!(fixture.state.sessions[0].run_id(), run);
            assert_eq!(orbit_pid(&fixture.state.sessions[0]), host);
            assert_eq!(
                fixture.state.workspaces.as_ref().unwrap().snapshot(),
                layout
            );
        }
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn reload_attachment_process() {
        use orbit_protocol::session::{self as orbs, ClientMessage, ServerMessage};
        use std::io::{Read, Write};
        use std::thread;
        let Some(endpoint) = std::env::var_os("EON_RELOAD_ATTACH_ENDPOINT") else {
            return;
        };
        let result = std::env::var_os("EON_RELOAD_ATTACH_RESULT").unwrap();
        let mut startup = vec![0; eon_workspace_protocol::current::HEADER_BYTES];
        std::io::stdin().read_exact(&mut startup).unwrap();
        let length = eon_workspace_protocol::current::declared_message_len(&startup).unwrap();
        startup.resize(length, 0);
        std::io::stdin()
            .read_exact(&mut startup[eon_workspace_protocol::current::HEADER_BYTES..])
            .unwrap();
        assert!(matches!(
            eon_workspace_protocol::current::decode_response(&startup).unwrap(),
            eon_workspace_protocol::current::Response::Snapshot(_)
        ));
        let read = |stream: &mut UnixStream| {
            let mut bytes = vec![0; orbs::HEADER_BYTES];
            stream.read_exact(&mut bytes).unwrap();
            let length = orbs::server_message_len(&bytes).unwrap().unwrap();
            bytes.resize(length, 0);
            stream.read_exact(&mut bytes[orbs::HEADER_BYTES..]).unwrap();
            orbs::decode_server_message(&bytes).unwrap()
        };
        let deadline = Instant::now() + Duration::from_secs(5);
        let mut stream = loop {
            assert!(
                Instant::now() < deadline,
                "rollback Venus was never admitted"
            );
            let mut stream = UnixStream::connect(&endpoint).unwrap();
            stream
                .set_read_timeout(Some(Duration::from_secs(5)))
                .unwrap();
            stream
                .write_all(&orbs::encode_client_message(&ClientMessage::Hello).unwrap())
                .unwrap();
            match read(&mut stream) {
                ServerMessage::Attached => break stream,
                ServerMessage::Busy => thread::sleep(Duration::from_millis(5)),
                answer => panic!("unexpected attachment answer: {answer:?}"),
            }
        };
        let marker = format!("reload-{}", std::process::id());
        stream
            .write_all(
                &orbs::encode_client_message(&ClientMessage::Paste(marker.as_bytes().to_vec()))
                    .unwrap(),
            )
            .unwrap();
        loop {
            if let ServerMessage::Frame(frame) = read(&mut stream)
                && frame.rows.iter().any(|row| {
                    row.cells
                        .iter()
                        .map(|cell| cell.text.as_str())
                        .collect::<String>()
                        .contains(&marker)
                })
            {
                break;
            }
            assert!(
                Instant::now() < deadline,
                "rollback input never reached the PTY"
            );
        }
        fs::write(result, std::process::id().to_string()).unwrap();
        std::io::copy(&mut std::io::stdin(), &mut std::io::sink()).unwrap();
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn reload_rolls_back_spawned_candidates_that_fail_admission() {
        use std::io::Write;
        use std::{os::unix::fs::OpenOptionsExt, thread};
        let root = temporary_directory();
        let (mut fixture, _gate) = finishing_window(&root);
        let mut inputs = crate::fixtures::inputs();
        let attached = root.join("attached");
        let executable = std::env::current_exe().unwrap();
        inputs.venus = root.join("attaching-venus");
        script(
            &inputs.venus,
            &format!(
                "#!/bin/sh\n{}\nEON_RELOAD_ATTACH_ENDPOINT='{}' EON_RELOAD_ATTACH_RESULT='{}' exec '{}' --exact supervisor::tests::reload_attachment_process --nocapture >/dev/null\n",
                ready_focus(),
                fixture.state.sessions[0].endpoint.display(),
                attached.display(),
                executable.display()
            ),
        );
        let command = venus_command(
            &inputs,
            &inputs.venus,
            &root,
            &root.join("eon.sock"),
            super::LaunchMode::Workspace,
            &inputs.defaults.terminal,
            &inputs.defaults.bar(),
            "eon",
            false,
            true,
            true,
            true,
        );
        fixture.state.venus = Some(
            super::PresentationProcess::start(
                command,
                true,
                fixture.state.workspace_snapshot(),
                super::PRESENTATION_ADMISSION_TIMEOUT,
                &mut fixture.state.sessions,
                &fixture.state.log,
            )
            .unwrap(),
        );
        let wait_for_attachment = |pid: u32| {
            wait_until(
                &format!("Venus {pid} did not attach and echo input"),
                Duration::from_secs(5),
                || fs::read_to_string(&attached).ok().as_deref() == Some(&pid.to_string()),
            )
        };
        wait_for_attachment(fixture.state.venus.as_ref().unwrap().child.id());
        let layout = fixture.state.workspaces.as_ref().unwrap().snapshot();
        let run = fixture.state.sessions[0].run_id().to_owned();
        let host = orbit_pid(&fixture.state.sessions[0]);
        for (name, failure) in [
            ("exit", "exit 9"),
            ("malformed", "printf notready; exec cat >/dev/null"),
        ] {
            let gate = root.join(format!("{name}-gate"));
            assert!(
                Command::new("mkfifo")
                    .arg(&gate)
                    .status()
                    .unwrap()
                    .success()
            );
            let started = root.join(format!("{name}-pid"));
            let candidate = root.join(name);
            script(
                &candidate,
                &format!(
                    "#!/bin/sh\nprintf '%s' \"$$\" >'{}'\nread -r _ <'{}'\n{failure}\n",
                    started.display(),
                    gate.display()
                ),
            );
            let old_pid = fixture.state.venus.as_ref().unwrap().child.id();
            fs::remove_file(&attached).unwrap();
            let release = thread::spawn(move || {
                let deadline = Instant::now() + Duration::from_secs(5);
                let pid = loop {
                    if let Some(pid) = fs::read_to_string(&started)
                        .ok()
                        .and_then(|value| value.parse::<u32>().ok())
                    {
                        break pid;
                    }
                    assert!(Instant::now() < deadline, "candidate did not spawn");
                    thread::sleep(Duration::from_millis(5));
                };
                assert!(crate::platform::process(old_pid).unwrap().is_none());
                loop {
                    match fs::OpenOptions::new()
                        .write(true)
                        .custom_flags(libc::O_NONBLOCK)
                        .open(&gate)
                    {
                        Ok(mut writer) => {
                            writer.write_all(b"fail\n").unwrap();
                            break;
                        }
                        Err(error) if error.raw_os_error() == Some(libc::ENXIO) => {
                            assert!(
                                Instant::now() < deadline,
                                "candidate never waited at admission"
                            );
                            thread::sleep(Duration::from_millis(5));
                        }
                        Err(error) => panic!("cannot release admission gate: {error}"),
                    }
                }
                pid
            });
            let error =
                super::reload_presentation(&mut fixture.state, &inputs, &root, &root, &candidate)
                    .unwrap_err();
            let candidate_pid = release.join().unwrap();
            assert_eq!(error.code, "reload-presentation-failed");
            assert!(crate::platform::process(candidate_pid).unwrap().is_none());
            let restored = fixture.state.venus.as_ref().unwrap();
            assert_ne!(restored.child.id(), old_pid);
            assert_eq!(restored.executable, inputs.venus);
            wait_for_attachment(restored.child.id());
            assert_eq!(fixture.state.sessions[0].run_id(), run);
            assert_eq!(orbit_pid(&fixture.state.sessions[0]), host);
            assert_eq!(
                fixture.state.workspaces.as_ref().unwrap().snapshot(),
                layout
            );
        }
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn reload_refuses_a_backlog_or_partial_native_focus_report() {
        use std::io::Write;
        let (root, inputs, mut state, _subscriber) = subscribed_window();
        let (mut focus, control) = attach_reporting_venus(&mut state);
        let target = reload_venus(&root, "venus-b");
        let original = state.venus.as_ref().unwrap().child.id();
        let before = state.workspaces.as_ref().unwrap().snapshot();
        // Both old checks would stop on focus:1, leaving the final loss unread.
        focus
            .write_all(&[focus_frame(false), focus_frame(true)].concat().repeat(100))
            .unwrap();
        focus.write_all(&focus_frame(false)).unwrap();
        for _ in 0..3 {
            assert_eq!(
                super::reload_presentation(&mut state, &inputs, &root, &root, &target)
                    .unwrap_err()
                    .code,
                "reload-refused"
            );
            assert_eq!(state.venus.as_ref().unwrap().child.id(), original);
        }
        focus
            .write_all(&[focus_frame(true), b"EON".to_vec()].concat())
            .unwrap();
        assert_eq!(
            super::reload_presentation(&mut state, &inputs, &root, &root, &target)
                .unwrap_err()
                .code,
            "reload-refused"
        );
        assert_eq!(state.workspaces.as_ref().unwrap().snapshot(), before);
        drop(control);
        drop(state);
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn reload_validates_each_protocol_and_the_immutable_target_before_retirement() {
        let inputs = crate::fixtures::inputs();
        let versions = *inputs.presentation_protocols.as_ref().unwrap();
        let mut previous = versions;
        previous[0] = 44;
        assert!(
            super::validate_reload(&inputs, Path::new("/absent"), previous)
                .unwrap_err()
                .contains("EONW 44")
        );
        for index in 0..3 {
            let mut wrong = versions;
            wrong[index] += 1;
            assert!(
                super::validate_reload(&inputs, Path::new("/absent"), wrong)
                    .unwrap_err()
                    .contains(["EONW", "ORBS", "ORBF"][index])
            );
        }
        let root = TempDir::new();
        let path = reload_venus(&root, "venus");
        assert!(
            super::validate_reload(&inputs, &path, versions)
                .unwrap_err()
                .contains("/nix/store")
        );
        let bash = Command::new("bash")
            .args(["-c", "command -v bash"])
            .output()
            .unwrap();
        let bash = fs::canonicalize(String::from_utf8(bash.stdout).unwrap().trim()).unwrap();
        super::validate_reload(&inputs, &bash, versions).unwrap();
        let noncanonical = bash
            .parent()
            .unwrap()
            .join(".")
            .join(bash.file_name().unwrap());
        assert!(super::validate_reload(&inputs, &noncanonical, versions).is_err());
    }

    /// The pane's attention and the window's queue, as Inspect shows them.
    #[cfg(target_os = "linux")]
    fn inspected(
        state: &mut SupervisorState,
    ) -> (
        Option<eon_workspace_protocol::current::Attention>,
        Vec<eon_workspace_protocol::current::QueueEntry>,
    ) {
        // Each request ID is accepted once.
        static INSPECTIONS: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
        let inspection = INSPECTIONS.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        let (response, ended) = super::dispatch_control_request(
            owner_request(
                format!("inspect-{inspection}"),
                Action::Workspace(WorkspaceAction::Inspect),
            ),
            state,
            &crate::fixtures::inputs(),
            Path::new("/unused"),
            Path::new("/unused"),
            "g1-00000000000000000000000000000001",
        );
        assert!(!ended);
        let snapshot = match response {
            super::ControlResponse::Workspace(
                eon_workspace_protocol::current::Response::Snapshot(snapshot),
            ) => snapshot,
            super::ControlResponse::Workspace(
                eon_workspace_protocol::current::Response::Failure(failure),
            ) => panic!("Inspect failed: {} {}", failure.code, failure.detail),
            _ => panic!("Inspect answers with a snapshot"),
        };
        let attention = snapshot
            .tabs
            .iter()
            .flat_map(|tab| tab.panes())
            .find_map(|pane| pane.attention.clone());
        (attention, snapshot.attention_queue)
    }

    /// Writes the gate, then runs loop turns until the pane shows the fresh
    /// finish, and returns its state.
    #[cfg(target_os = "linux")]
    #[track_caller]
    fn raise_finish(
        state: &mut SupervisorState,
        gate: &Path,
    ) -> eon_workspace_protocol::current::AttentionState {
        use eon_workspace_protocol::current::AttentionState;
        use std::{io::Write, os::unix::fs::OpenOptionsExt};
        let changed = |attention: &Option<eon_workspace_protocol::current::Attention>| {
            attention
                .as_ref()
                .and_then(|attention| attention.record.as_ref())
                .map(|record| record.changed_at)
        };
        let shown = |state: &mut SupervisorState| {
            let snapshot = state.workspace_snapshot_in(None).unwrap();
            snapshot.tabs[0].panes().next().unwrap().attention.clone()
        };
        let before_attention = shown(state);
        let before = changed(&before_attention);
        let before_diagnostics = state.attention.as_ref().unwrap().diagnostics();
        fs::OpenOptions::new()
            .write(true)
            .custom_flags(libc::O_NONBLOCK)
            .open(gate)
            .and_then(|mut writer| writer.write_all(b"\n"))
            .unwrap_or_else(|error| {
                panic!(
                    "cannot pulse {} at {}: {error}; before={before_attention:?}; poll={before_diagnostics}; native focus={:?}; leases={:?}",
                    gate.display(),
                    std::panic::Location::caller(),
                    state.venus.as_ref().map(|venus| venus.focus.focused),
                    state.sessions.iter().map(sessions::tests::lease_diagnostics).collect::<Vec<_>>()
                )
            });
        let deadline = Instant::now() + Duration::from_secs(20);
        loop {
            state.tend(Instant::now(), None);
            state.end_turn(Instant::now());
            let attention = shown(state);
            if let Some(shown) = attention.as_ref().map(|attention| attention.state)
                && shown != AttentionState::Working
                && changed(&attention) != before
            {
                return shown;
            }
            assert!(
                Instant::now() < deadline,
                "no finish within 20 s at {}, gate {}; before={before_attention:?}; before poll={before_diagnostics}; last={attention:?}; native focus={:?}; leases={:?}; poll={}",
                std::panic::Location::caller(),
                gate.display(),
                state.venus.as_ref().map(|venus| venus.focus.focused),
                state
                    .sessions
                    .iter()
                    .map(sessions::tests::lease_diagnostics)
                    .collect::<Vec<_>>(),
                state.attention.as_ref().unwrap().diagnostics()
            );
            std::thread::sleep(Duration::from_millis(25));
        }
    }

    /// EON-C31: attachment alone does not see a raise; the selected
    /// terminal's finish waits for its window's native focus.
    #[cfg(target_os = "linux")]
    #[test]
    fn selected_raise_waits_for_native_window_focus() {
        use eon_workspace_protocol::current::AttentionState::{Finished, Idle};
        use std::io::Write;
        let root = temporary_directory();
        let (mut state, gate) = finishing_window(&root);
        let (mut peer, original) = attach_reporting_venus(&mut state);
        let queued = |state: &mut SupervisorState| {
            let (attention, queue) = inspected(state);
            (attention.map(|attention| attention.state), queue.len())
        };

        // No report yet: unknown focus is unfocused, in every path that
        // presents attention.
        assert_eq!(raise_finish(&mut state, &gate), Finished);
        assert_eq!(queued(&mut state), (Some(Finished), 1));
        state.projection().unwrap();
        let (pane, tab) = {
            let snapshot = state.workspace_snapshot_in(None).unwrap();
            (
                snapshot.tabs[0].panes().next().unwrap().id.clone(),
                snapshot.tabs[0].id.clone(),
            )
        };
        let (_, ended) = super::dispatch_control_request(
            owner_request("focus".into(), Action::FocusAttention { tab, target: pane }),
            &mut state,
            &crate::fixtures::inputs(),
            &root,
            &root,
            "g1-00000000000000000000000000000001",
        );
        assert!(!ended);
        assert_eq!(queued(&mut state), (Some(Finished), 1), "focused by CLI");

        // Native focus sees it; losing focus leaves the next finish queued.
        peer.write_all(&focus_frame(true)).unwrap();
        state.tend(Instant::now(), None);
        assert_eq!(queued(&mut state), (Some(Idle), 0));
        peer.write_all(&focus_frame(false)).unwrap();
        state.tend(Instant::now(), None);
        assert_eq!(raise_finish(&mut state, &gate), Finished);
        assert_eq!(queued(&mut state), (Some(Finished), 1));

        drop(original);
        stop_generation_sessions(&mut state, &root, LaunchMode::Workspace).unwrap();
        drop(state);
    }

    /// EON-C31: a queue jump to a target under a transient popup selects its
    /// tab and stops nothing.
    #[cfg(target_os = "linux")]
    #[test]
    fn a_queue_jump_leaves_a_transient_popup_over_its_target_running() {
        let root = temporary_directory();
        let (mut state, gate) = finishing_window(&root);
        raise_finish(&mut state, &gate);
        let peer = lease_test_popup(&mut state, &root, "anima");
        let before = state.workspace_snapshot_in(None).unwrap();
        let popup = &before.tabs[0].selected_popup;
        assert!(popup.is_some());
        let away = Action::LaunchTab {
            directory: b"/".to_vec(),
            argv: Vec::new(),
            focus: true,
        };
        let workspaces = state.workspaces.as_mut().unwrap();
        workspaces
            .dispatch(
                "away",
                None,
                away,
                crate::workspace::tests::prepared,
                |_| Ok(()),
            )
            .unwrap();
        assert_ne!(workspaces.snapshot().active_tab, before.active_tab);

        let inputs = crate::fixtures::inputs();
        let answer = |state: &mut SupervisorState, id: &str, caller, action| {
            let id = id.into();
            let request = super::Request {
                consent: None,
                id,
                caller,
                action,
            };
            let generation = ADMISSION_GENERATION;
            match super::dispatch_control_request(request, state, &inputs, &root, &root, generation)
            {
                (super::ControlResponse::Workspace(super::Response::Snapshot(after)), _) => after,
                (reply, _) => panic!("refused: {reply:?}"),
            }
        };
        let after = answer(&mut state, "jump", None, Action::NextAttention);
        assert_eq!(after.active_tab, before.active_tab);
        assert_eq!(&after.tabs[0].selected_popup, popup);
        let mut runs = state.sessions.iter();
        let run = runs.find(|run| run.id == "terminal-2").unwrap();

        // A row that the popup's own program activates ends it, with an answer.
        let caller = sessions::terminal_identity(&run.id, run.run_id());
        drop(peer);
        let row = Action::FocusAttention {
            tab: before.active_tab.clone(),
            target: before.tabs[0].selected_pane.clone().unwrap(),
        };
        let after = answer(&mut state, "row", Some(caller), row);
        assert!(after.tabs[0].popups.is_empty());
        assert!(state.sessions.iter().all(|run| run.id != "terminal-2"));
    }

    #[test]
    fn native_focus_frames_are_partial_bounded_and_fail_closed() {
        use super::{FOCUS_READ_BUDGET, FocusFailure, NativeFocus};
        use std::{io::Write, net::Shutdown};
        let (stream, mut peer) = UnixStream::pair().unwrap();
        let mut focus = NativeFocus::default();
        let gained = focus_frame(true);
        peer.write_all(&gained[..gained.len() - 1]).unwrap();
        assert!(!focus.poll(&stream).unwrap());
        assert!(!focus.usable);
        peer.write_all(&gained[gained.len() - 1..]).unwrap();
        assert!(focus.poll(&stream).unwrap());
        assert_eq!(focus.focused, Some(true));
        assert!(focus.usable);
        peer.write_all(&[focus_frame(false), gained.clone(), focus_frame(false)].concat())
            .unwrap();
        assert!(focus.poll(&stream).unwrap());
        assert_eq!(focus.focused, Some(false));
        let lost = focus_frame(false);
        peer.write_all(&lost.repeat(FOCUS_READ_BUDGET / lost.len() + 1))
            .unwrap();
        peer.write_all(&gained).unwrap();
        assert!(!focus.poll(&stream).unwrap());
        assert!(!focus.usable, "a backlog must not authorize focused sends");
        assert!(focus.poll(&stream).unwrap());
        assert_eq!(focus.focused, Some(true));
        let mut invalid = gained.clone();
        invalid[6] = 255;
        peer.write_all(&invalid).unwrap();
        assert!(matches!(focus.poll(&stream), Err(FocusFailure::Invalid)));
        assert_eq!(focus.focused, None);
        peer.write_all(&gained).unwrap();
        assert!(!focus.poll(&stream).unwrap());
        assert!(!focus.usable, "a corrupt channel cannot recover silently");
        let (stream, peer) = UnixStream::pair().unwrap();
        let mut focus = NativeFocus::default();
        (&peer).write_all(&gained).unwrap();
        focus.poll(&stream).unwrap();
        peer.shutdown(Shutdown::Write).unwrap();
        assert!(matches!(focus.poll(&stream), Err(FocusFailure::Ended)));
        assert_eq!(focus.focused, None);
    }

    #[test]
    fn native_peer_requires_the_current_live_presentation_identity() {
        let root = TempDir::new();
        let log = DiagnosticLog::open_in(Ok(root.join("logs")), "g1-test", "eon");
        let start = || {
            let mut command = Command::new("/bin/sh");
            command.args(["-c", "exec cat >/dev/null"]);
            super::PresentationProcess::start(
                command,
                false,
                None,
                Duration::from_secs(5),
                &mut [],
                &log,
            )
            .unwrap()
        };
        let mut first = start();
        let second = start();
        let peer = Some((first.child.id() as libc::pid_t, effective_uid()));
        // EON-C10 Control authority: only the live Venus is native; every
        // other client of the socket is the owner.
        let principal =
            |venus: &super::PresentationProcess, peer| super::principal(Some(venus), peer);
        assert!(first.is_native_peer(peer));
        assert_eq!(principal(&first, peer), Principal::Native);
        assert_eq!(super::principal(None, peer), Principal::Owner);
        for peer in [
            None,
            Some((0, effective_uid())),
            Some((-1, effective_uid())),
            Some((
                first.child.id() as libc::pid_t,
                effective_uid().wrapping_add(1),
            )),
            Some((second.child.id() as libc::pid_t, effective_uid())),
        ] {
            assert!(!first.is_native_peer(peer));
            assert_eq!(principal(&first, peer), Principal::Owner);
        }
        let recorded = first.name;
        first.name = None;
        assert!(!first.is_native_peer(peer));
        assert_eq!(principal(&first, peer), Principal::Owner);
        first.name = second.name;
        assert!(!first.is_native_peer(peer));
        assert_eq!(
            principal(&first, peer),
            Principal::Owner,
            "a stale start identity"
        );
        first.name = recorded;
        assert!(
            !second.is_native_peer(peer),
            "a replacement must not inherit the old peer"
        );
        first.child.kill().unwrap();
        first.child.wait().unwrap();
        assert!(!first.is_native_peer(peer));
        assert_eq!(principal(&first, peer), Principal::Owner, "an exited Venus");
        drop((first, second));
    }

    const ADMISSION_GENERATION: &str = "g1-00000000000000000000000000000001";

    /// A supervisor state over `workspaces` and `sessions`, with no Venus,
    /// registry worker or subscriber, whose snapshots live under `root`.
    pub(super) fn admission_state(
        root: &Path,
        workspaces: Option<WorkspaceSet>,
        sessions: Vec<sessions::RunningSession>,
    ) -> SupervisorState {
        let pair_shown = super::shown_pairs(workspaces.as_ref());
        SupervisorState {
            conversation_tabs: Vec::new(),
            recovered_launch: None,
            created_build: ADMISSION_GENERATION.into(),
            active_build: ADMISSION_GENERATION.into(),
            failed_starts: sessions::FailedStarts::default(),
            start_pump: Default::default(),
            registry_worker: None,
            registry_pending: None,
            started_at: 1,
            window: None,
            running: None,
            component_generation: ADMISSION_GENERATION.into(),
            application_id: String::new(),
            decorations: false,
            workspaces,
            sessions,
            venus: None,
            venus_path: None,
            initial_child: Default::default(),
            initial_status: None,
            stopping: None,
            quotas: None,
            attention: None,
            pane_labels: super::super::pane_labels::Labels::default(),
            agents: window_agents(),
            notices: crate::notification::Notices::default(),
            subscribers: crate::subscriptions::Subscribers::new("g1-test"),
            scrollback: Snapshots::new(&root.join("scrollback")),
            editor_sockets: Sockets::default(),
            edit_queues: Vec::new(),
            pair_dispatches: crate::pair::Dispatches::default(),
            pair_shown,
            pair_ya: None,
            visits: Vec::new(),
            log: DiagnosticLog::open_in(Ok(root.join("logs")), "g1-test", "eon"),
        }
    }

    /// A window whose one pane is the live `terminal-1`, and the Orbit end of
    /// that terminal's lease, through which every read and send passes.
    pub(super) fn leased_window(root: &Path) -> (SupervisorState, UnixStream, String) {
        use orbit_protocol::management::TerminationReason::NaturalExit;
        let (state, peer, pane, _) = leased_window_at(root, 1, NaturalExit);
        (state, peer, pane)
    }

    /// A window whose one pane is `terminal-<number>`, ending with `reason`.
    fn leased_window_at(
        root: &Path,
        number: usize,
        reason: orbit_protocol::management::TerminationReason,
    ) -> (
        SupervisorState,
        UnixStream,
        String,
        orbit_protocol::management::Tombstone,
    ) {
        let (session, peer, tombstone) = sessions::tests::tombstoned_session(root, number, reason);
        let workspace = WorkspaceSet::with_recovered_sessions(
            root.to_owned(),
            root.to_owned(),
            Some(root.to_owned()),
            vec![(
                number,
                Session {
                    id: session.id.clone(),
                    endpoint: session.endpoint.clone(),
                },
            )],
            scrollback_catalog(),
        )
        .unwrap();
        let pane = workspace.snapshot().tabs[0].columns[0].panes[0].id.clone();
        let state = admission_state(root, Some(workspace), vec![session]);
        (state, peer, pane, tombstone)
    }

    fn lease_test_popup(state: &mut SupervisorState, root: &Path, entry: &str) -> UnixStream {
        lease_popup_in(state, root, "t1", entry)
    }

    pub(super) fn lease_test_pane(
        state: &mut SupervisorState,
        root: &Path,
        reason: orbit_protocol::management::TerminationReason,
    ) -> UnixStream {
        let mut peer = None;
        let action = Action::CreatePane {
            tab: None,
            argv: Vec::new(),
            focus: false,
        };
        state
            .workspaces
            .as_mut()
            .unwrap()
            .dispatch(
                &super::request_id(),
                None,
                action,
                crate::workspace::tests::prepared,
                |operation| {
                    let SessionOperation::Start { session, .. } = operation else {
                        unreachable!()
                    };
                    let number = sessions::session_number(&session.id).unwrap();
                    let (run, lease, _) = sessions::tests::tombstoned_session(root, number, reason);
                    state.sessions.push(run);
                    peer = Some(lease);
                    Ok(())
                },
            )
            .unwrap();
        peer.unwrap()
    }

    fn lease_popup_in(
        state: &mut SupervisorState,
        root: &Path,
        tab: &str,
        entry: &str,
    ) -> UnixStream {
        state
            .workspaces
            .as_mut()
            .unwrap()
            .dispatch(
                &format!("show-{entry}"),
                None,
                crate::workspace::tests::invoke(tab, entry),
                crate::workspace::tests::prepared,
                |_| Ok(()),
            )
            .unwrap();
        let (popup, peer, _) = sessions::tests::tombstoned_session(
            root,
            state.sessions.len() + 1,
            orbit_protocol::management::TerminationReason::ExplicitStop,
        );
        state.sessions.push(popup);
        peer
    }

    /// EON-C36: a send to a pane whose terminal no longer runs is refused
    /// before Orbit, and its failure proves that nothing was sent.
    #[test]
    fn missing_running_session_confirms_no_terminal_send() {
        use eon_workspace_protocol::current::{SendTarget, TerminalInput};
        let root = TempDir::new();
        let (mut state, _peer, pane) = leased_window(&root);
        state.sessions.clear();
        let action = Action::SendTerminal {
            target: SendTarget::Id(pane),
            input: TerminalInput::Enter,
            force: true,
        };
        let (id, caller) = ("send".into(), None);
        let request = super::Request {
            consent: None,
            id,
            caller,
            action,
        };
        let failure = super::terminal_access(request, &mut state).unwrap_err();
        assert_eq!(failure.code, "terminal-ended", "{failure:?}");
        assert!(failure.detail.ends_with("has ended; nothing was sent"));
        assert!(!sessions::delivery_uncertain(&failure), "{failure:?}");
    }

    #[test]
    fn r13_focus() {
        use eon_workspace_protocol::current::Direction;
        use orbit_protocol::management::TerminationReason::ExplicitStop;

        let root = TempDir::private();
        let inputs = crate::fixtures::inputs();
        let (mut state, _old, pane) = leased_window(&root);
        let saved = state
            .workspaces
            .as_ref()
            .unwrap()
            .recovery_core(1, &|id| super::durability::live_run(&state.sessions, id))
            .unwrap();
        fs::remove_file(sessions::tests::record(&state.sessions[0])).unwrap();
        state.sessions.clear();
        state.workspaces = Some(
            WorkspaceSet::restore_crashed(
                &saved,
                &[],
                crate::workspace::IdAllocator::new(root.clone(), 1).unwrap(),
                None,
                None,
                &root,
                crate::workspace::tests::catalog(),
            )
            .unwrap()
            .0,
        );
        let invoke = crate::workspace::tests::invoke("t1", "commands");
        let set = state.workspaces.as_mut().unwrap();
        set.dispatch(
            "popup",
            None,
            invoke,
            crate::workspace::tests::prepared,
            |_| Ok(()),
        )
        .unwrap();
        let (popup, peer, _) = sessions::tests::tombstoned_session(&root, 2, ExplicitStop);
        state.sessions.push(popup);
        let before = state.workspace_snapshot().unwrap();
        let tab = &before.tabs[0];
        assert!(!tab.columns[0].panes[0].live);
        let hide = format!("eon popup hide {}", tab.selected_popup.as_ref().unwrap());
        let focus = Action::Workspace(WorkspaceAction::FocusId(pane.clone()));
        let run = |state: &mut SupervisorState, action| {
            super::dispatch_control_request(
                owner_request(super::request_id(), action),
                state,
                &inputs,
                &root,
                &root,
                ADMISSION_GENERATION,
            )
        };
        for action in [
            focus.clone(),
            Action::Workspace(WorkspaceAction::Focus(Direction::Up)),
            Action::Workspace(WorkspaceAction::Focus(Direction::Down)),
            Action::FocusAttention {
                tab: tab.id.clone(),
                target: pane.clone(),
            },
        ] {
            let (reply, shutdown) = run(&mut state, action);
            assert!(lease_untouched(&peer), "focus operated on the popup lease");
            assert!(!shutdown, "focus ended the window");
            assert!(
                matches!(reply, super::ControlResponse::Workspace(super::Response::Failure(ref f))
                if f.code == "unavailable" && f.detail.contains(&hide)),
                "{reply:?}"
            );
            assert_eq!(state.workspace_snapshot().unwrap(), before);
            assert_eq!(state.sessions.len(), 1);
        }
        let survivor_peer = lease_test_pane(&mut state, &root, ExplicitStop);
        drop(peer);
        let (reply, shutdown) = run(&mut state, focus);
        let super::ControlResponse::Workspace(super::Response::Snapshot(after)) = reply else {
            panic!("{reply:?}");
        };
        assert_eq!(after.tabs[0].selected_pane.as_deref(), Some(pane.as_str()));
        assert!(after.tabs[0].selected_popup.is_none());
        assert!(!shutdown && state.sessions.len() == 1 && lease_untouched(&survivor_peer));
    }

    #[test]
    fn dismissing_the_windows_last_transient_popup_replies_ended() {
        use eon_workspace_protocol::current::PopupTarget;

        let root = TempDir::new();
        let inputs = crate::fixtures::inputs();
        let (mut state, pane, _) = leased_window(&root);
        let peer = lease_test_popup(&mut state, &root, "anima");
        drop(pane);
        super::reap_finished_sessions(&mut state, &inputs, &root);
        let snapshot = state.workspace_snapshot().unwrap();
        let tab = &snapshot.tabs[0];
        assert!(tab.columns.is_empty());
        let action = Action::DismissPopup(PopupTarget {
            tab: tab.id.clone(),
            instance: tab.selected_popup.clone().unwrap(),
        });
        drop(peer);
        let (reply, shutdown) = super::dispatch_control_request(
            owner_request("dismiss".into(), action),
            &mut state,
            &inputs,
            &root,
            &root,
            ADMISSION_GENERATION,
        );
        assert!(
            shutdown
                && matches!(
                    reply,
                    super::ControlResponse::Workspace(super::Response::Ended(_))
                ),
            "{reply:?}"
        );
        assert!(state.workspace_snapshot().is_none());
    }

    #[test]
    fn hiding_the_last_popup_never_stops_a_run_in_no_tab_unasked() {
        use eon_workspace_protocol::current::PopupTarget;

        let root = TempDir::new();
        let (mut state, pane, _) = leased_window(&root);
        let peer = lease_test_popup(&mut state, &root, "anima");
        drop(pane);
        super::reap_finished_sessions(&mut state, &crate::fixtures::inputs(), &root);
        let snapshot = state.workspace_snapshot().unwrap();
        let mut extra =
            start_column_run(&state, &root, "terminal-9", &root.join("terminal-9.sock"));
        let request = owner_request(
            "hide".into(),
            Action::DismissPopup(PopupTarget {
                tab: snapshot.tabs[0].id.clone(),
                instance: snapshot.tabs[0].selected_popup.clone().unwrap(),
            }),
        );
        let answer =
            super::close_target(&request, &mut state, &root, ADMISSION_GENERATION, "test").unwrap();
        assert!(
            matches!(&answer, super::Response::Confirm(scope)
                if scope.end == super::CloseEnd::Window && scope.untracked[0].terminal == "terminal-9"),
            "{answer:?}"
        );
        assert!(lease_untouched(&peer));
        assert_eq!(state.workspace_snapshot().unwrap(), snapshot);
        assert!(sessions::session_finished(&mut extra).unwrap().is_none());
        sessions::stop_managed_sessions(std::slice::from_mut(&mut extra), SESSION_CLEANUP_TIMEOUT)
            .unwrap();
    }

    #[test]
    fn a_consented_tab_close_stops_the_named_run_in_no_tab() {
        let root = temporary_directory();
        let mut state = closing_window(&root);
        let extra = start_column_run(&state, &root, "terminal-9", &root.join("terminal-9.sock"));
        sessions::tests::release_lease(extra);
        let mut request = owner_request(
            "close".into(),
            Action::Workspace(WorkspaceAction::CloseTab { tab: "t1".into() }),
        );
        let super::Response::Confirm(scope) =
            super::close_target(&request, &mut state, &root, "g1-test", "tab-close-failed")
                .unwrap()
        else {
            panic!("a run in no tab needs consent")
        };
        assert_eq!(scope.untracked[0].terminal, "terminal-9");
        request.consent = Some(Box::new(consent_of(&scope)));
        request.id = "close-yes".into();
        assert!(matches!(
            super::close_target(&request, &mut state, &root, "g1-test", "tab-close-failed")
                .unwrap(),
            super::Response::Ended(_)
        ));
        let (left, pending) = super::untracked_runs(
            &root,
            LaunchMode::Workspace,
            &state.component_generation,
            &state.sessions,
            Instant::now() + SESSION_CLEANUP_TIMEOUT,
        )
        .unwrap();
        assert!(left.is_empty() && pending == 0 && state.sessions.is_empty());
    }

    fn assert_final_close_asks(
        state: &mut SupervisorState,
        root: &Path,
        peer: &UnixStream,
        action: Action,
    ) {
        let before = state.workspaces.as_ref().unwrap().snapshot();
        let runs = state.sessions.len();
        let session = matches!(
            action,
            Action::Workspace(super::WorkspaceAction::CloseWorkspace { .. })
        );
        use super::CloseEnd::{Session, Target};
        let mut request = owner_request("closing".into(), action);
        request.consent = Some(Box::new(grant(
            ADMISSION_GENERATION,
            (!session).then(|| before.tabs[0].id.clone()),
            if session { Session } else { Target },
        )));
        let answer =
            super::close_target(&request, state, root, ADMISSION_GENERATION, "test").unwrap();
        assert!(
            matches!(answer, super::Response::Confirm(scope) if scope.end==super::CloseEnd::Window)
        );
        assert!(lease_untouched(peer));
        assert_eq!(state.sessions.len(), runs);
        assert_eq!(state.workspaces.as_ref().unwrap().snapshot(), before);
        assert!(state.stopping.is_none());
    }

    fn t1_grant(end: super::CloseEnd) -> super::CloseConsent {
        grant(ADMISSION_GENERATION, Some("t1".into()), end)
    }

    #[test]
    fn a_stopped_peer_and_its_queued_eof_are_one_exit_before_close() {
        close_with_stopped_peer(None, PeerExit::Reaped);
    }

    fn held_host() -> std::process::Child {
        Command::new("cat")
            .stdin(std::process::Stdio::piped())
            .spawn()
            .unwrap()
    }

    #[test]
    fn a_reaping_peer_cannot_authorize_a_target_only_close() {
        close_with_stopped_peer(Some(held_host()), PeerExit::Reaped);
    }

    #[test]
    fn an_unreaped_last_peer_refuses_only_a_close_that_could_end_the_window_unasked() {
        close_with_stopped_peer(Some(held_host()), PeerExit::Pending);
    }

    #[test]
    fn a_reported_peer_requires_window_consent() {
        close_with_stopped_peer(Some(held_host()), PeerExit::Reported(None));
    }

    #[test]
    fn an_idle_popup_on_an_ending_pane_cannot_keep_the_window_open() {
        close_with_stopped_peer(Some(held_host()), PeerExit::Reported(Some("files")));
        close_with_stopped_peer(Some(held_host()), PeerExit::Reported(Some("anima")));
    }

    #[test]
    fn a_closing_last_pane_takes_its_idle_popup_with_it() {
        use super::CloseEnd::{Target, Window};
        let root = TempDir::new();
        let (mut state, _peer, pane) = leased_window(&root);
        state.attention = Some(crate::attention::Attention::new(true));
        // Files is idle behind Editor, which counts as busy and so outlives the pane.
        let _files = lease_test_popup(&mut state, &root, "files");
        let _editor = lease_test_popup(&mut state, &root, "editor");
        state
            .workspaces
            .as_mut()
            .unwrap()
            .dispatch(
                &super::request_id(),
                None,
                Action::LaunchTab {
                    directory: root.as_os_str().as_encoded_bytes().to_vec(),
                    argv: vec![],
                    focus: false,
                },
                crate::workspace::tests::prepared,
                |_| Ok(()),
            )
            .unwrap();
        let (other, _lease, _) = sessions::tests::tombstoned_session(
            &root,
            4,
            orbit_protocol::management::TerminationReason::ExplicitStop,
        );
        state.sessions.push(other);
        let scope = |state: &mut SupervisorState| {
            let action = Action::ClosePane { pane: pane.clone() };
            let mut request = owner_request(super::request_id(), action);
            // Only a terminal may close a pane behind a shown popup.
            let terminal = &state.sessions[0];
            request.caller = Some(sessions::terminal_identity(&terminal.id, terminal.run_id()));
            request.consent = Some(Box::new(t1_grant(Target)));
            super::close_scope(&request, state, &root, ADMISSION_GENERATION, "test")
                .unwrap()
                .0
                .end
        };
        assert!(state.sessions[3].record_reap_failure());
        assert_eq!(scope(&mut state), Target);
        assert!(state.sessions[2].record_reap_failure());
        assert_eq!(scope(&mut state), Window);
    }

    #[test]
    fn a_column_close_keeps_hidden_files_with_a_reaping_peer() {
        close_with_stopped_peer(Some(held_host()), PeerExit::Column(&["files"]));
    }

    #[test]
    fn a_column_close_counts_the_popup_it_will_show() {
        close_with_stopped_peer(Some(held_host()), PeerExit::Column(&["files", "git"]));
        close_with_stopped_peer(Some(held_host()), PeerExit::Column(&["git", "files"]));
    }

    /// A close target `kind` in t1, and a last peer elsewhere whose host still reaps.
    fn beside_a_reaping_peer(
        root: &Path,
        kind: &str,
    ) -> (
        SupervisorState,
        Action,
        UnixStream,
        orbit_protocol::management::Tombstone,
        std::process::ChildStdin,
    ) {
        use eon_workspace_protocol::current::{PopupTarget, WorkspaceTarget};
        use orbit_protocol::management::{
            self, ServerMessage::Stopped, TerminationReason::ExplicitStop,
            TerminationReason::NaturalExit,
        };
        use std::io::Write;
        let reason = if kind == "popup" {
            NaturalExit
        } else {
            ExplicitStop
        };
        let (mut state, mut target, pane, tombstone) = leased_window_at(root, 1, reason);
        state.attention = Some(crate::attention::Attention::new(true));
        let action = match kind {
            "pane" => Action::ClosePane { pane },
            "tab" => Action::Workspace(WorkspaceAction::CloseTab { tab: "t1".into() }),
            "session" => Action::Workspace(WorkspaceAction::CloseWorkspace {
                workspace: WorkspaceTarget::LocalId("s1".into()),
            }),
            "column" => Action::CloseColumn {
                pane,
                consent: None,
            },
            _ => {
                // The pane ends first, so that hiding the popup closes the tab.
                target = lease_test_popup(&mut state, root, "anima");
                super::reap_finished_sessions(&mut state, &crate::fixtures::inputs(), root);
                let tab = state.workspace_snapshot().unwrap().tabs.remove(0);
                assert!(tab.columns.is_empty());
                Action::DismissPopup(PopupTarget {
                    tab: tab.id,
                    instance: tab.selected_popup.unwrap(),
                })
            }
        };
        let open = if kind == "session" {
            Action::Workspace(WorkspaceAction::NewWorkspace {
                name: None,
                focus: false,
            })
        } else {
            Action::LaunchTab {
                directory: root.as_os_str().as_encoded_bytes().to_vec(),
                argv: vec![],
                focus: false,
            }
        };
        let ws = state.workspaces.as_mut().unwrap();
        ws.dispatch(
            "peer",
            None,
            open,
            crate::workspace::tests::prepared,
            |_| Ok(()),
        )
        .unwrap();
        if kind == "session" {
            // Its directory chooser ends, which starts the first pane.
            let chooser = ws.snapshots()[1].tabs[0].popups[0].session.clone();
            ws.session_ended(&chooser, crate::workspace::SessionEnd::Exited, |_| Ok(()))
                .unwrap();
        }
        let number = if matches!(kind, "session" | "popup") {
            3
        } else {
            2
        };
        let (mut peer, mut lease, stopped) =
            sessions::tests::tombstoned_host(root, number, ExplicitStop, Some(held_host()));
        let gate = sessions::tests::REAP_GATE.take().unwrap();
        lease
            .write_all(&management::encode_server_message(&Stopped(stopped)).unwrap())
            .unwrap();
        drop(lease);
        let snapshots = ws.snapshots();
        let shown = &snapshots.last().unwrap().tabs.last().unwrap().columns[0].panes[0];
        assert_eq!(shown.session, peer.id, "{kind}");
        assert!(sessions::session_finished(&mut peer).unwrap().is_none());
        assert!(peer.reap_pending());
        state.sessions.push(peer);
        (state, action, target, tombstone, gate)
    }

    #[test]
    fn only_a_column_close_without_consent_waits_for_a_reaping_peer() {
        use super::CloseEnd::{Column, Session, Target, Window};
        for kind in ["pane", "tab", "session", "column", "popup"] {
            let root = TempDir::new();
            let (mut state, action, target, _, gate) = beside_a_reaping_peer(&root, kind);
            let smaller = match kind {
                "session" => Session,
                "column" => Column,
                _ => Target,
            };
            let ends = |state: &mut SupervisorState| {
                [None, Some(smaller), Some(Window)].map(|end| {
                    let tab = (kind != "session").then(|| "t1".into());
                    let mut consent = end.map(|end| grant(ADMISSION_GENERATION, tab, end));
                    let mut request = owner_request(super::request_id(), action.clone());
                    if let Action::CloseColumn { consent: slot, .. } = &mut request.action {
                        *slot = consent.take();
                    }
                    request.consent = consent.map(Box::new);
                    super::close_scope(&request, state, &root, ADMISSION_GENERATION, "test")
                        .map(|(scope, _)| scope.end)
                        .map_err(|error| error.detail)
                })
            };
            let wait = || Err("a terminal is still ending. Please try again.".into());
            let unasked = if kind == "column" { wait() } else { Ok(Window) };
            let pending = ends(&mut state);
            assert!(state.sessions.last_mut().unwrap().record_reap_failure());
            let reported = ends(&mut state);
            drop(gate);
            sessions::tests::wait_for_host(state.sessions.last_mut().unwrap());
            assert!(lease_untouched(&target));
            assert_eq!(pending, [unasked, wait(), Ok(Window)], "{kind}, pending");
            assert_eq!(
                reported,
                [Ok(Window), Ok(Window), Ok(Window)],
                "{kind}, reported"
            );
        }
    }

    #[test]
    fn a_json_session_close_goes_through_beside_a_reaping_peer() {
        use orbit_protocol::management::{ClientMessage, ServerMessage::Stopped};
        let root = TempDir::new();
        let (mut state, action, target, tombstone, gate) = beside_a_reaping_peer(&root, "session");
        let orbit = sessions::tests::answer(&target, vec![Stopped(tombstone)]);
        // `eon session close --json` sends no consent (EON-C33).
        let request = owner_request("json".into(), action);
        let answer = super::close_target(&request, &mut state, &root, ADMISSION_GENERATION, "test");
        drop(gate);
        sessions::tests::wait_for_host(state.sessions.last_mut().unwrap());
        assert!(
            matches!(&answer, Ok(super::Response::Snapshot(_))),
            "{answer:?}"
        );
        assert_eq!(orbit.join().unwrap(), [ClientMessage::Stop]);
        let left = state.workspaces.as_ref().unwrap().snapshots();
        assert_eq!(left.len(), 1);
        assert!(
            left[0].tabs[0]
                .panes()
                .map(|p| &p.session)
                .eq(["terminal-3"])
        );
    }

    enum PeerExit {
        Reaped,
        Pending,
        Reported(Option<&'static str>),
        Column(&'static [&'static str]),
    }

    fn close_with_stopped_peer(host: Option<std::process::Child>, exit: PeerExit) {
        use orbit_protocol::management::{
            self, ServerMessage::Stopped, TerminationReason::ExplicitStop,
        };
        use std::io::Write;
        let root = TempDir::new();
        let (mut state, peer, pane) = leased_window(&root);
        let add_tab = |state: &mut SupervisorState| {
            state
                .workspaces
                .as_mut()
                .unwrap()
                .dispatch(
                    &super::request_id(),
                    None,
                    Action::LaunchTab {
                        directory: root.as_os_str().as_encoded_bytes().to_vec(),
                        argv: vec![],
                        focus: matches!(exit, PeerExit::Reported(Some(_))),
                    },
                    crate::workspace::tests::prepared,
                    |_| Ok(()),
                )
                .unwrap();
        };
        add_tab(&mut state);
        let (other, mut lease, tombstone) =
            sessions::tests::tombstoned_host(&root, 2, ExplicitStop, host);
        let gate =
            (!matches!(exit, PeerExit::Reaped)).then(|| sessions::tests::REAP_GATE.take().unwrap());
        state.sessions.push(other);
        lease
            .write_all(&management::encode_server_message(&Stopped(tombstone)).unwrap())
            .unwrap();
        drop(lease);
        if let PeerExit::Column(entries) = exit {
            use super::CloseEnd::{Column, Window};
            use eon_workspace_protocol::current::PopupTarget;
            state.attention = Some(crate::attention::Attention::new(true));
            let _popups: Vec<_> = entries
                .iter()
                .map(|entry| {
                    let lease = lease_test_popup(&mut state, &root, entry);
                    if *entry == "git" {
                        assert!(state.sessions.last_mut().unwrap().record_reap_failure());
                    }
                    lease
                })
                .collect();
            let ws = state.workspaces.as_mut().unwrap();
            let instance = ws.snapshot().tabs[0].selected_popup.clone().unwrap();
            ws.dispatch(
                "hide",
                None,
                Action::DismissPopup(PopupTarget {
                    tab: "t1".into(),
                    instance,
                }),
                crate::workspace::tests::prepared,
                |_| Ok(()),
            )
            .unwrap();
            let scope = |state: &mut SupervisorState| {
                let action = Action::CloseColumn {
                    pane: pane.clone(),
                    consent: None,
                };
                let request = owner_request(super::request_id(), action);
                super::close_scope(&request, state, &root, ADMISSION_GENERATION, "test")
                    .map(|(scope, _)| {
                        assert_eq!(scope.terminals.len(), 1);
                        assert_eq!(scope.terminals[0].target.terminal, "terminal-1");
                        scope.end
                    })
                    .map_err(|e| e.detail)
            };
            let now = Instant::now();
            let host = &mut state.sessions[1];
            assert!(sessions::session_finished_at(host, now).unwrap().is_none());
            assert!(host.reap_pending());
            let pending = scope(&mut state);
            let host = &mut state.sessions[1];
            assert!(sessions::session_finished_at(host, now + SESSION_CLEANUP_TIMEOUT).is_err());
            assert!(host.record_reap_failure());
            let reported = scope(&mut state);
            drop(gate);
            sessions::tests::wait_for_host(&mut state.sessions[1]);
            if entries.last() == Some(&"git") {
                assert!(pending.unwrap_err().contains("Please try again."));
                assert_eq!(reported.unwrap(), Window);
            } else {
                assert_eq!([pending, reported], [Ok(Column), Ok(Column)]);
            }
            return;
        }
        let request = |end| {
            let action = Action::Workspace(WorkspaceAction::CloseTab { tab: "t1".into() });
            let mut request = owner_request(super::request_id(), action);
            request.consent = Some(Box::new(t1_grant(end)));
            request
        };
        let scope = |state: &mut SupervisorState, end| {
            super::close_scope(&request(end), state, &root, ADMISSION_GENERATION, "test")
        };
        if let PeerExit::Reported(entry) = exit {
            use super::CloseEnd::{Target, Window};
            state.attention = Some(crate::attention::Attention::new(true));
            let _popup = entry.map(|name| lease_popup_in(&mut state, &root, "t2", name));
            let inputs = crate::fixtures::inputs();
            let now = Instant::now();
            super::reap_finished_sessions_at(&mut state, &inputs, &root, now);
            assert!(state.sessions[1].reap_pending());
            let pending = scope(&mut state, Target);
            let deadline = now + SESSION_CLEANUP_TIMEOUT;
            super::reap_finished_sessions_at(&mut state, &inputs, &root, deadline);
            assert!(!state.sessions[1].reap_pending());
            let reported = scope(&mut state, Target);
            let granted = scope(&mut state, Window);
            drop(gate);
            sessions::tests::wait_for_host(&mut state.sessions[1]);
            assert!(lease_untouched(&peer) && state.stopping.is_none());
            if entry == Some("anima") {
                assert_eq!(pending.unwrap().0.end, Target);
                assert_eq!(reported.unwrap().0.end, Target);
            } else {
                assert_eq!(reported.unwrap().0.end, Window);
                assert_eq!(granted.unwrap().0.end, Window);
                assert!(matches!(pending, Err(e) if e.detail.contains("Please try again.")));
                assert_final_close_asks(&mut state, &root, &peer, request(Target).action);
            }
            add_tab(&mut state);
            let number = state.sessions.len() + 1;
            let (third, _live, _) =
                sessions::tests::tombstoned_session(&root, number, ExplicitStop);
            state.sessions.push(third);
            assert_eq!(scope(&mut state, Target).unwrap().0.end, Target);
            return;
        }
        let reply = super::dispatch_as(
            super::Incoming::Request(request(super::CloseEnd::Target)),
            Principal::Owner,
            &mut state,
            &crate::fixtures::inputs(),
            &root,
            &root,
            ADMISSION_GENERATION,
        );
        if let Some(input) = gate {
            let granted = scope(&mut state, super::CloseEnd::Window);
            add_tab(&mut state);
            let (third, _live, _) = sessions::tests::tombstoned_session(&root, 3, ExplicitStop);
            state.sessions.push(third);
            let survivor = scope(&mut state, super::CloseEnd::Target);
            drop(input);
            let host = state
                .sessions
                .iter_mut()
                .find(|s| s.id == "terminal-2")
                .unwrap();
            let pending = host.reap_pending();
            let exit = sessions::session_finished_within(host, SESSION_CLEANUP_TIMEOUT).unwrap();
            assert!(exit.is_some() && pending);
            use super::{ControlResponse::Workspace, Response::Failure};
            let Dispatched::Reply(Workspace(Failure(error)), false) = reply else {
                panic!("expected refusal with an unreaped peer");
            };
            assert_eq!(error.code, "tab-close-failed");
            let detail = error.detail;
            assert!(
                detail.contains("still ending") && detail.contains("try again"),
                "{detail}"
            );
            assert!(lease_untouched(&peer) && state.stopping.is_none());
            granted.unwrap();
            survivor.unwrap();
            return;
        }
        assert!(
            matches!(reply, Dispatched::Reply(super::ControlResponse::Workspace(super::Response::Confirm(scope)), false)
            if scope.end == super::CloseEnd::Window)
        );
        assert!(lease_untouched(&peer));
    }

    #[test]
    fn a_failed_pane_stop_does_not_stop_its_idle_files_popup() {
        let root = TempDir::new();
        let (mut state, peer, pane) = leased_window(&root);
        state.attention = Some(crate::attention::Attention::new(true));
        let popup = lease_test_popup(&mut state, &root, "files");
        let terminal = &state.sessions[0];
        fs::set_permissions(
            sessions::tests::record(terminal),
            fs::Permissions::from_mode(0o644),
        )
        .unwrap();
        let mut request = owner_request("close".into(), Action::ClosePane { pane });
        request.caller = Some(sessions::terminal_identity(&terminal.id, terminal.run_id()));
        request.consent = Some(Box::new(t1_grant(super::CloseEnd::Window)));
        drop(peer);
        let error = super::close_target(
            &request,
            &mut state,
            &root,
            ADMISSION_GENERATION,
            "pane-close-failed",
        )
        .unwrap_err();
        assert_eq!(error.code, "pane-close-failed");
        assert!(lease_untouched(&popup));
    }

    #[test]
    fn a_tab_grant_with_a_spurious_terminal_id_is_malformed() {
        use std::io::Write;
        let mut request = owner_request(
            "guard".into(),
            Action::Workspace(WorkspaceAction::CloseTab { tab: "t1".into() }),
        );
        let mut consent = t1_grant(super::CloseEnd::Target);
        consent.runs = vec!["run-1".into(), "terminal-1".into()];
        request.consent = Some(Box::new(consent));
        let (stream, mut peer) = UnixStream::pair().unwrap();
        peer.write_all(&eon_workspace_protocol::current::encode_request(&request).unwrap())
            .unwrap();
        let client = crate::control::read_client(stream).unwrap();
        assert_eq!(
            client.incoming.err().as_ref().and_then(refusal),
            Some("malformed-action")
        );
    }

    #[test]
    fn losing_the_other_tab_or_pane_before_dispatch_requires_a_question() {
        use crate::workspace::SessionEnd;
        for tab in [true, false] {
            let root = TempDir::new();
            let (mut state, peer, pane) = leased_window(&root);
            let workspace = state.workspaces.as_mut().unwrap();
            let add = if tab {
                Action::LaunchTab {
                    directory: root.as_os_str().as_encoded_bytes().to_vec(),
                    argv: Vec::new(),
                    focus: false,
                }
            } else {
                Action::CreatePane {
                    tab: None,
                    argv: Vec::new(),
                    focus: false,
                }
            };
            let mut other = None;
            workspace
                .dispatch("add", None, add, crate::workspace::tests::prepared, |op| {
                    if let SessionOperation::Start { session, .. } = op {
                        other = Some(session.id);
                    }
                    Ok(())
                })
                .unwrap();
            let before = workspace.snapshot();
            assert_eq!(before.tabs.iter().flat_map(|tab| tab.panes()).count(), 2);
            workspace
                .session_ended(
                    &other.unwrap(),
                    if tab {
                        SessionEnd::Exited
                    } else {
                        SessionEnd::Closed
                    },
                    |_| Ok(()),
                )
                .unwrap();
            let close = if tab {
                Action::Workspace(super::WorkspaceAction::CloseTab { tab: "t1".into() })
            } else {
                Action::ClosePane { pane }
            };
            assert_final_close_asks(&mut state, &root, &peer, close);
        }
    }

    #[test]
    fn a_popup_change_can_uncover_the_last_pane_before_its_close_arrives() {
        use crate::workspace::tests::prepared;
        use eon_workspace_protocol::current::PopupTarget;

        for order in ["hide", "toggle twice", "transient"] {
            let root = TempDir::new();
            let (mut state, peer, pane) = leased_window(&root);
            let transient = order == "transient";
            let entry = if transient { "anima" } else { "files" };
            let _first = lease_test_popup(&mut state, &root, entry);
            let second =
                (order == "toggle twice").then(|| lease_test_popup(&mut state, &root, "git"));
            let ws = state.workspaces.as_mut().unwrap();
            let tab = &ws.snapshot().tabs[0];
            let shown = tab.selected_popup.clone().unwrap();
            if second.is_some() {
                assert_ne!(shown, tab.popups[0].id);
                let toggle = Action::InvokePopup {
                    tab: tab.id.clone(),
                    entry: "files".into(),
                    expected_instance: Some(tab.popups[0].id.clone()),
                    intent: eon_workspace_protocol::current::InvokeIntent::Toggle,
                };
                for id in ["show-b", "hide-b"] {
                    ws.dispatch(id, None, toggle.clone(), prepared, |_| Ok(()))
                        .unwrap();
                }
            } else {
                let dismiss = Action::DismissPopup(PopupTarget {
                    tab: tab.id.clone(),
                    instance: shown,
                });
                ws.dispatch("dismiss", None, dismiss, prepared, |_| Ok(()))
                    .unwrap();
            }
            let after = ws.snapshot();
            assert!(after.tabs[0].selected_popup.is_none(), "{order}");
            assert_eq!(after.tabs[0].popups.is_empty(), transient);
            if transient {
                fs::remove_file(sessions::tests::record(&state.sessions.pop().unwrap())).unwrap();
            }
            assert_final_close_asks(&mut state, &root, &peer, Action::ClosePane { pane });
        }
    }

    #[test]
    fn a_session_only_answer_cannot_end_the_window_at_dispatch() {
        let root = TempDir::new();
        let (mut state, peer, _) = leased_window(&root);
        let target = state.workspaces.as_ref().unwrap().snapshot().workspace;
        let action = Action::Workspace(super::WorkspaceAction::CloseWorkspace {
            workspace: super::WorkspaceTarget::LocalId(target),
        });
        assert_final_close_asks(&mut state, &root, &peer, action);
    }

    #[test]
    fn failed_automatic_popup_stop_keeps_the_popup_after_either_pane_end() {
        for natural in [false, true] {
            let root = TempDir::new();
            let (mut state, pane_peer, pane) = leased_window(&root);
            state.attention = Some(crate::attention::Attention::new(true));
            let popup_peer = lease_test_popup(&mut state, &root, "files");
            let record = sessions::tests::record(&state.sessions[1]);
            fs::set_permissions(record, fs::Permissions::from_mode(0o644)).unwrap();
            drop((pane_peer, popup_peer));
            if natural {
                reap_finished_sessions(&mut state, &crate::fixtures::inputs(), &root);
                assert!(
                    read_logs(&root.join("logs"))
                        .contains("Cannot close idle popups after an exit")
                );
            } else {
                // Retire the fake record before replacing the pane with a real Orbit.
                fs::remove_file(sessions::tests::record(&state.sessions[0])).unwrap();
                state.sessions[0] = leased_orbit(&root, "exec sleep 30");
                let terminal = &state.sessions[0];
                let request = super::Request {
                    consent: Some(Box::new(grant(
                        ADMISSION_GENERATION,
                        Some("t1".into()),
                        super::CloseEnd::Window,
                    ))),
                    id: "close".into(),
                    caller: Some(sessions::terminal_identity(&terminal.id, terminal.run_id())),
                    action: Action::ClosePane { pane: pane.clone() },
                };
                let error = super::close_target(
                    &request,
                    &mut state,
                    &root,
                    ADMISSION_GENERATION,
                    "pane-close-failed",
                )
                .unwrap_err();
                assert_eq!(error.code, "pane-close-failed");
            }
            let tab = &state.workspace_snapshot().unwrap().tabs[0];
            assert!(tab.columns.is_empty());
            assert_eq!(tab.selected_popup.as_ref(), Some(&tab.popups[0].id));
            let [popup] = state.sessions.as_slice() else {
                panic!("only the popup survives");
            };
            assert_eq!(popup.id, tab.popups[0].session);
        }
    }

    /// The fixture popups and a Scrollback entry, `scrollback`.
    fn scrollback_catalog() -> crate::managed_environment::PopupCatalog {
        let mut catalog = crate::fixtures::inputs().defaults.popups;
        let mut scrollback = catalog.entries[0].clone();
        scrollback.id = "scrollback".into();
        scrollback.shortcut = eon_workspace_protocol::current::PopupKey::Unbound;
        scrollback.command = crate::managed_environment::PopupCommand::Scrollback;
        scrollback.keep_alive = false;
        catalog.entries.push(scrollback);
        let mut editor = catalog.entries[1].clone();
        editor.id = "editor".into();
        editor.shortcut = eon_workspace_protocol::current::PopupKey::Unbound;
        catalog.entries.push(editor);
        catalog
    }

    fn admitted_as(
        principal: Principal,
        state: &mut SupervisorState,
        root: &Path,
        caller: Option<&str>,
        action: Action,
    ) -> Dispatched {
        super::dispatch_as(
            super::Incoming::Request(super::Request {
                consent: None,
                id: "admission".into(),
                caller: caller.map(str::to_owned),
                action,
            }),
            principal,
            state,
            &crate::fixtures::inputs(),
            root,
            root,
            ADMISSION_GENERATION,
        )
    }

    /// What a start pump answers equals what dispatch replies in the state
    /// it captured, for requests with fresh ids (eon-pimct).
    #[test]
    fn a_capture_answers_reads_as_dispatch_does() {
        use super::{ControlResponse, LifecycleResponse, WorkspaceAction};
        use eon_workspace_protocol::current::{BusyTerminals, Response};
        let root = TempDir::new();
        let (mut state, peer, _) = leased_window(&root);
        let inputs = crate::fixtures::inputs();
        let caller = sessions::terminal_identity(&state.sessions[0].id, state.sessions[0].run_id());
        let request = |id: &str, caller: Option<&str>, action| super::Request {
            consent: None,
            id: id.into(),
            caller: caller.map(str::to_owned),
            action: Action::Workspace(action),
        };
        let capture =
            super::capture_reads(&mut state, &inputs, Some(ADMISSION_GENERATION)).unwrap();
        let now = Instant::now();
        for (id, caller, action) in [
            ("shown", None, WorkspaceAction::Inspect),
            ("pane", Some(caller.as_str()), WorkspaceAction::Inspect),
            ("runtime", None, WorkspaceAction::InspectRuntime),
            ("presentation", None, WorkspaceAction::InspectPresentation),
        ] {
            let request = request(id, caller, action.clone());
            let answered = capture.answer(&request, now);
            let Dispatched::Reply(dispatched, false) = super::dispatch_as(
                super::Incoming::Request(request),
                Principal::Owner,
                &mut state,
                &inputs,
                &root,
                &root,
                ADMISSION_GENERATION,
            ) else {
                panic!("{action:?} was not answered");
            };
            assert_eq!(answered, Some(dispatched), "{action:?}");
        }

        // Once the poller's replies would be stale, the answers fail closed
        // as dispatch would then (EON-C11).
        let stale = BusyTerminals {
            terminals: Vec::new(),
            omitted: 7,
        };
        let expired = super::Capture {
            stale_busy: Some(stale.clone()),
            fresh_until: Some(now),
            ..capture
        };
        let Some(ControlResponse::Workspace(Response::Snapshot(shown))) =
            expired.answer(&request("expired", None, WorkspaceAction::Inspect), now)
        else {
            panic!("an expired capture did not answer Inspect");
        };
        assert_eq!(shown.busy, Some(stale.clone()));
        let Some(ControlResponse::Lifecycle(LifecycleResponse::Runtime(runtime))) = expired.answer(
            &request("expired-runtime", None, WorkspaceAction::InspectRuntime),
            now,
        ) else {
            panic!("an expired capture did not answer InspectRuntime");
        };
        assert_eq!(runtime.busy, Some(stale));
        let version = format!("v{}", super::VERSION);
        assert!(
            runtime.attach.reason.contains(&version),
            "{}",
            runtime.attach.reason
        );
        drop((state, peer));
    }

    #[test]
    fn expired_preparation_keeps_the_first_command() {
        use crate::workspace::tests::{catalog, prepared};
        let root = TempDir::private();
        let dir = root.clone();
        let set =
            WorkspaceSet::pending(dir, "/".into(), None, catalog(), prepared, |_| Ok(())).unwrap();
        let mut state = admission_state(&root, Some(set), vec![]);
        let initial = super::InitialPane::pending(vec!["true".into()]);
        state.initial_child = initial.clone();
        crate::start_pump::tests::START.set(Some(Instant::now() - Duration::from_secs(16)));
        let reply = admitted_as(Principal::Owner, &mut state, &root, None, pick_tab("t1"));
        assert_eq!(state.initial_child, initial);
        assert!(state.failed_starts.is_empty());
        let detail = launch_failure(reply, "terminal-start");
        assert!(detail.contains("command was not started"), "{detail}");
    }

    fn launch_failure(reply: Dispatched, code: &str) -> String {
        use eon_workspace_protocol::current::Response::Failure;
        let Dispatched::Reply(super::ControlResponse::Workspace(Failure(error)), _) = reply else {
            panic!("expected refusal")
        };
        assert_eq!(error.code, code);
        error.detail
    }

    #[test]
    fn late_files_start_retires_the_pending_marker() {
        let tab = Action::Workspace(WorkspaceAction::CreateTab);
        silent_launch_cases(
            ["true", "", "cat"].map(|program| (tab.clone(), Some(program), "popup-start")),
        );
    }

    #[test]
    fn a_picker_exit_serves_runtime_then_caller_inspect() {
        use super::Response::Snapshot;
        use crate::workspace::tests::prepared;
        let root = TempDir::new();
        let (mut state, _peer, _) = leased_window(&root);
        let caller = sessions::terminal_identity("terminal-1", state.sessions[0].run_id());
        let create = Action::Workspace(WorkspaceAction::CreateTab);
        let set = state.workspaces.as_mut().unwrap();
        set.dispatch("tab", None, create, prepared, |_| Ok(()))
            .unwrap();
        let reason = orbit_protocol::management::TerminationReason::NaturalExit;
        let (pair, peer, _) = sessions::tests::tombstoned_session(&root, 2, reason);
        state.sessions.push(pair);
        state.start_pump = pump(&root).1;
        fs::set_permissions(root.join("eon.sock"), fs::Permissions::from_mode(0o600)).unwrap();
        let before = Snapshot(state.workspace_snapshot_in(None).unwrap());
        let (release, child) = silent(&root, Some(""), before, Some(caller));
        drop(peer);
        super::reconcile(&mut state, &crate::fixtures::inputs(), &root);
        release.send(()).unwrap();
        assert_eq!(child.recv().unwrap(), None);
        assert!(child.recv().is_err());
        state
            .failed_starts
            .check_late_cleanup(None, false, &state.log);
    }

    fn pick_tab(tab: &str) -> Action {
        Action::Workspace(WorkspaceAction::SetTabDirectory {
            tab: tab.into(),
            directory: b"/".to_vec(),
        })
    }

    #[test]
    fn silent_launch_directory_serves_inspect_then_refuses() {
        use crate::workspace::tests::{invoke, new_pane};
        let tab = Action::LaunchTab {
            directory: b"/".to_vec(),
            argv: vec![],
            focus: false,
        };
        silent_launch_cases([
            (pick_tab("t1"), None, "invalid-directory"),
            (tab.clone(), None, "invalid-directory"),
            (tab, Some("true"), "terminal-start"),
            (new_pane(false), Some("cat"), "terminal-start"),
            (invoke("t1", "git"), Some(""), "popup-start"),
        ]);
    }

    fn silent_launch_cases<const N: usize>(cases: [(Action, Option<&'static str>, &str); N]) {
        use crate::workspace::tests::executable_popup;
        use eon_workspace_protocol::current::Response;
        for (action, program, code) in cases {
            let pending = matches!(action, Action::Workspace(WorkspaceAction::CreateTab));
            let root = TempDir::new();
            let (mut state, _peer, _) = leased_window(&root);
            executable_popup(state.workspaces.as_mut().unwrap());
            state.start_pump = pump(&root).1;
            let before = state.workspace_snapshot_in(None).unwrap();
            let (release, child) = silent(&root, program, Response::Snapshot(before.clone()), None);
            let reply = admitted_as(Principal::Owner, &mut state, &root, None, action);
            let detail = launch_failure(reply, code);
            assert!(detail.contains("timed out"), "{detail}");
            assert_eq!(state.workspace_snapshot_in(None).unwrap(), before);
            let endpoint = crate::workspace::terminal_endpoint(&root, 2);
            let marker = sessions::pending_pair_marker(&endpoint);
            assert_eq!(marker.exists(), pending);
            assert_eq!(state.failed_starts.running(), program.is_some());
            let held = sessions::launch_holds_number(&endpoint).unwrap();
            assert_eq!(held, program.is_some());
            release.send(()).unwrap();
            if let Some(program) = program {
                let pid = child.recv().unwrap();
                assert_eq!(pid.is_some(), !program.is_empty());
                // The worker drops the sender after returning the result to FailedStarts.
                assert!(child.recv().is_err());
                assert_eq!(marker.exists(), pending && program == "cat");
                state
                    .failed_starts
                    .check_late_cleanup(pid, program == "cat", &state.log);
                assert!(!sessions::launch_holds_number(&endpoint).unwrap());
                assert!(!marker.exists(), "late start left the pending pair marker");
            }
        }
    }

    /// A Stop in the operation makes the state before it wrong to answer from.
    #[test]
    fn a_stop_ends_the_start_capture() {
        let root = TempDir::new();
        let (mut state, peer, _) = leased_window(&root);
        let inputs = crate::fixtures::inputs();
        let capture = super::capture_reads(&mut state, &inputs, None);
        state.start_pump.arm(capture);
        assert!(state.start_pump.armed());
        let _ = apply_session_operation(
            &inputs,
            &root,
            &state.log,
            "g1-00000000000000000000000000000001",
            &mut Vec::new(),
            &mut sessions::FailedStarts::default(),
            &mut state.start_pump,
            &mut Default::default(),
            &mut Sockets::default(),
            crate::workspace::SessionOperation::Stop("terminal-9".into()),
            PairStart::Later,
            None,
            None,
        );
        assert!(!state.start_pump.armed());
        drop((state, peer));
    }

    /// The failure code of a refused reply, in whichever framing it came.
    fn refusal(reply: &Dispatched) -> Option<&str> {
        use super::{ControlResponse, LifecycleResponse};
        use eon_workspace_protocol::current::Response;
        match reply {
            Dispatched::Reply(ControlResponse::Workspace(Response::Failure(failure)), false)
            | Dispatched::Reply(
                ControlResponse::Lifecycle(LifecycleResponse::Failure(failure)),
                false,
            ) => Some(&failure.code),
            Dispatched::Stop(eon_workspace_protocol::stop::Reply::Failure { code, .. }, false) => {
                Some(code)
            }
            _ => None,
        }
    }

    /// What a refused request could have changed: the workspaces, the
    /// terminals, Stop, the subscribers and the registry.
    fn observable(state: &SupervisorState) -> String {
        format!(
            "{:?}|{:?}|{}|{}|{}",
            state.workspaces,
            state
                .sessions
                .iter()
                .map(|session| (&session.id, session.stop_failed()))
                .collect::<Vec<_>>(),
            state.stopping.is_some(),
            state.subscribers.len(),
            state.registry_pending.is_some(),
        )
    }

    /// Nothing reached the terminal's lease: no read, send or stop.
    pub(super) fn lease_untouched(peer: &UnixStream) -> bool {
        peer.set_nonblocking(true).unwrap();
        let mut byte = [0];
        let untouched = matches!(
            (&*peer).read(&mut byte),
            Err(error) if error.kind() == std::io::ErrorKind::WouldBlock
        );
        peer.set_nonblocking(false).unwrap();
        untouched
    }

    /// EON-C10 Control authority: a principal denied one effect is refused
    /// every request that may have it, with `not-granted`, before the
    /// request reads, sends, starts, stops, arranges or registers anything.
    /// The lease is where every terminal read, send and stop goes, and the
    /// positive controls show the same requests from the owner reach it.
    #[test]
    fn denying_principal_is_refused_before_any_effect() {
        use crate::admission::Effect::{Arrange, Close, Inspect, Lifecycle, Read, Run, Send};
        use eon_workspace_protocol::current::{SendTarget, TerminalInput};
        let inputs = crate::fixtures::inputs();
        let scrollback = "scrollback".to_owned();
        let send = |pane: &str| Action::SendTerminal {
            target: SendTarget::Id(pane.into()),
            input: TerminalInput::Enter,
            force: false,
        };
        type Case = (crate::admission::Effect, fn(&str, &str, &str) -> Action);
        let cases: [Case; 25] = [
            (Inspect, |_, _, _| {
                Action::Workspace(WorkspaceAction::Inspect)
            }),
            (Inspect, |_, _, _| Action::Subscribe {
                filter: Default::default(),
                after: None,
            }),
            (Arrange, |_, _, _| Action::ToggleSidebar),
            (Arrange, |pane, _, _| Action::RenamePane {
                pane: pane.into(),
                name: Some("renamed".into()),
                tag: None,
            }),
            // Both show a popup over the tab (lead ruling 6).
            (Arrange, |_, tab, _| Action::InvokePopup {
                tab: tab.into(),
                entry: "agent".into(),
                expected_instance: None,
                intent: eon_workspace_protocol::current::InvokeIntent::Toggle,
            }),
            (Arrange, |pane, _, _| Action::EditTerminalHistory {
                target: pane.into(),
            }),
            // Every start or stop also changes the layout (Codex review 0440).
            (Arrange, |_, _, _| {
                Action::Workspace(WorkspaceAction::CreateTab)
            }),
            (Arrange, |_, _, _| {
                Action::Workspace(WorkspaceAction::NewWorkspace {
                    name: None,
                    focus: false,
                })
            }),
            (Arrange, |_, _, _| Action::CreateColumn),
            (Arrange, |_, _, _| Action::CreatePane {
                tab: None,
                argv: Vec::new(),
                focus: false,
            }),
            (Arrange, |_, _, _| Action::LaunchTab {
                directory: b"/".to_vec(),
                argv: Vec::new(),
                focus: false,
            }),
            (Arrange, |pane, _, _| Action::ClosePane {
                pane: pane.into(),
            }),
            (Arrange, |_, tab, _| {
                Action::Workspace(WorkspaceAction::CloseTab { tab: tab.into() })
            }),
            (Close, |pane, _, _| Action::ClosePane { pane: pane.into() }),
            (Close, |_, tab, _| {
                Action::Workspace(WorkspaceAction::CloseTab { tab: tab.into() })
            }),
            (Run, |_, _, _| Action::Workspace(WorkspaceAction::CreateTab)),
            (Run, |_, _, _| Action::CreateColumn),
            (Run, |_, _, _| {
                Action::Workspace(WorkspaceAction::NewWorkspace {
                    name: None,
                    focus: true,
                })
            }),
            (Read, |pane, _, _| Action::ReadTerminal {
                target: pane.into(),
            }),
            (Read, |pane, _, _| Action::ReadTerminalHistory {
                target: pane.into(),
            }),
            (Read, |_, tab, scrollback| Action::InvokePopup {
                tab: tab.into(),
                entry: scrollback.into(),
                expected_instance: None,
                intent: eon_workspace_protocol::current::InvokeIntent::Toggle,
            }),
            (Read, |pane, _, _| Action::EditTerminalHistory {
                target: pane.into(),
            }),
            (Send, |pane, _, _| Action::SendTerminal {
                target: SendTarget::Id(pane.into()),
                input: TerminalInput::Enter,
                force: false,
            }),
            (Lifecycle, |_, _, _| {
                Action::Workspace(WorkspaceAction::Present { workspace: true })
            }),
            (Lifecycle, |_, _, _| {
                Action::Workspace(WorkspaceAction::ReloadPresentation {
                    venus: "/nonexistent/venus".into(),
                    eonw: 0,
                    orbs: 0,
                    orbf: 0,
                })
            }),
        ];
        for (effect, action) in cases {
            let root = TempDir::new();
            let (mut state, peer, pane) = leased_window(&root);
            let tab = state.workspaces.as_ref().unwrap().snapshot().tabs[0]
                .id
                .clone();
            let action = action(&pane, &tab, &scrollback);
            let before = observable(&state);
            let reply = admitted_as(
                Principal::Denying(effect),
                &mut state,
                &root,
                None,
                action.clone(),
            );
            assert_eq!(refusal(&reply), Some("not-granted"), "{action:?}");
            assert_eq!(observable(&state), before, "{action:?} changed state");
            assert!(lease_untouched(&peer), "{action:?} reached the lease");
            assert!(
                !root.join("scrollback").exists(),
                "{action:?} wrote a snapshot"
            );
            drop((state, peer));
        }

        // The Reserved Stop.
        let root = temporary_directory();
        let (mut state, peer, _) = leased_window(&root);
        let before = observable(&state);
        let reply = super::dispatch_as(
            super::Incoming::Stop(ADMISSION_GENERATION.into()),
            Principal::Denying(Lifecycle),
            &mut state,
            &inputs,
            &root,
            &root,
            ADMISSION_GENERATION,
        );
        assert_eq!(refusal(&reply), Some("not-granted"));
        assert_eq!(observable(&state), before);
        assert!(lease_untouched(&peer));
        drop((state, peer));
        fs::remove_dir_all(root).unwrap();

        // Positive controls: the owner's same reads and sends reach the
        // lease, so an untouched lease above means nothing was read or sent.
        use orbit_protocol::management::ClientMessage;
        for (action, expected) in [
            (
                Action::ReadTerminal {
                    target: String::new(),
                },
                (|message| matches!(message, ClientMessage::ReadVisible))
                    as fn(&ClientMessage) -> bool,
            ),
            (
                Action::ReadTerminalHistory {
                    target: String::new(),
                },
                |message| matches!(message, ClientMessage::ReadHistory),
            ),
            (send(""), |message| {
                matches!(
                    message,
                    ClientMessage::Input {
                        input: orbit_protocol::management::LeaseInput::Enter,
                        ..
                    }
                )
            }),
        ] {
            let root = TempDir::new();
            let (mut state, mut peer, pane) = leased_window(&root);
            let action = match action {
                Action::ReadTerminal { .. } => Action::ReadTerminal { target: pane },
                Action::ReadTerminalHistory { .. } => Action::ReadTerminalHistory { target: pane },
                _ => send(&pane),
            };
            peer.set_read_timeout(Some(Duration::from_secs(5))).unwrap();
            // Orbit reads the request and hangs up, so the call ends at once.
            let orbit = std::thread::spawn(move || sessions::tests::read_request(&mut peer));
            let _ = admitted_as(Principal::Owner, &mut state, &root, None, action.clone());
            let request = orbit.join().unwrap();
            assert!(expected(&request), "{action:?} sent {request:?}");
            drop(state);
        }
    }

    /// Codex 3: exits are reconciled as a turn step, so a request-free turn
    /// and a turn carrying a request leave the same terminals and topology,
    /// and no request path records an exit itself.
    #[cfg(target_os = "linux")]
    #[test]
    fn a_request_turn_reconciles_exactly_as_a_request_free_turn() {
        use crate::admission::Effect::Run;
        // A pending tab whose pair has exited: reconciliation finishes the
        // tab and starts its first pane, which is the exit's work, not the
        // request's.
        let exited_pair = |root: &Path| {
            let mut inputs = crate::fixtures::inputs();
            inputs.orbit = std::env::var_os("ORBIT_BIN").unwrap().into();
            let workspace = WorkspaceSet::pending(
                root.to_owned(),
                root.to_owned(),
                Some(root.to_owned()),
                inputs.defaults.popups.clone(),
                |_, _| Ok(Default::default()),
                |_| Ok(()),
            )
            .unwrap();
            let (pair, peer, _) = sessions::tests::tombstoned_session(
                root,
                2,
                orbit_protocol::management::TerminationReason::NaturalExit,
            );
            drop(peer);
            let mut state = admission_state(root, Some(workspace), vec![pair]);
            state.initial_child = super::InitialPane::pending(
                ["/bin/sh", "-c", "exec sleep 30"]
                    .map(OsString::from)
                    .to_vec(),
            );
            (state, inputs)
        };
        let shape = |state: &SupervisorState| {
            let tabs = state.workspaces.as_ref().unwrap().snapshot().tabs;
            (
                tabs.iter()
                    .map(|tab| {
                        (
                            tab.pending,
                            tab.columns
                                .iter()
                                .map(|column| column.panes.len())
                                .sum::<usize>(),
                            tab.popups.len(),
                        )
                    })
                    .collect::<Vec<_>>(),
                state
                    .sessions
                    .iter()
                    .map(|session| session.id.clone())
                    .collect::<Vec<_>>(),
            )
        };

        let free_root = temporary_directory();
        let (mut free, inputs) = exited_pair(&free_root);
        assert_eq!(shape(&free).0, [(true, 0, 1)], "a pending tab and its pair");
        super::reconcile(&mut free, &inputs, &free_root);

        let request_root = temporary_directory();
        let (mut request, inputs) = exited_pair(&request_root);
        let reply = super::dispatch_as(
            super::Incoming::Request(super::Request {
                consent: None,
                id: "inspect".into(),
                caller: Some("terminal-2".into()),
                action: Action::Workspace(WorkspaceAction::Inspect),
            }),
            Principal::Denying(Run),
            &mut request,
            &inputs,
            &request_root,
            &request_root,
            ADMISSION_GENERATION,
        );
        assert_ne!(refusal(&reply), Some("not-granted"), "Inspect needs no Run");
        assert_eq!(shape(&request), shape(&free));
        // The pair is dismissed and the tab finished by the turn, before
        // the request: no longer pending, whatever its first pane's start did.
        assert!(
            matches!(shape(&free).0[..], [(false, _, 0)]),
            "the exit finished the pending tab: {:?}",
            shape(&free)
        );
        for (mut state, root) in [(free, free_root), (request, request_root)] {
            stop_generation_sessions(&mut state, &root, LaunchMode::Workspace).unwrap();
            drop(state);
            fs::remove_dir_all(root).unwrap();
        }

        // A request path records no exit itself.
        let root = TempDir::new();
        let (mut state, peer, _) = leased_window(&root);
        drop(peer);
        let request = super::Request {
            consent: None,
            id: "caller".into(),
            caller: Some(sessions::terminal_identity(
                &state.sessions[0].id,
                state.sessions[0].run_id(),
            )),
            action: Action::Workspace(WorkspaceAction::Inspect),
        };
        let before = observable(&state);
        assert_eq!(
            super::caller_session(&state, &request),
            Ok(Some("terminal-1".into()))
        );
        assert_eq!(observable(&state), before, "routing recorded the exit");
        super::reconcile(&mut state, &inputs, &root);
        assert!(state.sessions.is_empty(), "the turn records the exit");
        drop(state);
    }

    #[test]
    fn failed_start_after_pair_exit_retires_the_command_during_reconciliation() {
        let source = crate::workspace::checkpoint::tests::source_b();
        let reason = orbit_protocol::management::TerminationReason::NaturalExit;
        let (pair, peer, _) = sessions::tests::tombstoned_session(&source.runtime, 2, reason);
        drop(peer);
        let mut state = admission_state(&source.runtime, Some(source.set), vec![pair]);
        state.initial_child.command.push("initial-command".into());
        let mut inputs = crate::fixtures::inputs();
        inputs.presentation_protocols = Err("injected pre-spawn failure".into());
        super::reconcile(&mut state, &inputs, &source.root);
        assert!(state.sessions.is_empty());
        assert!(state.initial_child.command.is_empty());
        fs::remove_dir_all(source.root).unwrap();
    }

    #[test]
    fn caller_free_lifecycle_inspection_does_not_reconcile_an_exited_terminal() {
        let root = TempDir::new();
        let (mut state, peer, _) = leased_window(&root);
        drop(peer);
        let before = observable(&state);
        for action in [
            WorkspaceAction::InspectRuntime,
            WorkspaceAction::InspectPresentation,
        ] {
            let reply = admitted_as(
                Principal::Owner,
                &mut state,
                &root,
                None,
                Action::Workspace(action),
            );
            assert!(
                matches!(
                    reply,
                    Dispatched::Reply(
                        super::ControlResponse::Lifecycle(super::LifecycleResponse::Runtime(_)),
                        false
                    )
                ),
                "Lifecycle inspection must still return the snapshot."
            );
            assert_eq!(
                observable(&state),
                before,
                "inspection reconciled a terminal"
            );
        }
        super::reconcile(&mut state, &crate::fixtures::inputs(), &root);
        assert!(
            state.sessions.is_empty(),
            "the normal turn reconciles the exit"
        );
        drop(state);
    }

    /// Codex 5: the refusals that precede admission keep their failures.
    #[test]
    fn failures_before_admission_are_unchanged() {
        use crate::managed_environment::TerminalAccess;
        let root = TempDir::new();
        let read = Action::ReadTerminal {
            target: "pane-1".into(),
        };

        let mut eonbase = admission_state(&root, None, Vec::new());
        eonbase.agents.terminal_access = TerminalAccess::None;
        let reply = admitted_as(Principal::Owner, &mut eonbase, &root, None, read.clone());
        assert_eq!(refusal(&reply), Some("session-unavailable"));
        drop(eonbase);

        // Under "none" admission would refuse these with terminal-access-off,
        // so each failure shows its refusal still comes first.
        let (mut stopping, peer, pane) = leased_window(&root);
        stopping.agents.terminal_access = TerminalAccess::None;
        stopping.stopping = Some(StopReason::StopRequired);
        let reply = admitted_as(
            Principal::Owner,
            &mut stopping,
            &root,
            None,
            Action::ReadTerminal { target: pane },
        );
        assert_eq!(refusal(&reply), Some("stop-incomplete"));
        assert!(lease_untouched(&peer));
        drop((stopping, peer));
    }

    #[test]
    fn orbit_owned_request_guards_refuse_before_dispatch() {
        use eon_workspace_protocol::current;
        use std::io::Write;

        let root = TempDir::new();
        let (mut state, lease, pane) = leased_window(&root);
        let (_focus, _keepalive) = attach_reporting_venus(&mut state);
        let focus = &mut state.venus.as_mut().unwrap().focus;
        focus.focused = Some(true);
        focus.terminal = Some("terminal-1".into());
        focus.usable = true;
        let send = |expected: &str| Action::SendTerminal {
            target: super::SendTarget::Focused {
                expected_terminal: Some(expected.into()),
            },
            input: super::TerminalInput::Enter,
            force: true,
        };
        let close = Action::CloseColumn {
            pane,
            consent: Some(current::CloseConsent {
                runs: vec!["run-1".into(), "terminal-1".into()],
                ..grant(
                    ADMISSION_GENERATION,
                    Some("t1".into()),
                    current::CloseEnd::Window,
                )
            }),
        };
        for (action, code) in [
            (send("p1"), "malformed-action"),
            (close, "malformed-action"),
            (send("terminal-2"), "focus-changed"),
        ] {
            let (stream, mut peer) = UnixStream::pair().unwrap();
            let request = owner_request("guard".into(), action);
            peer.write_all(&current::encode_request(&request).unwrap())
                .unwrap();
            let client = crate::control::read_client(stream).unwrap();
            let dispatched = client.incoming.is_ok();
            let reply = match client.incoming {
                Ok(_) => admitted_as(Principal::Owner, &mut state, &root, None, request.action),
                Err(reply) => reply,
            };
            assert_eq!(refusal(&reply), Some(code));
            assert_eq!(dispatched, code == "focus-changed");
            assert!(lease_untouched(&lease));
        }
    }

    /// EON-C36: `terminal_access = "none"` refuses a focused, forced key in
    /// normal admission, before the lease; and the 74 EONW terminal keys name
    /// the 74 Orbit lease keys one to one, with Orbit's modifier bits.
    #[test]
    fn terminal_keys_pass_admission_and_name_their_lease_keys() {
        use crate::managed_environment::TerminalAccess;
        use eon_workspace_protocol::current::{
            ALT, CTRL, SHIFT, SUPER, SendTarget, TerminalInput, TerminalKey,
        };
        use orbit_protocol::{management::LeaseInput, session::Modifiers};
        let key = |modifiers, key: &str| TerminalKey {
            modifiers,
            key: key.into(),
        };
        let root = temporary_directory();
        let (mut state, peer, _pane) = leased_window(&root);
        state.agents.terminal_access = TerminalAccess::None;
        let send = Action::SendTerminal {
            target: SendTarget::Focused {
                expected_terminal: None,
            },
            input: TerminalInput::Key(key(SHIFT, "ArrowLeft")),
            force: true,
        };
        let reply = admitted_as(Principal::Owner, &mut state, &root, None, send);
        assert_eq!(refusal(&reply), Some("terminal-access-off"));
        assert!(lease_untouched(&peer));
        drop((state, peer));
        fs::remove_dir_all(root).unwrap();

        let named = "Escape Tab Enter Backspace Space Insert Delete Home End PageUp PageDown \
                     ArrowLeft ArrowRight ArrowUp ArrowDown Backquote Backslash BracketLeft \
                     BracketRight Comma Equal Minus Period Quote Semicolon Slash";
        let names = (b'A'..=b'Z')
            .map(|letter| format!("Key{}", char::from(letter)))
            .chain((0..10).map(|digit| format!("Digit{digit}")))
            .chain((1..=12).map(|n| format!("F{n}")))
            .chain(named.split_whitespace().map(String::from));
        let mut physical = Vec::new();
        for name in names {
            for modifiers in 0..16 {
                let LeaseInput::Key {
                    key: raw,
                    modifiers: bits,
                } = super::lease_key(&key(modifiers, &name))
                else {
                    panic!("{name} is not a lease key");
                };
                let (lease, _) = LeaseInput::allowed_key(raw, bits).expect(&name);
                if modifiers == 0 {
                    physical.push(lease);
                }
            }
        }
        physical.sort_by_key(|key| key.raw());
        assert_eq!(physical, LeaseInput::KEYS);
        // A name outside the 74 reaches Orbit as a key it refuses, never as
        // a neighbour of one it takes.
        for name in [
            "Key[", "Key@", "Keya", "Digit:", "Digit/", "F0", "F13", "F01", "F+1", "F",
        ] {
            assert_eq!(
                super::lease_key(&key(0, name)),
                LeaseInput::Key {
                    key: orbit_protocol::session::PhysicalKey::UNIDENTIFIED.raw(),
                    modifiers: 0,
                },
                "{name}"
            );
        }
        for (bit, modifier) in [
            (SHIFT, Modifiers::SHIFT),
            (CTRL, Modifiers::CTRL),
            (ALT, Modifiers::ALT),
            (SUPER, Modifiers::SUPER),
        ] {
            assert_eq!(u16::from(bit), modifier.bits());
        }
    }

    fn new_workspace() -> Action {
        Action::Workspace(WorkspaceAction::NewWorkspace {
            name: None,
            focus: true,
        })
    }

    #[test]
    fn silent_home_refuses_registration_and_picker_choice_without_committing() {
        use super::Response::Snapshot;
        for action in [new_workspace(), pick_tab("t1")] {
            let (root, _, mut state, _subscriber) = subscribed_window();
            state.start_pump = pump(&root).1;
            let before = Snapshot(state.workspace_snapshot_in(None).unwrap());
            let (release, _) = silent(&root, None, before.clone(), None);
            let result = admitted_as(Principal::Owner, &mut state, &root, None, action);
            assert!(launch_failure(result, "invalid-directory").contains("timed out"));
            assert!(state.registry_pending.is_none());
            assert_eq!(Snapshot(state.workspace_snapshot_in(None).unwrap()), before);
            release.send(()).unwrap();
        }
    }

    /// Codex 8: the registry carries the principal admitted at dispatch.
    #[test]
    fn native_new_workspace_stays_native_through_the_registry() {
        use super::Response::{Failure, Snapshot};
        let (root, inputs, mut state, _subscriber) = subscribed_window();
        let registry = state.workspaces.as_ref().unwrap().registry().clone();
        let existing = registry.list().unwrap();
        state.start_pump = pump(&root).1;
        let before = Snapshot(state.workspace_snapshot_in(None).unwrap());
        let result = admitted_as(Principal::Native, &mut state, &root, None, new_workspace());
        assert!(matches!(result, Dispatched::Deferred));
        let Some(super::RegistryPending::Action {
            stream,
            principal: Principal::Native,
            ..
        }) = &mut state.registry_pending
        else {
            panic!()
        };
        let (tx, mut rx) = UnixStream::pair().unwrap();
        *stream = Some(tx);
        let (release, _) = silent(&root, None, before.clone(), None);
        wait_until("registration", crate::test_support::HANG, || {
            state.poll_registry(&inputs, &root, &root, ADMISSION_GENERATION);
            state.registry_pending.is_none()
        });
        let Failure(f) = reply(&mut rx) else { panic!() };
        assert_eq!(f.code, "invalid-directory");
        assert!(f.detail.contains("timed out"));
        let rows = registry.list().unwrap();
        let new = rows.iter().find(|row| !existing.contains(row)).unwrap();
        let suffix = format!("; registered persistent_id=ps-{}", new.id);
        assert!(f.detail.ends_with(&suffix), "{}", f.detail);
        assert_eq!(Snapshot(state.workspace_snapshot_in(None).unwrap()), before);
        release.send(()).unwrap();
    }

    /// EON-C31: a replacement Venus inherits no focus report, and one whose
    /// reports end counts as unfocused, without stopping anything.
    #[cfg(target_os = "linux")]
    #[test]
    fn replacement_venus_does_not_inherit_focus() {
        use eon_workspace_protocol::current::AttentionState::{Finished, Idle};
        use std::{io::Write, net::Shutdown};
        let root = temporary_directory();
        let (mut state, gate) = finishing_window(&root);
        let run = state.sessions[0].run_id().to_owned();
        let (mut first, original) = attach_reporting_venus(&mut state);
        first.write_all(&focus_frame(true)).unwrap();
        state.tend(Instant::now(), None);
        assert_eq!(raise_finish(&mut state, &gate), Idle, "seen while focused");

        drop(original);
        state.venus = None;
        let (mut second, original) = attach_reporting_venus(&mut state);
        assert_eq!(raise_finish(&mut state, &gate), Finished, "inherited focus");
        second.write_all(&focus_frame(true)).unwrap();
        state.tend(Instant::now(), None);
        assert_eq!(
            inspected(&mut state).0.map(|attention| attention.state),
            Some(Idle)
        );
        second.shutdown(Shutdown::Write).unwrap();
        state.tend(Instant::now(), None);
        assert_eq!(
            raise_finish(&mut state, &gate),
            Finished,
            "kept focus after EOF"
        );

        // Reports that end with a live Venus are recorded; with an exited
        // one they are not.
        drop(original);
        state.venus = None;
        let (third, original) = attach_reporting_venus(&mut state);
        drop(original);
        state.venus.as_mut().unwrap().child.wait().unwrap();
        third.shutdown(Shutdown::Write).unwrap();
        state.tend(Instant::now(), None);
        let ended = fs::read_dir(root.join("logs"))
            .unwrap()
            .filter_map(|entry| fs::read_to_string(entry.unwrap().path()).ok())
            .collect::<String>()
            .matches("Eon Desktop focus reports ended")
            .count();
        assert_eq!(ended, 1);

        assert!(state.venus.is_some() && state.stopping.is_none());
        assert_eq!(
            (state.sessions.len(), state.sessions[0].run_id()),
            (1, run.as_str())
        );
        stop_generation_sessions(&mut state, &root, LaunchMode::Workspace).unwrap();
        drop(state);
    }

    /// A window whose one pane is a real Orbit run.
    #[cfg(target_os = "linux")]
    fn running_window(root: &Path) -> (SupervisorState, crate::Inputs) {
        let inputs = crate::fixtures::inputs();
        let session = leased_orbit(root, "exec sleep 30");
        let workspace = WorkspaceSet::with_recovered_sessions(
            root.to_owned(),
            root.to_owned(),
            None,
            vec![(
                1,
                super::workspace::Session {
                    id: session.id.clone(),
                    endpoint: session.endpoint.clone(),
                },
            )],
            inputs.defaults.popups.clone(),
        )
        .unwrap();
        (
            admission_state(root, Some(workspace), vec![session]),
            inputs,
        )
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn attaching_an_already_presented_window_retries_notice_close() {
        let root = temporary_directory();
        let (mut state, inputs) = running_window(&root);
        let mut command = Command::new("/bin/sh");
        command.args(["-c", "exec cat >/dev/null"]);
        let venus = super::PresentationProcess::start(
            command,
            false,
            None,
            super::PRESENTATION_ADMISSION_TIMEOUT,
            &mut [],
            &state.log,
        )
        .unwrap();
        let (notices, take_close) = crate::notification::Notices::record_closes();
        state.venus = Some(venus);
        state.notices = notices;
        let closes = (0..2)
            .map(|attempt| {
                let (response, ended) = super::dispatch_control_request(
                    owner_request(
                        format!("attach-{attempt}"),
                        Action::Workspace(WorkspaceAction::Present { workspace: true }),
                    ),
                    &mut state,
                    &inputs,
                    &root,
                    &root,
                    "g1-00000000000000000000000000000001",
                );
                assert!(!ended);
                assert!(matches!(
                    response,
                    super::ControlResponse::Lifecycle(super::LifecycleResponse::Runtime(_))
                ));
                take_close()
            })
            .collect::<Vec<_>>();
        stop_generation_sessions(&mut state, &root, LaunchMode::Workspace).unwrap();
        drop(state);
        fs::remove_dir_all(root).unwrap();
        assert_eq!(closes, [true, true]);
    }

    enum ExitWait {
        Release(PathBuf, i32),
        StayAlive,
    }

    pub(super) fn before_present_write(venus: &mut super::PresentationProcess) {
        use std::io::Write;

        if CLOSE_BEFORE_PRESENT.with(|armed| armed.replace(false)) {
            assert!(!venus.has_exited().unwrap());
            (&venus.control).write_all(b"close\n").unwrap();
            assert_eq!((&venus.control).read(&mut [0]).unwrap(), 0);
            assert!(!venus.has_exited().unwrap());
        }
    }

    fn finish_presentation(venus: &mut super::PresentationProcess) -> std::process::ExitStatus {
        let status = venus.child.wait().unwrap();
        if let Some(relay) = venus.relay.take() {
            relay.join().unwrap();
        }
        status
    }

    fn release_exit_gate(venus: &mut super::PresentationProcess, gate: &Path, code: i32) {
        use std::io::Write;
        let mut writer = fs::OpenOptions::new().write(true).open(gate).unwrap();
        writer.write_all(b"exit\n").unwrap();
        drop(writer);
        assert_eq!(finish_presentation(venus).code(), Some(code));
    }

    pub(super) fn wait_for_presentation_exit(
        venus: &mut super::PresentationProcess,
    ) -> Option<Result<bool, String>> {
        let mut gate = match PRESENT_EXIT_WAIT.with(std::cell::Cell::take)? {
            ExitWait::Release(path, code) => Some((path, code)),
            ExitWait::StayAlive => None,
        };
        let releasing = gate.is_some();
        let elapsed = std::cell::Cell::new(Duration::ZERO);
        let mut pauses = 0;
        let result = venus.wait_for_exit_with(
            || elapsed.get(),
            |venus, duration| {
                pauses += 1;
                if let Some((path, code)) = gate.take() {
                    release_exit_gate(venus, &path, code);
                }
                elapsed.set(elapsed.get() + duration);
            },
        );
        assert_eq!(result, Ok(releasing));
        if releasing {
            assert_eq!(pauses, 1);
            assert_eq!(elapsed.get(), Duration::from_millis(25));
        } else {
            assert_eq!(elapsed.get(), SESSION_CLEANUP_TIMEOUT);
            assert_eq!(pauses, 200);
        }
        Some(result)
    }

    #[test]
    fn present_reopens_if_venus_exits_before_control_write() {
        for (exit_code, fail_admission) in [(0, false), (1, false), (0, true), (1, true)] {
            exercise_present_write_failure(Some(exit_code), fail_admission);
        }
    }

    #[test]
    fn present_keeps_live_venus_on_control_write_failure() {
        exercise_present_write_failure(None, false);
    }

    fn exercise_present_write_failure(exit_code: Option<i32>, fail_admission: bool) {
        use super::{ControlResponse, LifecycleResponse};
        use orbit_protocol::management::{self, ClientMessage, ServerMessage};
        use std::{io::Write, slice};

        let root = TempDir::private();
        let (mut state, mut peer, _) = leased_window(&root);
        let mut inputs = crate::fixtures::inputs();
        inputs.venus = root.join("own-venus");
        let accepted = root.join("accepted-venus");
        let clean_exit = exit_code == Some(0);
        let (selected, other) = if clean_exit {
            (&accepted, &inputs.venus)
        } else {
            (&inputs.venus, &accepted)
        };
        for path in [&inputs.venus, &accepted] {
            script(
                path,
                if fail_admission && path == selected {
                    "#!/bin/sh\nprintf x >> \"$0.starts\"\nexit 1\n"
                } else {
                    "#!/bin/sh\nprintf x >> \"$0.starts\"\nprintf ready-v1\nexec cat >/dev/null\n"
                },
            );
        }
        let inventory = state.sessions[0].inventory();
        let endpoint = state.sessions[0].endpoint.clone();
        let layout = state.workspaces.as_ref().unwrap().snapshot();
        let original = if let Some(code) = exit_code {
            let gate = root.join("exit-gate");
            crate::fixtures::make_fifo(&gate);
            let mut command = Command::new("/bin/sh");
            command
                .args([
                    "-c",
                    r#"IFS= read -r command; exec 0<&- 1>&-; IFS= read -r _ < "$1"; exit "$2""#,
                    "venus",
                ])
                .arg(&gate)
                .arg(code.to_string());
            state.venus = Some(
                super::PresentationProcess::start(
                    command,
                    false,
                    None,
                    super::PRESENTATION_ADMISSION_TIMEOUT,
                    &mut [],
                    &state.log,
                )
                .unwrap(),
            );
            state.venus_path = Some(accepted.clone());
            CLOSE_BEFORE_PRESENT.with(|armed| armed.set(true));
            PRESENT_EXIT_WAIT.with(|wait| wait.set(Some(ExitWait::Release(gate, code))));
            None
        } else {
            let (control_peer, original) = attach_reporting_venus(&mut state);
            drop(control_peer);
            PRESENT_EXIT_WAIT.with(|wait| wait.set(Some(ExitWait::StayAlive)));
            Some(original)
        };
        let old_pid = state.venus.as_ref().unwrap().child.id();
        #[cfg(target_os = "linux")]
        let (take_notice, expected_window) = {
            let (notices, _, take) = Notices::record_events();
            state.notices = notices;
            let mut window = state.notice_window().unwrap();
            window.unclean = !clean_exit;
            (take, window)
        };

        peer.write_all(&management::encode_server_message(&ServerMessage::Allowed).unwrap())
            .unwrap();
        let (reply, ended) = super::dispatch_control_request(
            owner_request(
                "present-race".into(),
                Action::Workspace(WorkspaceAction::Present { workspace: true }),
            ),
            &mut state,
            &inputs,
            &root,
            &root,
            ADMISSION_GENERATION,
        );
        let unused = PRESENT_EXIT_WAIT.with(std::cell::Cell::take);
        let waited = unused.is_none();
        if let Some(ExitWait::Release(gate, code)) = unused {
            release_exit_gate(state.venus.as_mut().unwrap(), &gate, code);
        }
        let pid = state.venus.as_ref().map(|venus| venus.child.id());
        let still_live = state
            .venus
            .as_mut()
            .is_some_and(|venus| !venus.has_exited().unwrap());
        drop(original);
        if let Some(mut venus) = state.venus.take() {
            let _ = venus.control.shutdown(std::net::Shutdown::Both);
            finish_presentation(&mut venus);
        }
        if exit_code.is_none() || fail_admission {
            let ControlResponse::Lifecycle(LifecycleResponse::Failure(failure)) = &reply else {
                panic!("expected Present failure, got {reply:?}");
            };
            assert_eq!(failure.code, "presentation-unavailable");
            if exit_code.is_none() {
                assert!(
                    failure
                        .detail
                        .contains("cannot signal Eon Desktop presentation")
                );
                assert_eq!(pid, Some(old_pid));
                assert!(still_live);
            } else {
                assert_eq!(pid, None);
            }
        } else {
            let ControlResponse::Lifecycle(LifecycleResponse::Runtime(info)) = &reply else {
                panic!("expected Present success, got {reply:?}");
            };
            assert_eq!(info.venus.as_deref(), selected.to_str());
            assert_eq!(info.generation, ADMISSION_GENERATION);
            assert_eq!(info.created_build, ADMISSION_GENERATION);
            assert_eq!(info.active_build, ADMISSION_GENERATION);
            assert_eq!(
                info.terminal_inventory.as_slice(),
                slice::from_ref(&inventory)
            );
            let pid = pid.unwrap();
            assert_ne!(pid, old_pid);
            peer.set_nonblocking(true).unwrap();
            assert!(matches!(sessions::tests::read_request(&mut peer),
                ClientMessage::AttachAllow { process_id, .. } if process_id == pid));
        }
        assert!(waited && !CLOSE_BEFORE_PRESENT.with(std::cell::Cell::get));
        assert!(!ended && !state.may_exit());
        assert_eq!(state.sessions.len(), 1);
        assert_eq!(state.sessions[0].inventory(), inventory);
        assert_eq!(state.sessions[0].endpoint, endpoint);
        assert_eq!(state.workspaces.as_ref().unwrap().snapshot(), layout);
        assert_eq!(
            state.venus_path.as_ref(),
            (clean_exit && !fail_admission).then_some(&accepted)
        );
        if exit_code.is_some() {
            assert_eq!(fs::read(selected.with_extension("starts")).unwrap(), b"x");
            assert!(!other.with_extension("starts").exists());
        }
        #[cfg(target_os = "linux")]
        {
            if exit_code.is_some() {
                assert_eq!(take_notice(), Some(NoticeCommand::Show(expected_window)));
            }
            if exit_code.is_some() && !fail_admission {
                assert_eq!(take_notice(), Some(NoticeCommand::Close));
            }
            assert_eq!(take_notice(), None);
        }
    }

    /// An already-exited `PresentationProcess` whose child has completed cleanly.
    fn exited_venus(log: &std::sync::Arc<DiagnosticLog>) -> super::PresentationProcess {
        ended_venus("exit 0", log)
    }

    /// An already-ended `PresentationProcess` whose shell ran `end`.
    fn ended_venus(end: &str, log: &std::sync::Arc<DiagnosticLog>) -> super::PresentationProcess {
        let mut command = Command::new("/bin/sh");
        command.args(["-c", end]);
        let mut venus = super::PresentationProcess::start(
            command,
            false,
            None,
            super::PRESENTATION_ADMISSION_TIMEOUT,
            &mut [],
            log,
        )
        .unwrap();
        finish_presentation(&mut venus);
        venus
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn detach_notice_counts_the_terminal_started_by_pair_dismissal() {
        let root = TempDir::private();
        let pair_root = TempDir::new();
        let mut inputs = crate::fixtures::inputs();
        inputs.orbit = std::env::var_os("ORBIT_BIN").unwrap().into();
        let workspace = WorkspaceSet::pending(
            root.clone(),
            root.clone(),
            Some(root.clone()),
            inputs.defaults.popups.clone(),
            |_, _| Ok(Default::default()),
            |_| Ok(()),
        )
        .unwrap();
        // The pending tab's pair, which detachment dismisses and keeps.
        let mut pair = leased_orbit(&pair_root, "exec sleep 30");
        pair.id = "terminal-2".into();
        let (notices, take_show) = crate::notification::Notices::record_shows();
        let mut state = admission_state(&root, Some(workspace), vec![pair]);
        state.venus = Some(exited_venus(&state.log));
        state.initial_child = super::InitialPane::pending(
            ["/bin/sh", "-c", "exec sleep 30"]
                .map(OsString::from)
                .to_vec(),
        );
        state.notices = notices;
        // The pending pair is a popup and not counted (EON-C18).
        assert_eq!(state.this_window().unwrap().live_terminals, Some(0));
        assert!(super::reap_presentation(&mut state, &inputs, &root).unwrap());
        let shown = take_show();
        let after = state.this_window().unwrap();
        let expected = crate::notification::NoticeWindow::new(&after);
        let tab = state.workspaces.as_ref().unwrap().snapshot().tabs[0].clone();
        stop_generation_sessions(&mut state, &root, LaunchMode::Workspace).unwrap();
        drop(state);
        assert!(!tab.pending);
        assert_eq!(tab.popups.len(), 1);
        assert_eq!(tab.selected_popup, None);
        assert_eq!(after.live_terminals, Some(2));
        assert_eq!(shown, Some(expected));
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn every_venus_end_sends_one_notice_unless_the_window_stops() {
        for (end, unclean, stopping) in [
            ("exit 0", false, None),
            ("exit 1", true, None),
            ("kill -KILL $$", true, None),
            ("exit 1", true, Some(StopReason::StopRequired)),
        ] {
            let root = TempDir::new();
            let (mut state, _peer, _) = leased_window(&root);
            let (notices, _events, commands) = Notices::record_events();
            state.notices = notices;
            state.venus = Some(ended_venus(end, &state.log));
            state.stopping = stopping;
            let mut expected = state.notice_window().unwrap();
            expected.unclean = unclean;
            let inputs = crate::fixtures::inputs();
            assert!(super::reap_presentation(&mut state, &inputs, &root).unwrap());
            let shown = stopping.is_none().then_some(NoticeCommand::Show(expected));
            assert_eq!(commands(), shown, "{end}");
            assert_eq!(commands(), None, "{end}");
        }
    }

    /// The pending tab cannot start its terminal, so closing its picker leaves none.
    #[cfg(target_os = "linux")]
    #[test]
    fn a_detach_that_ends_the_last_picker_sends_no_notice() {
        for retained in [false, true] {
            let (root, pair_root) = (TempDir::private(), TempDir::new());
            let (mut state, mut inputs) = pending_window(&root, &pair_root);
            inputs.orbit = root.join("missing-orbit");
            let _input = retained.then(|| {
                let (starts, input, ..) = sessions::tests::retained_start(&root, false);
                state.failed_starts = starts;
                input
            });
            let (notices, _events, commands) = Notices::record_events();
            state.notices = notices;
            state.venus = Some(exited_venus(&state.log));
            assert!(super::reap_presentation(&mut state, &inputs, &root).unwrap());
            assert_eq!(commands(), None, "retained={retained}");
            assert_eq!(state.failed_starts.running(), retained);
        }
    }

    /// A picker that already ended unseen still counts, until the window's end
    /// closes the notice.
    #[cfg(target_os = "linux")]
    #[test]
    fn a_failed_reload_sends_a_lone_pickers_notice_until_the_window_ends() {
        use std::io::Write;
        for ended_unseen in [false, true] {
            let (root, pair_root) = (TempDir::private(), TempDir::new());
            let (mut state, mut inputs) = pending_window(&root, &pair_root);
            (inputs.orbit, inputs.venus) = (root.join("missing-orbit"), root.join("missing-venus"));
            fs::write(root.join("config.toml"), "").unwrap();
            let (mut focus, _) = attach_reporting_venus(&mut state);
            state.venus.as_mut().unwrap().executable = inputs.venus.clone();
            focus.write_all(&focus_frame(true)).unwrap();
            let (notices, _events, commands) = Notices::record_events();
            state.notices = notices;
            let mut expected = state.notice_window().unwrap();
            expected.unclean = true;
            assert_eq!(state.this_window().unwrap().live_terminals, Some(0));
            let orbit = orbit_pid(&state.sessions[0]);
            let record = sessions::tests::record(&state.sessions[0]).to_path_buf();
            let end_picker = || {
                kill_orbit_worker(orbit);
                wait_until("picker ended", Duration::from_secs(5), || !record.exists());
            };
            if ended_unseen {
                end_picker();
            }
            let failed =
                super::reload_presentation(&mut state, &inputs, &root, &root, &inputs.venus);
            assert_eq!(failed.unwrap_err().code, "reload-rollback-failed");
            assert_eq!(commands(), Some(NoticeCommand::Show(expected)));
            assert_eq!(commands(), None);
            if !ended_unseen {
                end_picker();
            }
            let runtime = root.join("g").join(ADMISSION_GENERATION);
            fs::create_dir_all(&runtime).unwrap();
            let control = crate::control::ControlListener::bind(&runtime.join("eon.sock")).unwrap();
            let lock = super::lock_supervisor_lifecycle(&root.join("l")).unwrap();
            let (log, mode) = (std::sync::Arc::clone(&state.log), LaunchMode::Workspace);
            let g = ADMISSION_GENERATION;
            super::service(
                &inputs,
                &root,
                &lock,
                &root,
                &super::GenerationCleanup::new(&runtime, &log, None),
                &runtime,
                g,
                mode,
                &log,
                state,
                control,
                None,
                None,
                None,
            )
            .unwrap();
            assert_eq!(commands(), Some(NoticeCommand::Close));
        }
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn a_killed_windows_notice_names_the_id_that_attaches_to_it() {
        use crate::{control::ControlListener, notification::notice_text, windows};
        use std::ffi::OsStr;
        const ROOT: &str = "EON_TEST_KILLED_WINDOW_DIR";
        let Some(root) = std::env::var_os(ROOT).map(PathBuf::from) else {
            let root = TempDir::private();
            let name =
                "supervisor::tests::a_killed_windows_notice_names_the_id_that_attaches_to_it";
            let out = Command::new(std::env::current_exe().unwrap())
                .args(["--exact", name, "--nocapture"])
                .env("EON_RUNTIME_DIR", &root)
                .env(ROOT, &root)
                .output()
                .unwrap();
            let ran = String::from_utf8_lossy(&out.stdout).contains("1 passed");
            assert!(out.status.success() && ran, "{out:?}");
            return;
        };
        let (mut state, mut inputs) = running_window(&root);
        inputs.venus = root.join("venus");
        script(&inputs.venus, ADMITTED_VENUS);
        let g = current_generation(&inputs).unwrap();
        let runtime = root.join("generations").join(&g);
        prepare_runtime(&runtime).unwrap();
        super::record_launcher(&inputs, &runtime).unwrap();
        let lock = super::supervisor_lock_path(&root, &g);
        let lock = super::lock_supervisor_lifecycle(&lock).unwrap();
        let control = ControlListener::bind(&runtime.join("eon.sock")).unwrap();
        (state.created_build, state.active_build) = (g.clone(), g.clone());
        state.component_generation = g.clone();
        let (notices, _events, commands) = Notices::record_events();
        state.notices = notices;
        let _venus = attach_reporting_venus(&mut state);
        let venus = Pid::from_child(&state.venus.as_ref().unwrap().child);
        let (log, mode) = (std::sync::Arc::clone(&state.log), LaunchMode::Workspace);
        std::thread::scope(|scope| {
            let inputs = &inputs;
            let client = scope.spawn(move || {
                kill_process(venus, Signal::KILL).unwrap();
                let next = || {
                    (0..500).find_map(|_| {
                        std::thread::sleep(Duration::from_millis(10));
                        commands()
                    })
                };
                let body = match next() {
                    Some(NoticeCommand::Show(window)) => notice_text(&window, true).1,
                    other => format!("{other:?}"),
                };
                let id = body.split(['`', ' ']).find(|word| word.starts_with("w-"));
                let attached = id.map(|id| windows::attach_window(inputs, Some(OsStr::new(id))));
                let closed = next();
                // The service ends before any assertion can fail.
                windows::stop_window(inputs, OsStr::new("w-default"), None, true).unwrap();
                (body, attached, closed)
            });
            super::service(
                inputs,
                &root,
                &lock,
                &root,
                &super::GenerationCleanup::new(&runtime, &log, None),
                &runtime,
                &g,
                mode,
                &log,
                state,
                control,
                None,
                None,
                None,
            )
            .unwrap();
            let (body, attached, closed) = client.join().unwrap();
            let id = &g[..11];
            assert_eq!(
                body,
                format!(
                    "1 terminal still runs. Run `eon window attach w-{id}` to return. Log: `eon report` there."
                )
            );
            assert!(matches!(attached, Some(Ok(0))), "{attached:?}");
            assert_eq!(closed, Some(NoticeCommand::Close));
        });
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn detach_notice_confirm_asks_only_while_detached() {
        let root = TempDir::new();
        let (mut state, _peer, _) = leased_window(&root);
        let (notices, events, commands) = Notices::record_events();
        state.notices = notices;
        let window = state.notice_window().unwrap();
        events.send(NoticeEvent::Confirm).unwrap();
        assert!(!notice_answer(&mut state, &root, LaunchMode::Workspace));
        assert_eq!(commands(), Some(NoticeCommand::Confirm(window)));
        assert_eq!(commands(), None);
        state.venus = Some(exited_venus(&state.log));
        events.send(NoticeEvent::Confirm).unwrap();
        assert!(!notice_answer(&mut state, &root, LaunchMode::Workspace));
        assert_eq!(commands(), None);
        assert!(!state.notices.has_pending_event());
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn detach_notice_quit_stops_a_busy_terminal_without_confirming() {
        let root = TempDir::new();
        let (mut state, peer, _, tombstone) =
            leased_window_at(&root, 1, TerminationReason::ExplicitStop);
        let (notices, events, commands) = Notices::record_events();
        state.notices = notices;
        state.attention = Some(crate::attention::Attention::new(true));
        let attention = state.attention.as_ref().unwrap();
        assert!(attention.is_busy(&state.sessions[0], None, Instant::now()));
        events.send(NoticeEvent::Quit).unwrap();
        let orbit = sessions::tests::answer(&peer, vec![ServerMessage::Stopped(tombstone)]);
        assert!(notice_answer(&mut state, &root, LaunchMode::Workspace));
        assert_eq!(orbit.join().unwrap(), [ClientMessage::Stop]);
        assert_eq!(commands(), None);
        assert_eq!(state.stopping, Some(StopReason::StopRequired));
        assert!(state.sessions.is_empty());
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn detach_notice_quit_reports_a_failed_stop_and_keeps_stopping() {
        let root = TempDir::new();
        let (mut state, peer, _, _) = leased_window_at(&root, 1, TerminationReason::NaturalExit);
        let (notices, events, commands) = Notices::record_events();
        state.notices = notices;
        let window = state.notice_window().unwrap();
        events.send(NoticeEvent::Quit).unwrap();
        let failure = ServerMessage::Failure(orbit_protocol::management::Failure {
            code: FailureCode::InvalidRequest,
            detail: "injected stop failure".into(),
        });
        let orbit = sessions::tests::answer(&peer, vec![failure]);
        assert!(!notice_answer(&mut state, &root, LaunchMode::Workspace));
        assert_eq!(orbit.join().unwrap(), [ClientMessage::Stop]);
        assert_eq!(commands(), Some(NoticeCommand::Failure(window)));
        assert_eq!(commands(), None);
        assert_eq!(state.stopping, Some(StopReason::StopRequired));
        assert!(!state.may_exit());
    }

    #[test]
    fn detach_at_pane_capacity_keeps_pending_tab_and_reattaches() {
        use orbit_protocol::management::{
            self, ClientMessage, ServerMessage, TerminationReason::NaturalExit,
        };
        use std::io::Write;

        let root = TempDir::private();
        let mut inputs = crate::fixtures::inputs();
        inputs.venus = root.join("fake-venus");
        script(&inputs.venus, ADMITTED_VENUS);
        let (first, mut peer1, _) = sessions::tests::tombstoned_session(&root, 1, NaturalExit);
        let (second, mut peer2, _) = sessions::tests::tombstoned_session(&root, 2, NaturalExit);
        let s1 = Session {
            id: first.id.clone(),
            endpoint: first.endpoint.clone(),
        };
        let mut workspace = WorkspaceSet::with_recovered_sessions(
            root.clone(),
            root.clone(),
            Some(root.clone()),
            vec![(1, s1)],
            inputs.defaults.popups.clone(),
        )
        .unwrap();
        let new_session = Action::Workspace(WorkspaceAction::NewWorkspace {
            name: None,
            focus: true,
        });
        workspace
            .dispatch(
                "new-session",
                None,
                new_session,
                |_, _| Ok(Default::default()),
                |_| Ok(()),
            )
            .unwrap();
        assert_eq!(workspace.pairs().next().unwrap().0, second.id);
        workspace.exhaust_pane_ids();
        let (before, before_all) = (workspace.snapshot(), workspace.snapshots());
        assert!(before.tabs[0].pending && before_all.len() == 2);

        let mut state = admission_state(&root, Some(workspace), vec![first, second]);
        #[cfg(target_os = "linux")]
        let take_show = {
            let (notices, take_show) = crate::notification::Notices::record_shows();
            state.notices = notices;
            take_show
        };
        state.venus = Some(exited_venus(&state.log));

        // Exhausted pane IDs before dismissal preserve whole-window topology (and an individual
        // `capacity` refusal keeps that refused pending tab intact, whereas `terminal-start`
        // cleanup may stop the pair and remove the unstartable tab per EON-C18).
        assert_eq!(
            super::reap_presentation(&mut state, &inputs, &root),
            Ok(true)
        );
        assert!(state.venus.is_none() && state.stopping.is_none() && !state.may_exit());
        assert_eq!(state.sessions.len(), 2);
        assert_eq!(state.workspaces.as_ref().unwrap().snapshot(), before);
        assert_eq!(state.workspaces.as_ref().unwrap().snapshots(), before_all);
        #[cfg(target_os = "linux")]
        assert_eq!(
            take_show(),
            Some(crate::notification::NoticeWindow::new(
                &state.this_window().unwrap()
            ))
        );

        let allowed = management::encode_server_message(&ServerMessage::Allowed).unwrap();
        let present = |state: &mut SupervisorState, peers: [&mut UnixStream; 2]| {
            for peer in &peers {
                (&**peer).write_all(&allowed).unwrap();
            }
            let req = owner_request(
                super::request_id(),
                Action::Workspace(WorkspaceAction::Present { workspace: true }),
            );
            let (reply, ended) = super::dispatch_control_request(
                req,
                state,
                &inputs,
                &root,
                &root,
                ADMISSION_GENERATION,
            );
            assert!(
                !ended
                    && matches!(
                        reply,
                        super::ControlResponse::Lifecycle(super::LifecycleResponse::Runtime(_))
                    ),
                "{reply:?}"
            );
            let pid = state.venus.as_ref().unwrap().child.id();
            for peer in peers {
                // Nonblocking read fails at once if Present skipped AttachAllow.
                peer.set_nonblocking(true).unwrap();
                let request = sessions::tests::read_request(peer);
                peer.set_nonblocking(false).unwrap();
                assert!(
                    matches!(request, ClientMessage::AttachAllow { process_id, .. } if process_id == pid)
                );
            }
        };
        let stop_venus = |state: &mut SupervisorState| {
            let mut venus = state.venus.take().unwrap();
            let _ = venus.control.shutdown(std::net::Shutdown::Both);
            finish_presentation(&mut venus);
        };

        // Reattach after detach, and across the Present-over-exited-Venus race.
        present(&mut state, [&mut peer1, &mut peer2]);
        assert_eq!(state.workspaces.as_ref().unwrap().snapshots(), before_all);
        stop_venus(&mut state);
        state.venus = Some(exited_venus(&state.log));
        present(&mut state, [&mut peer1, &mut peer2]);
        assert_eq!(state.workspaces.as_ref().unwrap().snapshot(), before);
        stop_venus(&mut state);

        // Any workspace Failure during session-end reaping also leaves the supervisor alive.
        state
            .sessions
            .push(sessions::tests::tombstoned_session(&root, 99, NaturalExit).0);
        super::reconcile(&mut state, &inputs, &root);
        assert_eq!(state.sessions.len(), 2);
        assert_eq!(state.workspaces.as_ref().unwrap().snapshot(), before);
        let logs = read_logs(&root.join("logs"));
        assert!(
            logs.contains(
                "Cannot dismiss pending tab (capacity): session exhausted pane identities"
            ),
            "{logs}"
        );
        assert!(
            logs.contains("Cannot update workspace after terminal exit (unknown-terminal):"),
            "{logs}"
        );
        assert!(!logs.contains("Orbit did not answer in time"), "{logs}");
    }

    #[test]
    fn hiding_files_keeps_startup_and_sends_the_leave_once_ready() {
        use eon_workspace_protocol::current::Response;

        let (root, pair_root) = (TempDir::private(), TempDir::new());
        let (mut state, inputs) = pending_window(&root, &pair_root);
        let marker = crate::pair::marker(&state.sessions[0].endpoint);
        crate::pair::quick_search_requested(
            &marker,
            crate::pair::INITIAL_REQUEST,
            Some(Instant::now()),
        )
        .unwrap();
        let pending = marker.with_extension("quick.initial.pending");
        state.initial_child = super::InitialPane::pending(
            ["/bin/sh", "-c", "exec sleep 30"]
                .map(OsString::from)
                .to_vec(),
        );
        state.pair_dispatches.run(
            crate::pair::Switch::LeaveQuickSearch,
            None,
            0,
            marker.clone(),
            &state.log,
        );
        let reply = dismiss_picker(&mut state, &inputs, &root);
        let pending_at_reply = pending.exists();
        let starting_at_reply =
            crate::pair::quick_search_state(&marker, Instant::now(), &state.log);
        let leave_at_reply =
            crate::pair::drive_leave(&mut state.sessions[0], Instant::now(), &state.log);
        assert!(
            pending_at_reply && pending.exists(),
            "the hide reply cleared the startup ticket"
        );
        assert_eq!(starting_at_reply, (true, true));
        assert_eq!(leave_at_reply, Some(crate::pair::LeaveStep::Wait));
        assert!(crate::pair::leave_pending(&marker));
        fs::write(&marker, crate::pair::INITIAL_REQUEST).unwrap();
        assert_eq!(
            crate::pair::drive_leave(&mut state.sessions[0], Instant::now(), &state.log),
            Some(crate::pair::LeaveStep::Send)
        );
        assert!(!pending.exists());
        stop_generation_sessions(&mut state, &root, LaunchMode::Workspace).unwrap();
        let super::ControlResponse::Workspace(reply) = reply else {
            panic!("hide returned a lifecycle reply");
        };
        assert!(
            matches!(&reply, Response::Snapshot(snapshot) if snapshot.tabs[0].selected_popup.is_none()),
            "{reply:?}"
        );
    }

    /// A pending first pane, as an Update restores a picker window with no
    /// command or after a retryable pre-spawn failure on t1 past a held
    /// terminal-1, runs as another terminal and owns the window's exit status (EON-C15).
    #[test]
    fn a_pending_first_pane_past_a_held_terminal_1_owns_the_exit_status() {
        for retry_with_command in [false, true] {
            let (root, pair_root) = (TempDir::private(), TempDir::new());
            let (mut state, mut inputs) = pending_window(&root, &pair_root);
            let go = root.join("go");
            let script =
                format!("for i in $(seq 1500); do [ -e {go:?} ] && exit 7; sleep 0.02; done");
            let held = root.join("orbit.sock.record");
            fs::write(&held, b"").unwrap();
            if retry_with_command {
                inputs.defaults.shell.command = ["sh", "-c", "exit 99"].map(String::from).into();
                state.initial_child =
                    super::InitialPane::pending(["sh", "-c", &script].map(OsString::from).to_vec());
                let real_orbit = std::mem::replace(&mut inputs.orbit, root.join("missing-orbit"));
                let pick = owner_request(
                    "pick-fail".into(),
                    Action::Workspace(WorkspaceAction::SetTabDirectory {
                        tab: "t1".into(),
                        directory: root.as_os_str().as_encoded_bytes().to_vec(),
                    }),
                );
                let _ = super::dispatch_control_request(
                    pick,
                    &mut state,
                    &inputs,
                    &root,
                    &root,
                    ADMISSION_GENERATION,
                );
                state.settle_initial_reservation();
                inputs.orbit = real_orbit;
            } else {
                inputs.defaults.shell.command = ["sh".into(), "-c".into(), script].into();
                state.initial_child = super::InitialPane::restored(Vec::new(), true, false);
            }
            let reply = dismiss_picker(&mut state, &inputs, &root);
            let first = state.sessions.last().unwrap().id.clone();
            let ours = state.initial_child.is(&first);
            fs::write(&go, b"").unwrap();
            let _ = eon_test_support::poll_until(
                "initial pane exited",
                Duration::from_secs(30),
                |_| {
                    reap_finished_sessions(&mut state, &inputs, &root);
                    state.initial_status.ok_or("pending")
                },
            );
            fs::remove_file(held).unwrap();
            stop_generation_sessions(&mut state, &root, LaunchMode::Workspace).unwrap();
            drop((root, pair_root));
            assert!(
                ours && first != "terminal-1",
                "retry={retry_with_command}: {reply:?}"
            );
            assert_eq!(state.initial_status, Some(7), "retry={retry_with_command}");
        }
    }

    #[test]
    fn pick_after_recovery_reclaims_hosts_that_exited_while_files_was_open() {
        pick_after_recovery(255, "gone", true);
    }

    #[test]
    fn capacity_keeps_unconfirmed_records_and_reclaims_reused_pids() {
        pick_after_recovery(255, "locked", false);
        for (count, state) in [
            (256, "alive"),
            (255, "alive"),
            (256, "unreadable"),
            (255, "unreadable"),
            (256, "reused"),
            (255, "reused"),
        ] {
            pick_after_recovery(count, state, true);
        }
        for state in ["alive", "unreadable", "gone", "reused"] {
            pick_after_recovery(256, state, false);
        }
    }

    fn pick_after_recovery(count: usize, state: &str, files: bool) {
        use sessions::tests::{
            OrbitSessions, UNREADABLE, held_records, release_host, retained_hosts,
        };
        let root = TempDir::private();
        let mut parent = Some(if state == "gone" && files {
            retained_hosts(&root, count)
        } else {
            held_records(&root, count)
        });
        let generation = ADMISSION_GENERATION;
        let (recovered, pair) = sessions::recover_sessions(
            &root,
            LaunchMode::Workspace,
            generation,
            None,
            Instant::now() + SESSION_CLEANUP_TIMEOUT,
        )
        .unwrap();
        assert!(recovered.is_empty() && !pair);
        let _claim = (state == "locked").then(|| {
            let file = crate::private_file::create(&root.join("terminal-256.sock.record")).unwrap();
            file.try_lock().unwrap();
            file
        });
        if state == "locked" || state == "reused" && count == 256 {
            sessions::tests::reuse_first_pid(&root);
        }
        UNREADABLE.set(state == "unreadable");
        let mut inputs = crate::fixtures::inputs();
        inputs.orbit = std::env::var_os("ORBIT_BIN").unwrap().into();
        inputs.defaults.shell.command = vec!["cat".into()];
        let log = DiagnosticLog::open_in(Ok(root.join("logs")), generation, "eon");
        let mut owned = OrbitSessions::default();
        let mut operate = |op| {
            apply_session_operation(
                &inputs,
                &root,
                &log,
                generation,
                &mut owned.sessions,
                &mut sessions::FailedStarts::default(),
                &mut Default::default(),
                &mut Default::default(),
                &mut Sockets::default(),
                op,
                PairStart::Later,
                None,
                None,
            )
        };
        if !files && state == "gone" {
            release_host(parent.take().unwrap());
        }
        let registry = crate::session_registry::Registry::in_test_directory(root.join("registry"));
        let registration = registry.create(None).unwrap();
        let opened = WorkspaceSet::registered_pending(
            Some(registry),
            registration,
            crate::workspace::IdAllocator::new(root.clone(), 0).unwrap(),
            root.clone(),
            Some(root.clone()),
            inputs.defaults.popups.clone(),
            files,
            |_, _| {
                Ok(crate::managed_environment::PreparedCommand {
                    argv: vec!["cat".into()],
                    listener: None,
                })
            },
            &mut operate,
        );
        let full = matches!(state, "alive" | "unreadable");
        if count == 256 && full {
            UNREADABLE.set(false);
            release_host(parent.unwrap());
            assert!(opened.err().unwrap().contains("capacity"));
            assert!(owned.sessions.is_empty());
            return;
        }
        let (mut workspace, unpaired) = opened.unwrap();
        assert!(unpaired.is_none());
        if !files {
            if let Some(parent) = parent {
                release_host(parent);
            }
            assert_eq!(workspace.pane_sessions().len(), 1);
            assert_eq!(owned.sessions.len(), 1);
            return;
        }
        assert!(workspace.initial_tab_pending());
        if state == "gone" || count == 256 {
            release_host(parent.take().unwrap());
        } else if state == "reused" {
            sessions::tests::reuse_first_pid(&root);
        }
        let pick = Action::Workspace(WorkspaceAction::SetTabDirectory {
            tab: "t1".into(),
            directory: root.as_os_str().as_encoded_bytes().to_vec(),
        });
        let result = workspace.dispatch("pick", None, pick, |_, _| unreachable!(), operate);
        UNREADABLE.set(false);
        if let Some(parent) = parent {
            release_host(parent);
        }
        let old = if full {
            assert!(result.unwrap_err().detail.contains("capacity"));
            assert!(workspace.initial_tab_pending());
            assert_eq!(owned.sessions.len(), 1);
            assert!(sessions::pending_pair_marker(&owned.sessions[0].endpoint).exists());
            count
        } else {
            result.unwrap();
            assert_eq!(owned.sessions.len(), 2);
            if state == "reused" && count == 255 {
                count - 1
            } else {
                0
            }
        };
        let records = fs::read_dir(&root)
            .unwrap()
            .flatten()
            .filter(|entry| entry.path().extension().is_some_and(|ext| ext == "record"))
            .count();
        assert_eq!(records, old + owned.sessions.len());
    }

    /// A fresh window whose pending tab's Files picker is a real Orbit run,
    /// and inputs that start real Orbit runs.
    fn pending_window(root: &Path, pair_root: &Path) -> (SupervisorState, crate::Inputs) {
        let mut inputs = crate::fixtures::inputs();
        inputs.orbit = std::env::var_os("ORBIT_BIN").unwrap().into();
        let workspace = WorkspaceSet::pending(
            root.to_owned(),
            root.to_owned(),
            Some(root.to_owned()),
            inputs.defaults.popups.clone(),
            |_, _| Ok(Default::default()),
            |_| Ok(()),
        )
        .unwrap();
        let mut files = leased_orbit(pair_root, "exec sleep 30");
        files.id = workspace.pairs().next().unwrap().0.to_owned();
        (admission_state(root, Some(workspace), vec![files]), inputs)
    }

    /// Dismisses the pending tab's picker through the supervisor.
    fn dismiss_picker(
        state: &mut SupervisorState,
        inputs: &crate::Inputs,
        root: &Path,
    ) -> super::ControlResponse {
        let target = eon_workspace_protocol::current::PopupTarget {
            tab: "t1".into(),
            instance: "u1".into(),
        };
        let request = owner_request("dismiss-files".into(), Action::DismissPopup(target));
        super::dispatch_control_request(request, state, inputs, root, root, ADMISSION_GENERATION).0
    }

    /// Kills a test-owned Orbit's worker, which sends Orbit down its failure
    /// path: it removes its Live record and exits without a result.
    fn kill_worker(session: &sessions::RunningSession) {
        kill_orbit_worker(orbit_pid(session));
    }

    fn kill_orbit_worker(orbit: i32) {
        let worker = children(orbit)
            .into_iter()
            .find(|pid| program(*pid).ends_with(b"eon-orbit-worker"))
            .expect("Orbit runs its worker");
        kill_process(Pid::from_raw(worker).unwrap(), Signal::KILL).unwrap();
    }

    #[cfg(target_os = "linux")]
    fn children(pid: i32) -> Vec<i32> {
        fs::read_to_string(format!("/proc/{pid}/task/{pid}/children"))
            .unwrap()
            .split_whitespace()
            .map(|pid| pid.parse().unwrap())
            .collect()
    }

    /// The program `pid` runs: its first argument on Linux, its executable
    /// path on macOS. Empty once the process is gone.
    #[cfg(target_os = "linux")]
    fn program(pid: i32) -> Vec<u8> {
        let arguments = fs::read(format!("/proc/{pid}/cmdline")).unwrap_or_default();
        arguments.split(|byte| *byte == 0).next().unwrap().to_vec()
    }

    #[test]
    fn a_terminal_whose_stop_fails_during_a_close_ends_or_stays_only_in_its_tab() {
        let roots = [TempDir::new(), TempDir::new(), TempDir::new()];
        let mut sessions = roots
            .iter()
            .map(|root| leased_orbit(root, "exec sleep 30"))
            .collect::<Vec<_>>();
        sessions[1].id = "terminal-2".into();
        sessions[2].id = "terminal-3".into();
        let mut state = admission_state(&roots[0], None, sessions);
        let sessions = &mut state.sessions;
        // A dead worker sends Orbit down its failure path, which removes its
        // Live record and publishes no result: the run reconciles as ended.
        let first_orbit_log = sessions[0].orbit_log.clone().unwrap();
        let ready = crate::pair::marker(&sessions[0].endpoint);
        crate::pair::quick_search_requested(&ready, crate::pair::INITIAL_REQUEST, None).unwrap();
        let pending = ready.with_extension("quick.initial.pending");
        fs::write(&ready, b"").unwrap();
        kill_worker(&sessions[0]);
        let record = sessions::tests::record(&sessions[0]);
        wait_until("Orbit kept its Live record", Duration::from_secs(5), || {
            !record.exists()
        });
        assert_eq!(
            stop_owned_session(sessions, "terminal-1", &state.log),
            Ok(Some(1))
        );
        assert_eq!(sessions.len(), 2);
        assert!(!pending.exists(), "dead Orbit left a pending fzf request");
        assert!(!ready.exists(), "dead Orbit left an fzf ready marker");
        let owner_loss = read_logs(&roots[0].join("logs"));
        assert!(
            owner_loss.lines().any(|line| {
                line.contains("terminal terminal-1 ended without a terminal result (Orbit status 137); Orbit exited without publishing a terminal result")
                    && line.ends_with(&format!("; Orbit log: {}", first_orbit_log.display()))
            }),
            "{owner_loss}"
        );

        // A record that no longer validates leaves the stopped run
        // unreconcilable: the close fails and the terminal stays tracked.
        // Only the tracked id is renamed, so its Orbit log still says terminal-1.
        let second_orbit_log = sessions[0].orbit_log.clone().unwrap();
        let record = sessions::tests::record(&sessions[0]).to_path_buf();
        fs::set_permissions(&record, fs::Permissions::from_mode(0o644)).unwrap();
        let error = stop_owned_session(sessions, "terminal-2", &state.log).unwrap_err();
        assert!(
            error.ends_with(&format!("; Orbit log: {}", second_orbit_log.display())),
            "{error}"
        );
        assert_eq!(sessions.len(), 2);
        let inputs = crate::fixtures::inputs();
        for _ in 0..2 {
            reap_finished_sessions(&mut state, &inputs, &roots[0]);
        }
        assert_eq!(state.sessions.len(), 2);
        let log = read_logs(&roots[0].join("logs"));
        assert_eq!(
            log.matches("terminal terminal-2 stays in its tab after a failed stop")
                .count(),
            1
        );
        assert_eq!(
            stop_owned_session(&mut state.sessions, "terminal-3", &state.log),
            Ok(None)
        );
        fs::set_permissions(&record, fs::Permissions::from_mode(0o600)).unwrap();
    }

    #[test]
    fn a_close_stops_its_terminals_together_and_keeps_only_the_unended() {
        // Each child ignores SIGHUP, so its Orbit waits out the 500 ms grace
        // before SIGKILL (ORB-C12): stopped one at a time, the seven healthy
        // terminals the close names would take 3.5 seconds.
        let roots = (0..9).map(|_| TempDir::new()).collect::<Vec<_>>();
        let mut sessions = roots
            .iter()
            .map(|root| leased_orbit(root, "trap '' HUP; exec sleep 30"))
            .collect::<Vec<_>>();
        for (number, session) in sessions.iter_mut().enumerate() {
            session.id = format!("terminal-{}", number + 1);
        }
        let log = DiagnosticLog::open_in(Ok(roots[0].join("logs")), "g1-test", "eon");
        // A record that no longer validates leaves terminal-4 unreconcilable.
        let record = sessions::tests::record(&sessions[3]).to_path_buf();
        fs::set_permissions(&record, fs::Permissions::from_mode(0o644)).unwrap();
        // The close leaves terminal-2 alone; terminal-10 does not exist.
        let ids = [
            "terminal-9",
            "terminal-8",
            "terminal-7",
            "terminal-6",
            "terminal-5",
        ]
        .into_iter()
        .chain(["terminal-4", "terminal-10", "terminal-3", "terminal-1"])
        .map(String::from)
        .collect::<Vec<_>>();

        let started = Instant::now();
        let (ended, errors) =
            stop_owned_sessions(&mut sessions, &ids, &log, SESSION_CLEANUP_TIMEOUT);
        let elapsed = started.elapsed();
        assert!(
            elapsed < Duration::from_millis(2500),
            "the close's stops ran one at a time: {elapsed:?}"
        );
        assert_eq!(
            ended,
            [
                "terminal-9",
                "terminal-8",
                "terminal-7",
                "terminal-6",
                "terminal-5"
            ]
            .into_iter()
            .chain(["terminal-3", "terminal-1"])
            .map(|id| (id.to_owned(), None))
            .collect::<Vec<_>>()
        );
        assert_eq!(errors.len(), 2, "{errors:?}");
        assert_eq!(
            errors[0],
            "terminal terminal-10 is missing from the supervisor"
        );
        assert!(errors[1].starts_with("terminal-4: "), "{errors:?}");
        // The terminals that stay keep their order.
        assert_eq!(
            sessions
                .iter()
                .map(|session| session.id.as_str())
                .collect::<Vec<_>>(),
            ["terminal-2", "terminal-4"]
        );
        assert_eq!(
            stop_owned_session(&mut sessions, "terminal-2", &log),
            Ok(None)
        );
        fs::set_permissions(&record, fs::Permissions::from_mode(0o600)).unwrap();
    }

    #[test]
    fn a_close_waits_for_unreconciled_ends_within_one_shared_bound() {
        let roots = (0..3).map(|_| TempDir::new()).collect::<Vec<_>>();
        let mut guard = sessions::tests::OrbitSessions::default();
        for (number, root) in roots.iter().enumerate() {
            guard.sessions.push(leased_orbit(root, "exec sleep 30"));
            guard.sessions[number].id = format!("terminal-{}", number + 1);
        }
        let log = DiagnosticLog::open_in(Ok(roots[0].join("logs")), "g1-test", "eon");
        // Two runs whose cleanup never completes: each could hold the close
        // for the whole bound by itself.
        guard.stall(0);
        guard.stall(2);
        let sessions = &mut guard.sessions;
        let ids = ["terminal-1", "terminal-2", "terminal-3"].map(String::from);

        let started = Instant::now();
        let (ended, errors) = stop_owned_sessions(sessions, &ids, &log, SESSION_CLEANUP_TIMEOUT);
        let elapsed = started.elapsed();
        assert!(
            elapsed < SESSION_CLEANUP_TIMEOUT + Duration::from_millis(1500),
            "the close waited past its one shared bound: {elapsed:?}"
        );
        assert_eq!(ended, [("terminal-2".to_owned(), None)]);
        assert_eq!(errors.len(), 2, "{errors:?}");
        assert!(errors[0].starts_with("terminal-1: "), "{errors:?}");
        assert!(errors[1].starts_with("terminal-3: "), "{errors:?}");
        assert_eq!(
            sessions
                .iter()
                .map(|session| session.id.as_str())
                .collect::<Vec<_>>(),
            ["terminal-1", "terminal-3"]
        );
    }

    #[test]
    fn a_terminal_whose_own_exit_cannot_be_reconciled_stays_only_in_its_tab() {
        let roots = std::array::from_fn::<_, 5, _>(|_| TempDir::new());
        let [go, go4, go5] = [0, 3, 4].map(|i| roots[i].join("go"));
        let wait_cmd = |path: &Path, body: &str| {
            format!(
                "while [ ! -e '{}' ]; do sleep 0.02; done; {body}",
                path.display()
            )
        };
        let mut sessions = vec![
            leased_orbit(&roots[0], &wait_cmd(&go, "exit 7")),
            leased_orbit(&roots[1], "exec sleep 30"),
            leased_orbit(&roots[2], "exec sleep 30"),
            leased_orbit(&roots[3], &wait_cmd(&go4, "exit 9")),
            leased_orbit(&roots[4], &wait_cmd(&go5, "sleep 0.2; exit 11")),
        ];
        for (index, session) in sessions.iter_mut().enumerate().skip(1) {
            session.id = format!("terminal-{}", index + 1);
        }
        // A closed lease whose run still holds its Live record leaves the end
        // pending without stalling the reap loop, until teardown finishes or
        // the cleanup deadline expires.
        for session in &sessions[2..] {
            sessions::tests::close_lease(session);
        }
        // The terminal exits on its own, never sent Stop, and its final record
        // then no longer validates.
        let orbit = orbit_pid(&sessions[0]);
        fs::write(&go, "").unwrap();
        wait_until("Orbit never exited", Duration::from_secs(5), || {
            crate::platform::process(orbit.cast_unsigned())
                .unwrap()
                .expect("Orbit was reaped")
                .ended
        });
        let record = sessions::tests::record(&sessions[0]).to_path_buf();
        let record3 = sessions::tests::record(&sessions[2]).to_path_buf();
        let record4 = sessions::tests::record(&sessions[3]).to_path_buf();
        let record5 = sessions::tests::record(&sessions[4]).to_path_buf();
        fs::set_permissions(&record, fs::Permissions::from_mode(0o644)).unwrap();
        let mut state = admission_state(&roots[0], None, sessions);
        let inputs = crate::fixtures::inputs();
        let first = Instant::now();
        reap_finished_sessions(&mut state, &inputs, &roots[0]);
        let first_elapsed = first.elapsed();
        assert!(
            first_elapsed < Duration::from_millis(100),
            "first reap blocked for {first_elapsed:?}"
        );
        let after_first = Instant::now();
        reap_finished_sessions_at(
            &mut state,
            &inputs,
            &roots[0],
            after_first + SESSION_CLEANUP_TIMEOUT - Duration::from_secs(1),
        );
        assert_eq!(state.sessions.len(), 5);
        let log = || read_logs(&roots[0].join("logs"));
        let notes = |id: &str| {
            log()
                .matches(&format!(
                    "terminal {id} stays in its tab until its end reconciles"
                ))
                .count()
        };
        assert_eq!(notes("terminal-1"), 1);
        assert_eq!(notes("terminal-3"), 0);
        assert_eq!(notes("terminal-4"), 0);
        assert_eq!(notes("terminal-5"), 0);
        // Closing a pane whose end is Pending still confirms it within the close bound.
        fs::write(&go5, "").unwrap();
        assert_eq!(
            stop_owned_session(&mut state.sessions, "terminal-5", &state.log),
            Ok(Some(11))
        );
        assert!(!record5.exists());
        assert_eq!(state.sessions.len(), 4);

        // A slow session that finishes before the deadline cleans up cleanly with no failure note.
        fs::write(&go4, "").unwrap();
        wait_until(
            "slow terminal-4 never reconciled",
            Duration::from_secs(5),
            || {
                reap_finished_sessions(&mut state, &inputs, &roots[0]);
                !state
                    .sessions
                    .iter()
                    .any(|session| session.id == "terminal-4")
            },
        );
        assert!(!record4.exists());
        assert!(log().contains("terminal terminal-4 ended with status 9"));
        assert_eq!(notes("terminal-4"), 0);

        // Once the cleanup deadline elapses, the stalled terminal's failure is
        // noted once without blocking, and a later close skips waiting for it.
        let expired = after_first + SESSION_CLEANUP_TIMEOUT;
        for _ in 0..2 {
            let retry = Instant::now();
            reap_finished_sessions_at(&mut state, &inputs, &roots[0], expired);
            assert!(retry.elapsed() < Duration::from_secs(1));
        }
        assert_eq!(state.sessions.len(), 3);
        assert_eq!(notes("terminal-3"), 1);
        let close = Instant::now();
        assert!(stop_owned_session(&mut state.sessions, "terminal-3", &state.log).is_err());
        assert!(close.elapsed() < Duration::from_secs(1));
        assert_eq!(state.sessions.len(), 3);

        // Once the record validates again, a later reap ends the terminal.
        fs::set_permissions(&record, fs::Permissions::from_mode(0o600)).unwrap();
        reap_finished_sessions(&mut state, &inputs, &roots[0]);
        assert_eq!(state.sessions.len(), 2);
        assert_eq!(state.initial_status, Some(7));
        kill_worker(&state.sessions[1]);
        wait_until(
            "the pending end never reconciled",
            Duration::from_secs(5),
            || {
                reap_finished_sessions(&mut state, &inputs, &roots[0]);
                state.sessions.len() == 1
            },
        );
        assert!(!record3.exists());
        assert_eq!(state.sessions[0].id, "terminal-2");
        assert_eq!(
            stop_owned_session(&mut state.sessions, "terminal-2", &state.log),
            Ok(None)
        );
    }

    #[test]
    fn orbit_stderr_is_logged_and_owner_loss_names_the_file() {
        let root = TempDir::new();
        let launcher = root.join("orbit-with-stderr");
        script(
            &launcher,
            "#!/bin/sh\nprintf '%s\\n' 'orbit test diagnostic' >&2\nexec \"$ORBIT_BIN\" \"$@\"\n",
        );
        let session = sessions::tests::leased_orbit_with_program(&root, "exec sleep 30", &launcher);
        let orbit = orbit_pid(&session);
        let orbit_logs = root.join("launch-logs/orbit");
        let orbit_log = orbit_logs.join(format!(
            "g1-00000000000000000000000000000001-terminal-1-{}.log",
            session.run_id()
        ));
        assert_eq!(session.orbit_log.as_ref(), Some(&orbit_log));
        // A supervisor that recovers the run rebuilds its log path.
        sessions::tests::release_lease(session);
        let (sessions, _) = sessions::recover_sessions(
            &root,
            LaunchMode::Workspace,
            "g1-00000000000000000000000000000001",
            Some(&orbit_logs),
            Instant::now() + SESSION_CLEANUP_TIMEOUT,
        )
        .unwrap_or_else(|error| panic!("recover {}: {error}", orbit_log.display()));
        assert_eq!(sessions[0].orbit_log.as_ref(), Some(&orbit_log));
        kill_orbit_worker(orbit);
        let mut state = admission_state(&root, None, sessions);
        let inputs = crate::fixtures::inputs();
        let deadline = std::time::Instant::now() + std::time::Duration::from_secs(5);
        while !state.sessions.is_empty() {
            assert!(std::time::Instant::now() < deadline, "Orbit never exited");
            reap_finished_sessions(&mut state, &inputs, &root);
            std::thread::sleep(std::time::Duration::from_millis(10));
        }

        let stderr = fs::read_to_string(&orbit_log).unwrap();
        assert!(stderr.contains("orbit test diagnostic\n"), "{stderr}");
        assert_eq!(
            fs::metadata(&orbit_log).unwrap().permissions().mode() & 0o777,
            0o600
        );
        let supervisor_log = fs::read_dir(root.join("logs"))
            .unwrap()
            .map(|entry| fs::read_to_string(entry.unwrap().path()).unwrap())
            .collect::<String>();
        let failure = supervisor_log
            .lines()
            .find(|line| line.contains("Orbit exited without publishing a terminal result"))
            .expect("the supervisor recorded Orbit's owner loss");
        assert!(
            failure.ends_with(&format!("; Orbit log: {}", orbit_log.display())),
            "{failure}"
        );
    }

    #[test]
    fn a_generation_stop_that_loses_orbit_names_its_log() {
        let root = TempDir::new();
        let session = leased_orbit(&root, "exec sleep 30");
        let orbit_log = session.orbit_log.clone().unwrap();
        kill_worker(&session);
        let mut state = admission_state(&root, None, vec![session]);

        let error = stop_generation_sessions(&mut state, &root, LaunchMode::Workspace).unwrap_err();
        assert!(
            error.contains("terminal-1: terminal owner exited without completing Stop")
                && error.ends_with(&format!("; Orbit log: {}", orbit_log.display())),
            "{error}"
        );
        assert!(state.stopping.is_some());
        let supervisor_log = fs::read_dir(root.join("logs"))
            .unwrap()
            .map(|entry| entry.unwrap().path())
            .filter(|path| path.is_file())
            .map(|path| fs::read_to_string(path).unwrap())
            .collect::<String>();
        assert_eq!(
            supervisor_log
                .lines()
                .filter(|line| {
                    line.contains("terminal terminal-1 ended without a terminal result (Orbit status 137); Orbit exited without publishing a terminal result")
                        && line.ends_with(&format!("; Orbit log: {}", orbit_log.display()))
                })
                .count(),
            1,
            "{supervisor_log}"
        );
    }

    fn advice_peer(
        root: &Path,
        inputs: &crate::Inputs,
        id: &'static str,
        fail: bool,
    ) -> impl FnOnce() -> usize + use<> {
        use super::{lock_supervisor_lifecycle, supervisor_lock_path};
        use crate::control::{Incoming, failure, read_client, stop_failure};
        use crate::generation::tests::{bind_private_socket, fixture_runtime_reply};
        use eon_workspace_protocol::stop::{Reply, encode_reply};
        use std::io::Write;

        let dir = root.join("generations").join(id);
        super::prepare_runtime(&dir).unwrap();
        super::record_launcher(inputs, &dir).unwrap();
        let lock = lock_supervisor_lifecycle(&supervisor_lock_path(root, id)).unwrap();
        let socket = dir.join("eon.sock");
        let listener = bind_private_socket(&socket);
        let build = current_generation(inputs).unwrap();
        let runtime =
            fixture_runtime_reply(id, ((&build, &build), Some("test"), true, true, false));
        let (done, finished) = std::sync::mpsc::channel();
        let peer = std::thread::spawn(move || {
            let mut stops = 0;
            loop {
                let mut client = read_client(listener.accept().unwrap().0).unwrap();
                let encoded;
                let reply = match client.incoming {
                    Err(_) if finished.try_recv().is_ok() => return stops,
                    Err(_) => continue,
                    Ok(Incoming::Request(_)) => &runtime,
                    Ok(Incoming::Stop(generation)) => {
                        assert_eq!(generation, id);
                        stops += 1;
                        let result = if fail && stops == 1 {
                            stop_failure(failure("stop-failed", "injected cleanup failure"))
                        } else {
                            Reply::Stopped {
                                generation,
                                terminals: vec![],
                            }
                        };
                        encoded = encode_reply(&result).unwrap();
                        &encoded
                    }
                };
                client.stream.write_all(reply).unwrap();
            }
        });
        move || {
            done.send(()).unwrap();
            drop(UnixStream::connect(socket).unwrap());
            drop(lock);
            peer.join().unwrap()
        }
    }

    #[test]
    fn printed_window_commands() {
        use crate::generation::InventoryInspection;
        use crate::windows::{self, Window, select_routed_window};
        use std::ffi::OsStr;

        const A: &str = "g1-0123456789abcdef0123456789abcdef";
        const B: &str = "g1-0123456889abcdef0123456789abcdef";
        const TEST: &str = "supervisor::tests::printed_window_commands";
        const COMMAND: &str = "EON_TEST_PRINTED_COMMAND";
        let old = crate::fixtures::inputs();
        let mut new = crate::fixtures::inputs();
        new.assembly = b"second-build";
        if let Ok(command) = std::env::var(COMMAND) {
            if command == "quit" {
                assert_eq!(windows::quit(&old, false, &[]).unwrap(), 1);
            } else {
                let args = command.strip_prefix("eon window stop ").unwrap();
                let (id, gen_id) = args
                    .split_once(" --generation ")
                    .map_or((args, None), |(id, g)| (id, Some(OsStr::new(g))));
                let status = windows::stop_window(&new, OsStr::new(id), gen_id, false).unwrap();
                eprintln!("status={status}");
            }
            return;
        }

        let mut failures = Vec::new();
        for independent in [false, true] {
            let base = TempDir::private();
            let window = base.join("w/abcd1234");
            let root: &Path = if independent { &window } else { &base };
            let a = advice_peer(root, &old, A, independent);
            let b = advice_peer(root, &new, B, false);
            let answers = base.join("answers");
            fs::write(&answers, "yes\nyes\n").unwrap();
            let run = |command: &str| {
                let output = Command::new(std::env::current_exe().unwrap())
                    .args(["--exact", TEST, "--nocapture"])
                    .env("EON_RUNTIME_DIR", &base)
                    .env(COMMAND, command)
                    .stdin(fs::File::open(&answers).unwrap())
                    .output()
                    .unwrap();
                assert!(output.status.success(), "{output:?}");
                String::from_utf8(output.stderr).unwrap()
            };
            let (mut state, _peer, _) = leased_window(&base);
            state.component_generation = A.into();
            state.active_build = current_generation(&old).unwrap();
            state.created_build.clone_from(&state.active_build);
            let command = if independent {
                let error = run(&format!("eon window stop w-abcd1234 --generation {A}"));
                assert!(error.contains("injected cleanup failure"), "{error}");
                state.window = Some("w-abcd1234".into());
                state.stopping = Some(StopReason::StopRequired);
                let request = owner_request(super::request_id(), Action::CreateColumn);
                let refusal =
                    super::admit_request(Principal::Owner, &request, &state, A).unwrap_err();
                let retry = refusal.detail.split('`').nth(1).unwrap();
                let notice = crate::notification::failure_text(&state.notice_window().unwrap()).1;
                if notice.split('`').nth(1) != Some(retry) {
                    failures.push(format!("retry {retry} differs from {notice}"));
                }
                retry.to_owned()
            } else {
                let body =
                    crate::notification::notice_text(&state.notice_window().unwrap(), true).1;
                let command = body.split('`').nth(1).unwrap_or_default();
                let id = command.strip_prefix("eon window attach ").unwrap_or("");
                let inspect = || InventoryInspection::workspace(None);
                for (name, inputs) in [("attach A", &old), ("attach B", &new)] {
                    let selected = select_routed_window(inputs, &base, id, inspect());
                    if !matches!(selected, Ok((Window::Default(g) | Window::Other(g), _)) if g == A)
                    {
                        failures.push(format!("{name}: {body}"));
                    }
                }
                let listing = run("quit");
                let row = listing.lines().find(|s| s.starts_with("window w-default "));
                row.unwrap().split_once("; ").unwrap().1.to_owned()
            };
            let result = run(&command);
            let stops = (a(), b());
            let asked = result.matches("[y/N]").count();
            let expected = (1 + usize::from(independent), 0);
            if stops != expected || asked != 1 || !result.contains("status=0") {
                failures.push(format!("{command}: {stops:?} {result}"));
            }
        }
        assert!(failures.is_empty(), "{failures:#?}");
    }

    /// After a failed Stop, Eon names the window by its durable ID, never
    /// `default`, which another build's `eon` takes as its own window, and
    /// eonbase names its own Stop.
    #[test]
    fn stop_incomplete_names_the_command_that_stops_this_window() {
        use super::{LaunchMode, stop_incomplete};
        let generation = "g1-0123456789abcdef0123456789abcdef";
        assert_eq!(
            stop_incomplete(LaunchMode::Workspace, None, generation),
            "window cleanup is incomplete; retry `eon window stop w-g1-0123456789abcdef0123456789abcdef`"
        );
        assert_eq!(
            stop_incomplete(LaunchMode::Workspace, Some("w-abcd1234"), generation),
            "window cleanup is incomplete; retry `eon window stop w-abcd1234 --generation g1-0123456789abcdef0123456789abcdef`"
        );
        let limit = eon_workspace_protocol::current::MAX_DETAIL_BYTES;
        let window = Some("w-abcd1234");
        let error =
            super::scoped_close_failure("close-failed", window, generation, &"x".repeat(limit));
        assert_eq!(error.detail.len(), limit);
        let retry = stop_incomplete(LaunchMode::Workspace, window, generation);
        assert!(error.detail.starts_with(&retry), "{}", error.detail);
        assert_eq!(
            stop_incomplete(LaunchMode::Terminal, None, generation),
            format!("generation cleanup is incomplete; retry `eonbase stop {generation}`")
        );
    }

    /// A pending pair's command carries the runtime's launch flags only for
    /// the packaged Files, the startup flags only for the window's first pair,
    /// and the DDS client ID its screen switches use (EON-C18).
    #[test]
    fn pair_commands_carry_quick_start_marker_and_client_id_only_for_packaged_files() {
        let session = crate::workspace::Session {
            id: "terminal-2".into(),
            endpoint: "/runtime/g1/terminal-2.sock".into(),
        };
        let id = crate::pair::client_id(&session.endpoint);
        let marker = crate::pair::marker(&session.endpoint);
        assert_eq!(marker, Path::new("/runtime/g1/terminal-2.quick"));
        let animation = crate::managed_environment::StartupAnimation {
            enabled: true,
            style: "wave".into(),
            duration_seconds: 3,
        };
        let text = |argv: Vec<OsString>| {
            argv.into_iter()
                .map(|argument| argument.into_string().unwrap())
                .collect::<Vec<_>>()
        };
        let tail = [
            "--eon-quick-marker".to_owned(),
            marker.to_str().unwrap().to_owned(),
            "--client-id".to_owned(),
            id.to_string(),
        ];
        let files = || vec![OsString::from("eon-files")];
        assert_eq!(
            text(
                pair_command(files(), true, &session, PairStart::Fresh(Some(&animation))).unwrap()
            ),
            [
                &[
                    "eon-files",
                    "--eon-anima",
                    "wave",
                    "3",
                    "--eon-notice",
                    "/runtime/g1/eon.sock",
                    "--eon-quick"
                ][..],
                &tail.iter().map(String::as_str).collect::<Vec<_>>(),
            ]
            .concat()
        );
        assert_eq!(
            text(pair_command(files(), true, &session, PairStart::Fresh(None)).unwrap()),
            [
                &[
                    "eon-files",
                    "--eon-notice",
                    "/runtime/g1/eon.sock",
                    "--eon-quick"
                ][..],
                &tail.iter().map(String::as_str).collect::<Vec<_>>(),
            ]
            .concat()
        );
        assert_eq!(
            text(pair_command(files(), false, &session, PairStart::Later).unwrap()),
            [
                &["eon-files"][..],
                &tail.iter().map(String::as_str).collect::<Vec<_>>(),
            ]
            .concat()
        );
        // A test fixture's stand-in Files command runs exactly as given.
        let replaced = vec![OsString::from("my-files"), OsString::from("--flag")];
        assert_eq!(
            pair_command(replaced.clone(), true, &session, PairStart::Fresh(None)).unwrap(),
            replaced
        );
    }

    /// Workspace recovery retains a confirmed Files run regardless of the
    /// pending marker; terminal-mode recovery stops a pending pair (EON-C18).
    #[cfg(target_os = "linux")]
    #[test]
    fn recovery_keeps_workspace_pickers_and_settles_terminal_mode_pairs() {
        for (mode, pending) in [
            (LaunchMode::Workspace, true),
            (LaunchMode::Workspace, false),
            (LaunchMode::Terminal, true),
            (LaunchMode::Terminal, false),
        ] {
            let root = TempDir::new();
            let mut session = leased_orbit(&root, "exec sleep 30");
            let endpoint = session.endpoint.clone();
            let marker = sessions::pending_pair_marker(&endpoint);
            sessions::mark_pending_pair(&endpoint).unwrap();
            // A commit clears the marker through the supervisor, and a failed
            // first pane restores it.
            let inputs = crate::fixtures::inputs();
            let log = DiagnosticLog::open_in(Ok(root.join("logs")), "g1-test", "eon");
            let mut owned = vec![session];
            let mark = |owned: &mut Vec<sessions::RunningSession>, pending| {
                apply_session_operation(
                    &inputs,
                    &root,
                    &log,
                    "g1-00000000000000000000000000000001",
                    owned,
                    &mut sessions::FailedStarts::default(),
                    &mut Default::default(),
                    &mut Default::default(),
                    &mut Sockets::default(),
                    crate::workspace::SessionOperation::MarkPair {
                        session: "terminal-1".into(),
                        pending,
                    },
                    PairStart::Later,
                    None,
                    None,
                )
            };
            // Fails when a marker that cannot be cleared is reported as
            // cleared, which lets the workspace commit a tab that a recovery
            // would then read as pending (eon-0nn1p.4).
            fs::remove_file(&marker).unwrap();
            fs::create_dir(&marker).unwrap();
            fs::write(marker.join("held"), b"").unwrap();
            let error = mark(&mut owned, false).unwrap_err();
            assert!(
                error.contains("cannot clear pending pair marker"),
                "{error}"
            );
            assert!(marker.is_dir());
            fs::remove_dir_all(&marker).unwrap();
            mark(&mut owned, true).unwrap();
            assert!(marker.is_file());
            mark(&mut owned, false).unwrap();
            assert!(!marker.exists());
            session = owned.pop().unwrap();
            if pending {
                sessions::mark_pending_pair(&endpoint).unwrap();
            }
            let stale = sessions::pending_pair_marker(&root.join("terminal-9.sock"));
            sessions::mark_pending_pair(&root.join("terminal-9.sock")).unwrap();
            let ready = crate::pair::marker(&endpoint);
            let abandoned = root.join("orbit.quick.12-345-1.pending");
            let foreign = root.join("orbit.quick.extra.pending");
            for path in [&ready, &abandoned, &foreign] {
                fs::write(path, b"").unwrap();
            }
            sessions::tests::release_lease(session);
            let (mut recovered, pair) = sessions::recover_sessions(
                &root,
                mode,
                "g1-00000000000000000000000000000001",
                None,
                Instant::now() + SESSION_CLEANUP_TIMEOUT,
            )
            .unwrap_or_else(|error| {
                panic!(
                    "recover {} with pending={pending}: {error}",
                    endpoint.display()
                )
            });
            let stopped = pending && mode == LaunchMode::Terminal;
            assert_eq!(pair, stopped);
            assert!(!marker.exists());
            assert!(!stale.exists());
            assert!(!abandoned.exists());
            assert!(foreign.exists());
            assert_eq!(ready.exists(), !stopped);
            if stopped {
                assert!(recovered.is_empty());
                assert!(!endpoint.exists());
            } else {
                assert_eq!(recovered.len(), 1);
                assert_eq!(recovered[0].id, "terminal-1");
                assert_eq!(
                    stop_owned_session(&mut recovered, "terminal-1", &log),
                    Ok(None)
                );
            }
        }
    }

    #[test]
    fn startup_snapshot_transfer_uses_the_admission_deadline() {
        use eon_workspace_protocol::current::{
            Column, Pane, PopupGeometry, Response, Snapshot, Tab, encode_response,
        };
        use std::time::{Duration, Instant};

        let root = TempDir::new();
        let snapshot = Snapshot {
            checkpoint_failure: None,
            recovery: None,
            focus: None,
            input_lock: crate::fixtures::input_lock(),
            input_locked: false,
            released_shortcuts: Default::default(),
            generation: "g1-00000000000000000000000000000001".into(),
            created_build: "g1-00000000000000000000000000000001".into(),
            active_build: "g1-00000000000000000000000000000001".into(),
            workspace: "s1".into(),
            active_workspace: "s1".into(),
            workspaces: vec![eon_workspace_protocol::current::WorkspaceInfo {
                id: "s1".into(),
                persistent_id: Some(format!("ps-{:048x}", 1)),
                registration_error: None,
                name: None,
                tab_count: 64,
                attention: None,
                recency: 0,
            }],
            active_tab: "t1".into(),
            geometry: PopupGeometry {
                side_margin: 8.0,
                vertical_margin: 4.0,
            },
            entries: Vec::new(),
            tabs: (1..=64)
                .map(|number| Tab {
                    inert: false,
                    id: format!("t{number}"),
                    directory: vec![b'/'; 4096],
                    pending: false,
                    selected_pane: Some(format!("p{number}")),
                    selected_popup: None,
                    columns: vec![Column {
                        panes: vec![Pane {
                            stopped_reason: None,
                            label: format!("p{number}"),
                            pinned_name: None,
                            tag: None,
                            id: format!("p{number}"),
                            session: format!("terminal-{number}"),
                            endpoint: format!("/runtime/orbit-{number}.sock").into_bytes(),
                            live: true,
                            attention: None,
                        }],
                        expanded: format!("p{number}"),
                    }],
                    popups: Vec::new(),
                    attention_rollup: None,
                })
                .collect(),
            codex_quota: None,
            claude_quota: None,
            google_quota: None,
            google_quota_failure: None,
            codex_quota_failure: None,
            claude_quota_failure: None,
            running: None,
            busy: None,
            sidebar: eon_workspace_protocol::current::Sidebar::Open,
            attention_queue: Vec::new(),
        };
        let expected = encode_response(&Response::Snapshot(snapshot.clone())).unwrap();
        let received = root.join("snapshot");
        let log = DiagnosticLog::open_in(Ok(root.join("logs")), "g1-test", "eon");
        let mut command = Command::new("/bin/sh");
        command.args([
            "-c",
            "sleep 0.6; dd bs=\"$1\" count=1 iflag=fullblock of=\"$2\" status=none || exit; printf ready-v1; exec cat >/dev/null",
            "venus",
        ]).arg(expected.len().to_string()).arg(&received);
        let process = super::PresentationProcess::start(
            command,
            true,
            Some(snapshot.clone()),
            Duration::from_secs(2),
            &mut [],
            &log,
        )
        .unwrap();
        assert_eq!(fs::read(received).unwrap(), expected);
        drop(process);

        let mut command = Command::new("/bin/sh");
        command.args(["-c", "exec sleep 10"]);
        let started = Instant::now();
        let error = super::PresentationProcess::start(
            command,
            true,
            Some(snapshot),
            Duration::from_millis(300),
            &mut [],
            &log,
        )
        .err()
        .unwrap();
        assert_eq!(
            error,
            "cannot admit Eon Desktop presentation: Venus was not ready within 300ms"
        );
        assert!(started.elapsed() < Duration::from_secs(1));
        let log = fs::read_dir(root.join("logs"))
            .unwrap()
            .next()
            .unwrap()
            .unwrap()
            .path();
        assert!(
            fs::read_to_string(log)
                .unwrap()
                .contains("Eon Desktop exited: signal: 9 (SIGKILL)")
        );
    }

    #[test]
    fn diagnostic_log_keeps_presentation_stderr_and_exit_signal() {
        let root = TempDir::new();
        let log = DiagnosticLog::open_in(Ok(root.join("logs")), "g1-test", "eon");
        let mut command = Command::new("/bin/sh");
        command.args([
            "-c",
            "echo \"panicked: backtrace=$RUST_BACKTRACE\" >&2; kill -KILL $$",
        ]);
        let mut process = super::PresentationProcess::start(
            command,
            false,
            None,
            Duration::from_secs(2),
            &mut [],
            &log,
        )
        .unwrap();
        wait_until("presentation did not exit", Duration::from_secs(5), || {
            process.exited().unwrap().is_some()
        });
        drop(process);
        let path = fs::read_dir(root.join("logs"))
            .unwrap()
            .next()
            .unwrap()
            .unwrap()
            .path();
        let text = fs::read_to_string(path).unwrap();
        let backtrace = std::env::var("RUST_BACKTRACE").unwrap_or_else(|_| "1".into());
        let output = text
            .find(&format!("panicked: backtrace={backtrace}\n"))
            .expect(&text);
        let exit = text
            .find("Eon Desktop exited: signal: 9 (SIGKILL)")
            .expect(&text);
        assert!(text.contains("Eon Desktop started: pid "), "{text}");
        assert!(output < exit, "{text}");
        assert_eq!(text.matches("Eon Desktop exited").count(), 1, "{text}");
    }

    fn terminal_presentation(
        background_opacity: f32,
        background_blur: bool,
    ) -> crate::managed_environment::TerminalConfig {
        crate::managed_environment::TerminalConfig {
            background_opacity,
            background_blur,
            ..crate::fixtures::inputs().defaults.terminal
        }
    }

    #[test]
    fn bar_launch_preserves_each_selector_and_explicit_empty() {
        let inputs = crate::fixtures::inputs();
        let mut bar = inputs.defaults.bar();
        let args = |bar: &crate::managed_environment::Bar| {
            venus_command(
                &inputs,
                &inputs.venus,
                Path::new("/config"),
                Path::new("/runtime.sock"),
                LaunchMode::Workspace,
                &inputs.defaults.terminal,
                bar,
                "eon",
                true,
                true,
                true,
                true,
            )
            .get_args()
            .map(OsString::from)
            .collect::<Vec<_>>()
        };
        bar.widgets = vec!["clock".into(), "google_quota:A,B:C:7d".into(), "ram".into()];
        let actual = args(&bar);
        let items = actual
            .windows(2)
            .filter(|pair| pair[0] == "--bar-item")
            .map(|pair| pair[1].to_str().unwrap())
            .collect::<Vec<_>>();
        assert_eq!(items, ["clock", "google_quota:A,B:C:7d", "ram"]);
        assert!(
            !actual
                .iter()
                .any(|arg| arg == "--bar-empty" || arg == "--bar-items")
        );
        bar.widgets.clear();
        let actual = args(&bar);
        assert_eq!(actual.iter().filter(|arg| *arg == "--bar-empty").count(), 1);
        assert!(!actual.iter().any(|arg| arg == "--bar-item"));
    }

    #[test]
    fn version_badge_uses_supervising_product_and_visibility_at_each_launch() {
        let mut inputs = crate::fixtures::inputs();
        inputs.version = "9.8.7-alpha.2+proof";
        let root = TempDir::new();
        let launch_input = |inputs: &crate::Inputs, mode: LaunchMode, flag: &str| {
            let parsed = crate::managed_environment::ParsedConfig::read(&root).unwrap();
            let command = venus_command(
                inputs,
                &inputs.venus,
                &root,
                Path::new("/runtime.sock"),
                mode,
                &inputs.defaults.terminal,
                &window_bar(mode, &parsed, inputs).unwrap(),
                "eon",
                true,
                true,
                true,
                true,
            );
            let args = command.get_args().collect::<Vec<_>>();
            args.windows(2)
                .filter(|args| args[0] == flag)
                .map(|args| args[1].to_owned())
                .collect::<Vec<_>>()
        };
        for (source, widgets, visible) in [
            (
                "",
                "codex_quota_5h,codex_quota_7d,claude_quota_5h,claude_quota_7d,claude_quota_scoped,cpu,ram,disk,clock,version",
                true,
            ),
            (
                "[bar]\nwidgets = ['cpu', 'codex_quota_5h']\n",
                "cpu,codex_quota_5h",
                false,
            ),
            ("[bar]\nwidgets = []\n", "", false),
            // Last, so the release-stage checks below see a visible version.
            (
                "[bar]\nwidgets = ['clock', 'version', 'ram']\n",
                "clock,version,ram",
                true,
            ),
        ] {
            fs::write(root.join("config.toml"), source).unwrap();
            assert_eq!(
                launch_input(&inputs, LaunchMode::Workspace, "--bar-item"),
                if widgets.is_empty() {
                    Vec::<&str>::new()
                } else {
                    widgets.split(',').collect()
                }
            );
            let versions = launch_input(&inputs, LaunchMode::Workspace, "--eon-version");
            if visible {
                assert_eq!(
                    launch_input(&inputs, LaunchMode::Workspace, "--eon-release-stage"),
                    ["alpha"]
                );
                assert_eq!(versions, [inputs.version]);
            } else {
                assert!(versions.is_empty());
                assert!(
                    launch_input(&inputs, LaunchMode::Workspace, "--eon-release-stage").is_empty()
                );
            }
            for flag in [
                "--bar-item",
                "--bar-empty",
                "--eon-version",
                "--eon-release-stage",
            ] {
                assert!(launch_input(&inputs, LaunchMode::Terminal, flag).is_empty());
            }
            // The Eon icon reaches every workspace window, whatever the widgets, as the opaque
            // path Eon supplied.
            assert!(launch_input(&inputs, LaunchMode::Workspace, "--eon-icon").is_empty());
            let mut iconic = crate::fixtures::inputs();
            iconic.icon = Some("/fixture/eon-icon.rgba".into());
            assert_eq!(
                launch_input(&iconic, LaunchMode::Workspace, "--eon-icon"),
                ["/fixture/eon-icon.rgba"]
            );
            assert!(launch_input(&iconic, LaunchMode::Terminal, "--eon-icon").is_empty());
        }
        for (stage, expected) in [
            (crate::ReleaseStage::Alpha, "alpha"),
            (crate::ReleaseStage::Beta, "beta"),
            (crate::ReleaseStage::Stable, "stable"),
        ] {
            inputs.release_stage = stage;
            assert_eq!(
                launch_input(&inputs, LaunchMode::Workspace, "--eon-release-stage"),
                [expected]
            );
        }
        fs::write(
            root.join("config.toml"),
            "[bar]\nwidgets = ['gpu']\ngpu_interval_seconds = 45\n",
        )
        .unwrap();
        assert_eq!(
            launch_input(&inputs, LaunchMode::Workspace, "--bar-item"),
            ["gpu"]
        );
        assert_eq!(
            launch_input(&inputs, LaunchMode::Workspace, "--gpu-interval-seconds"),
            ["45"]
        );
        assert!(launch_input(&inputs, LaunchMode::Terminal, "--gpu-interval-seconds").is_empty());
        fs::write(root.join("config.toml"), "[bar]\nwidgets = []\n").unwrap();
        assert!(launch_input(&inputs, LaunchMode::Workspace, "--gpu-interval-seconds").is_empty());
        // Load levels and the disk path reach Venus with the chip they belong to, and never a
        // terminal window. `~` names the supervisor's HOME.
        let levels = |inputs: &crate::Inputs, mode| {
            [
                "--ram-notice-percent",
                "--ram-warning-percent",
                "--ram-critical-percent",
                "--cpu-notice-percent",
                "--cpu-warning-percent",
                "--cpu-critical-percent",
                "--cpu-average-seconds",
                "--cpu-temperature-warning-celsius",
                "--cpu-temperature-critical-celsius",
                "--disk-notice-percent",
                "--disk-warning-percent",
                "--disk-critical-percent",
                "--disk-path",
            ]
            .map(|flag| {
                launch_input(inputs, mode, flag)
                    .first()
                    .map_or_else(String::new, |value| value.to_str().unwrap().to_owned())
            })
        };
        let home = crate::managed_environment::nonempty_environment_path("HOME").unwrap();
        assert!(home.is_absolute());
        let home = home.to_str().unwrap();
        fs::write(root.join("config.toml"), "").unwrap();
        assert_eq!(
            levels(&inputs, LaunchMode::Workspace),
            [
                "60", "75", "90", "60", "75", "90", "30", "85", "95", "60", "75", "90", home
            ]
        );
        fs::write(
            root.join("config.toml"),
            "[bar]\nwidgets = ['ram']\nram_notice_percent = 1\nram_warning_percent = 1\nram_critical_percent = 1\n",
        )
        .unwrap();
        assert_eq!(
            levels(&inputs, LaunchMode::Workspace),
            ["1", "1", "1", "", "", "", "", "", "", "", "", "", ""]
        );
        fs::write(
            root.join("config.toml"),
            "[bar]\nwidgets = ['cpu']\ncpu_notice_percent = 100\ncpu_critical_percent = 100\ncpu_warning_percent = 100\ncpu_average_seconds = 600\ncpu_temperature_warning_celsius = 30\ncpu_temperature_critical_celsius = 120\n",
        )
        .unwrap();
        assert_eq!(
            levels(&inputs, LaunchMode::Workspace),
            [
                "", "", "", "100", "100", "100", "600", "30", "120", "", "", "", ""
            ]
        );
        for (path, measured) in [
            ("~/work/eon", format!("{home}/work/eon")),
            ("/srv/data", "/srv/data".to_owned()),
        ] {
            fs::write(
                root.join("config.toml"),
                format!(
                    "[bar]\nwidgets = ['disk']\ndisk_notice_percent = 1\ndisk_warning_percent = 1\n\
                     disk_critical_percent = 100\ndisk_path = '{path}'\n"
                ),
            )
            .unwrap();
            assert_eq!(
                levels(&inputs, LaunchMode::Workspace),
                [
                    "", "", "", "", "", "", "", "", "", "1", "1", "100", &measured
                ],
                "{path}"
            );
        }
        assert_eq!(
            levels(&inputs, LaunchMode::Terminal),
            ["", "", "", "", "", "", "", "", "", "", "", "", ""]
        );
        for (chip, warning, expected) in [
            ("cpu", 95, ["60", "95", "95"]),
            ("ram", 50, ["50", "50", "90"]),
            ("disk", 92, ["60", "92", "92"]),
        ] {
            fs::write(
                root.join("config.toml"),
                format!("[bar]\nwidgets = ['{chip}']\n{chip}_warning_percent = {warning}\n"),
            )
            .unwrap();
            let actual = ["notice", "warning", "critical"].map(|tier| {
                launch_input(
                    &inputs,
                    LaunchMode::Workspace,
                    &format!("--{chip}-{tier}-percent"),
                )[0]
                .to_string_lossy()
                .into_owned()
            });
            assert_eq!(actual, expected, "{chip}");
        }
        inputs.defaults.bar_widgets = &["ram", "clock"];
        fs::write(root.join("config.toml"), "[bar]\nunknown = true\n").unwrap();
        assert_eq!(
            launch_input(&inputs, LaunchMode::Workspace, "--bar-item"),
            ["ram", "clock"]
        );
        for source in [
            "[bar]\nwidgets = ['future_gpu']\n",
            "[bar]\nwidgets = ['RAM']\n",
        ] {
            fs::write(root.join("config.toml"), source).unwrap();
            assert_eq!(
                launch_input(&inputs, LaunchMode::Workspace, "--bar-item"),
                Vec::<&str>::new()
            );
        }
        // Known names are checked where the bar launches; malformed input fails every read.
        for (source, error, every_read) in [
            (
                "[bar]\nwidgets = ['ram', 'ram']\n",
                "repeats \"ram\"",
                false,
            ),
            ("[bar]\nwidgets = [1]\n", "invalid type", true),
            ("[bar]\nwidgets = 'ram'\n", "invalid type", true),
            (
                "[bar]\nram_warning_percent = 0\n",
                "bar.ram_warning_percent must be from 1 through 100",
                false,
            ),
            (
                "[bar]\nram_critical_percent = 101\n",
                "bar.ram_critical_percent must be from 1 through 100",
                false,
            ),
            (
                "[bar]\nram_warning_percent = 95\nram_critical_percent = 90\n",
                "must not be below bar.ram_warning_percent",
                false,
            ),
            (
                "[bar]\ncpu_warning_percent = 256\n",
                "bar.cpu_warning_percent must be from 1 through 100",
                false,
            ),
            (
                "[bar]\ncpu_average_seconds = 1\n",
                "bar.cpu_average_seconds must be from 2 through 600",
                false,
            ),
            (
                "[bar]\ncpu_average_seconds = 65538\n",
                "bar.cpu_average_seconds must be from 2 through 600",
                false,
            ),
            ("[bar]\ncpu_warning_percent = -1\n", "invalid value", true),
            ("[bar]\ncpu_average_seconds = 2.5\n", "invalid type", true),
            (
                "[bar]\ndisk_warning_percent = 0\n",
                "bar.disk_warning_percent must be from 1 through 100",
                false,
            ),
            (
                "[bar]\ndisk_critical_percent = 101\n",
                "bar.disk_critical_percent must be from 1 through 100",
                false,
            ),
            (
                "[bar]\ndisk_warning_percent = 96\ndisk_critical_percent = 90\n",
                "bar.disk_critical_percent must not be below bar.disk_warning_percent",
                false,
            ),
            (
                "[bar]\ndisk_path = 'work'\n",
                "bar.disk_path must be ~, absolute, or start with ~/",
                false,
            ),
            (
                "[bar]\ndisk_path = \"/data\\u0000x\"\n",
                "bar.disk_path must not contain NUL",
                false,
            ),
            ("[bar]\ndisk_path = 1\n", "invalid type", true),
        ] {
            fs::write(root.join("config.toml"), source).unwrap();
            let parsed = crate::managed_environment::ParsedConfig::read(&root);
            assert_eq!(parsed.is_err(), every_read, "{source:?}");
            let failure = parsed
                .as_ref()
                .map_err(Clone::clone)
                .and_then(|parsed| window_bar(LaunchMode::Workspace, parsed, &inputs))
                .unwrap_err();
            assert!(failure.contains(error), "{source:?}: {failure}");
            if let Ok(parsed) = &parsed {
                assert!(window_bar(LaunchMode::Terminal, parsed, &inputs).is_ok());
            }
        }
    }

    fn read_terminal(
        root: &Path,
        defaults: &crate::Defaults,
    ) -> Result<crate::managed_environment::TerminalConfig, String> {
        crate::managed_environment::ParsedConfig::read(root)?.terminal_presentation(defaults)
    }

    #[test]
    fn configured_typography_reaches_both_product_launches() {
        let inputs = crate::fixtures::inputs();
        let root = TempDir::new();
        fs::write(
            root.join("config.toml"),
            r#"
[terminal]
font_family = "DejaVu Sans Mono"
font_fallbacks = ["DejaVu Sans", "Symbols Nerd Font Mono"]
font_size = 20.5
line_height = 1.5
columns = 100
rows = 30
"#,
        )
        .unwrap();
        for mode in [LaunchMode::Workspace, LaunchMode::Terminal] {
            for explicit in [None, Some("Fixture UI Sans"), Some("DejaVu Sans")] {
                let mut terminal = read_terminal(&root, &inputs.defaults).unwrap();
                if let Some(fam) = explicit {
                    terminal.ui_font_family = fam.into();
                }
                let command = venus_command(
                    &inputs,
                    &inputs.venus,
                    &root,
                    Path::new("/orbit.sock"),
                    mode,
                    &terminal,
                    &inputs.defaults.bar(),
                    "eon",
                    true,
                    true,
                    true,
                    true,
                );
                let args = command
                    .get_args()
                    .map(|value| value.to_str().unwrap())
                    .collect::<Vec<_>>();
                assert!(args.windows(14).any(|w| w
                    == [
                        "--font-family",
                        "DejaVu Sans Mono",
                        "--font-fallback",
                        "DejaVu Sans",
                        "--font-fallback",
                        "Symbols Nerd Font Mono",
                        "--font-size",
                        "20.5",
                        "--line-height",
                        "1.5",
                        "--columns",
                        "100",
                        "--rows",
                        "30",
                    ]));
                assert!(!args.iter().any(|a| a.starts_with("--ui-font-")));
                let envs: std::collections::HashMap<_, _> = command
                    .get_envs()
                    .map(|(k, v)| (k.to_str().unwrap(), v.and_then(|v| v.to_str())))
                    .collect();
                assert_eq!(
                    envs.get("EON_VENUS_UI_FONT_DEFAULT"),
                    Some(&Some("Fixture UI Sans"))
                );
                let want = (explicit == Some("DejaVu Sans")).then_some("DejaVu Sans");
                assert_eq!(envs.get("EON_VENUS_UI_FONT_FAMILY"), Some(&want));
            }
        }
    }

    #[test]
    fn configured_cursor_tail_reaches_both_product_launches() {
        let inputs = crate::fixtures::inputs();
        let root = TempDir::new();
        for value in ["random", "preset:ice", "custom:#12ABCF"] {
            fs::write(
                root.join("config.toml"),
                format!(
                    "[terminal]\ncursor_trail_color = '{value}'\ncursor_trail_duration = 2.5\n"
                ),
            )
            .unwrap();
            let terminal = read_terminal(&root, &inputs.defaults).unwrap();

            for mode in [LaunchMode::Workspace, LaunchMode::Terminal] {
                let command = venus_command(
                    &inputs,
                    &inputs.venus,
                    &root,
                    Path::new("/runtime.sock"),
                    mode,
                    &terminal,
                    &inputs.defaults.bar(),
                    "eon",
                    true,
                    true,
                    true,
                    true,
                );
                let args = command.get_args().collect::<Vec<_>>();
                assert!(
                    args.windows(2)
                        .any(|pair| pair == ["--cursor-trail-color", value]),
                    "cursor color did not reach Venus"
                );
                assert!(
                    args.windows(2)
                        .any(|pair| pair == ["--cursor-trail-duration-v1", "2.5"])
                );
            }
        }

        for (source, expected) in [
            ("", "2"),
            ("[terminal]\ncursor_trail_duration = 3.0\n", "3"),
            ("[terminal]\ncursor_trail_duration = 0\n", "0"),
        ] {
            fs::write(root.join("config.toml"), source).unwrap();
            let mut defaults = crate::fixtures::inputs().defaults;
            defaults.terminal.cursor_trail_duration = Some(2.0);
            let terminal = read_terminal(&root, &defaults).unwrap();
            for mode in [LaunchMode::Workspace, LaunchMode::Terminal] {
                let command = venus_command(
                    &inputs,
                    &inputs.venus,
                    &root,
                    Path::new("/runtime.sock"),
                    mode,
                    &terminal,
                    &inputs.defaults.bar(),
                    "eon",
                    true,
                    true,
                    true,
                    true,
                );
                let args = command.get_args().collect::<Vec<_>>();
                assert!(
                    args.windows(2)
                        .any(|pair| pair == ["--cursor-trail-duration-v1", expected])
                );
            }
        }

        fs::write(root.join("config.toml"), "").unwrap();
        let terminal = read_terminal(&root, &inputs.defaults).unwrap();

        assert!(
            venus_command(
                &inputs,
                &inputs.venus,
                &root,
                Path::new("/runtime.sock"),
                LaunchMode::Workspace,
                &terminal,
                &inputs.defaults.bar(),
                "eon",
                true,
                true,
                true,
                true,
            )
            .get_args()
            .all(|argument| argument != "--cursor-trail-color")
        );
    }

    #[test]
    fn padding_color_configuration_reaches_each_launch() {
        let inputs = crate::fixtures::inputs();
        let root = TempDir::new();
        for value in [
            None,
            Some("extend"),
            Some("extend-always"),
            Some("background"),
        ] {
            fs::write(
                root.join("config.toml"),
                value.map_or_else(String::new, |v| {
                    format!("[terminal]\npadding_color = \"{v}\"\n")
                }),
            )
            .unwrap();
            let terminal = read_terminal(&root, &inputs.defaults).unwrap();
            for mode in [LaunchMode::Workspace, LaunchMode::Terminal] {
                let command = venus_command(
                    &inputs,
                    &inputs.venus,
                    &root,
                    Path::new("/runtime.sock"),
                    mode,
                    &terminal,
                    &inputs.defaults.bar(),
                    "eon",
                    true,
                    true,
                    true,
                    true,
                );
                assert!(
                    command
                        .get_args()
                        .collect::<Vec<_>>()
                        .windows(2)
                        .any(|pair| pair == ["--padding-color", value.unwrap_or("extend")])
                );
            }
        }
        for value in [
            "\"bad\"",
            "true",
            "3",
            "\"Extend\"",
            "\"extend\"\npadding_color = \"background\"",
        ] {
            fs::write(
                root.join("config.toml"),
                format!("[terminal]\npadding_color = {value}\n"),
            )
            .unwrap();
            assert!(
                read_terminal(&root, &inputs.defaults)
                    .unwrap_err()
                    .contains("padding_color")
            );
        }
    }

    #[test]
    fn configured_outline_widths_reach_only_workspace_launches() {
        let inputs = crate::fixtures::inputs();
        let root = TempDir::new();
        for setting in ["border_width", "focus_border_width"] {
            let flag = format!("--{}", setting.replace('_', "-"));
            for value in [None, Some(1), Some(2), Some(3)] {
                fs::write(
                    root.join("config.toml"),
                    value.map_or_else(String::new, |value| {
                        format!("[terminal]\n{setting} = {value}\n")
                    }),
                )
                .unwrap();
                let terminal = read_terminal(&root, &inputs.defaults).unwrap();
                for mode in [LaunchMode::Workspace, LaunchMode::Terminal] {
                    let command = venus_command(
                        &inputs,
                        &inputs.venus,
                        &root,
                        Path::new("/runtime.sock"),
                        mode,
                        &terminal,
                        &inputs.defaults.bar(),
                        "eon",
                        true,
                        true,
                        true,
                        true,
                    );
                    let args = command.get_args().collect::<Vec<_>>();
                    assert_eq!(
                        args.windows(2)
                            .find(|pair| pair[0] == flag.as_str())
                            .map(|pair| pair[1].to_str().unwrap().parse::<u8>().unwrap()),
                        value.filter(|_| mode == LaunchMode::Workspace)
                    );
                }
            }
            for value in ["0", "4", "1.5", "\"2\""] {
                fs::write(
                    root.join("config.toml"),
                    format!("[terminal]\n{setting} = {value}\n"),
                )
                .unwrap();
                assert!(
                    read_terminal(&root, &inputs.defaults).is_err(),
                    "accepted {setting} = {value}"
                );
            }
        }
    }

    #[test]
    fn configured_focus_color_reaches_only_workspace_launches() {
        let inputs = crate::fixtures::inputs();
        let root = TempDir::new();
        for value in [None, Some("preset:ice"), Some("custom:#12ABCF")] {
            fs::write(
                root.join("config.toml"),
                value.map_or_else(String::new, |value| {
                    format!("[terminal]\nfocus_color = '{value}'\n")
                }),
            )
            .unwrap();
            let terminal = read_terminal(&root, &inputs.defaults).unwrap();
            for mode in [LaunchMode::Workspace, LaunchMode::Terminal] {
                let command = venus_command(
                    &inputs,
                    &inputs.venus,
                    &root,
                    Path::new("/runtime.sock"),
                    mode,
                    &terminal,
                    &inputs.defaults.bar(),
                    "eon",
                    true,
                    true,
                    true,
                    true,
                );
                let args = command.get_args().collect::<Vec<_>>();
                assert_eq!(
                    args.windows(2)
                        .find(|pair| pair[0] == "--focus-color")
                        .map(|pair| pair[1].to_str().unwrap()),
                    value.filter(|_| mode == LaunchMode::Workspace)
                );
            }
        }
        // Like cursor-trail colors, invalid strings must reach Venus's parser through
        // startup admission, before the runtime creates any fresh terminal.
        for value in ["random", "preset:unknown", "custom:#12345g"] {
            fs::write(
                root.join("config.toml"),
                format!("[terminal]\nfocus_color = '{value}'\n"),
            )
            .unwrap();
            let terminal = read_terminal(&root, &inputs.defaults).unwrap();
            let command = venus_command(
                &inputs,
                &inputs.venus,
                &root,
                Path::new("/runtime.sock"),
                LaunchMode::Workspace,
                &terminal,
                &inputs.defaults.bar(),
                "eon",
                true,
                true,
                true,
                true,
            );
            assert!(
                command
                    .get_args()
                    .collect::<Vec<_>>()
                    .windows(2)
                    .any(|pair| pair == ["--focus-color", value])
            );
        }
    }

    #[test]
    fn configured_panel_heading_reaches_workspace_launches_and_rereads_on_reopen() {
        let inputs = crate::fixtures::inputs();
        let root = TempDir::new();
        // The reopen path uses this same resolver and command projection.
        for (source, expected) in [
            ("", "connected"),
            ("[panels]\n", "connected"),
            ("[panels]\nheading = 'connected'\n", "connected"),
            ("[panels]\nheading = 'notch'\n", "notch"),
        ] {
            fs::write(root.join("config.toml"), source).unwrap();
            let terminal = read_terminal(&root, &inputs.defaults).unwrap();
            for mode in [LaunchMode::Workspace, LaunchMode::Terminal] {
                let command = venus_command(
                    &inputs,
                    &inputs.venus,
                    &root,
                    Path::new("/runtime.sock"),
                    mode,
                    &terminal,
                    &inputs.defaults.bar(),
                    "eon",
                    true,
                    true,
                    true,
                    true,
                );
                let args = command.get_args().collect::<Vec<_>>();
                let values = args
                    .windows(2)
                    .filter(|pair| pair[0] == "--panel-heading")
                    .map(|pair| pair[1])
                    .collect::<Vec<_>>();
                if mode == LaunchMode::Workspace {
                    assert_eq!(values, [expected]);
                } else {
                    assert!(values.is_empty());
                }
            }
        }
        for value in [
            "'inline'",
            "'Connected'",
            "true",
            "0",
            "'notch'\nheading = 'connected'",
        ] {
            fs::write(
                root.join("config.toml"),
                format!("[panels]\nheading = {value}\n"),
            )
            .unwrap();
            let error = read_terminal(&root, &inputs.defaults).unwrap_err();
            assert!(error.contains("heading"), "{error}");
        }
    }

    #[test]
    fn configured_pane_frames_reach_only_workspace_launches() {
        let inputs = crate::fixtures::inputs();
        let root = TempDir::new();
        for (source, expected) in [
            ("", "true"),
            ("[terminal]\npane_frames = true\n", "true"),
            ("[terminal]\npane_frames = false\n", "false"),
        ] {
            fs::write(root.join("config.toml"), source).unwrap();
            let terminal = read_terminal(&root, &inputs.defaults).unwrap();
            for mode in [LaunchMode::Workspace, LaunchMode::Terminal] {
                let command = venus_command(
                    &inputs,
                    &inputs.venus,
                    &root,
                    Path::new("/runtime.sock"),
                    mode,
                    &terminal,
                    &inputs.defaults.bar(),
                    "eon",
                    true,
                    true,
                    true,
                    true,
                );
                let args = command.get_args().collect::<Vec<_>>();
                let values = args
                    .windows(2)
                    .filter(|pair| pair[0] == "--pane-frames")
                    .map(|pair| pair[1])
                    .collect::<Vec<_>>();
                if mode == LaunchMode::Workspace {
                    assert_eq!(values, [expected], "{source}");
                } else {
                    assert!(values.is_empty());
                }
            }
        }
        for value in ["\"false\"", "0", "true\npane_frames = false"] {
            fs::write(
                root.join("config.toml"),
                format!("[terminal]\npane_frames = {value}\n"),
            )
            .unwrap();
            assert!(
                read_terminal(&root, &inputs.defaults)
                    .unwrap_err()
                    .contains("pane_frames")
            );
        }
    }

    #[test]
    fn configured_local_host_detection_reaches_every_launch() {
        let inputs = crate::fixtures::inputs();
        let root = TempDir::new();
        for (source, expected) in [
            ("", "true"),
            ("[terminal]\ndetect_local_hosts = false\n", "false"),
        ] {
            fs::write(root.join("config.toml"), source).unwrap();
            let terminal = read_terminal(&root, &inputs.defaults).unwrap();
            for mode in [LaunchMode::Workspace, LaunchMode::Terminal] {
                let command = venus_command(
                    &inputs,
                    &inputs.venus,
                    &root,
                    Path::new("/runtime.sock"),
                    mode,
                    &terminal,
                    &inputs.defaults.bar(),
                    "eon",
                    true,
                    true,
                    true,
                    true,
                );
                let args = command.get_args().collect::<Vec<_>>();
                let values = args
                    .windows(2)
                    .filter(|pair| pair[0] == "--detect-local-hosts")
                    .map(|pair| pair[1])
                    .collect::<Vec<_>>();
                assert_eq!(values, [expected], "{source}");
            }
        }
        fs::write(
            root.join("config.toml"),
            "[terminal]\ndetect_local_hosts = \"false\"\n",
        )
        .unwrap();
        assert!(
            read_terminal(&root, &inputs.defaults)
                .unwrap_err()
                .contains("detect_local_hosts")
        );
    }

    #[test]
    fn venus_receives_workspace_endpoint_only_in_workspace_mode() {
        let mut inputs = crate::fixtures::inputs();
        inputs.orbit = "/managed/orbit".into();
        inputs.venus = "/managed/venus".into();
        inputs.managed.shell_bin = None;
        inputs.defaults.bar_widgets = &["cpu"];
        let config = Path::new("/config/eon");
        let socket = Path::new("/runtime/eon.sock");

        let workspace = venus_command(
            &inputs,
            &inputs.venus,
            config,
            socket,
            LaunchMode::Workspace,
            &terminal_presentation(0.88, true),
            &inputs.defaults.bar(),
            "eon",
            true,
            false,
            false,
            false,
        );
        assert_eq!(
            workspace.get_args().map(OsString::from).collect::<Vec<_>>(),
            [
                "--application-id",
                "eon",
                "--background-opacity",
                "0.88",
                "--padding-color",
                "extend",
                "--background-blur",
                "--detect-local-hosts",
                "true",
                "--cpu-notice-percent",
                "60",
                "--cpu-warning-percent",
                "75",
                "--cpu-critical-percent",
                "90",
                "--cpu-average-seconds",
                "30",
                "--cpu-temperature-warning-celsius",
                "85",
                "--cpu-temperature-critical-celsius",
                "95",
                "--bar-item",
                "cpu",
                "--panel-heading",
                "connected",
                "--pane-frames",
                "true",
                "--warning-close-last-tab",
                "false",
                "--animate-working-badge",
                "false",
                "--number-keys",
                "false",
                "--workspace",
                "/runtime/eon.sock",
            ]
            .map(OsString::from)
        );

        let terminal = venus_command(
            &inputs,
            &inputs.venus,
            config,
            Path::new("/runtime/orbit.sock"),
            LaunchMode::Terminal,
            &terminal_presentation(1.0, false),
            &inputs.defaults.bar(),
            "eonbase",
            true,
            true,
            true,
            true,
        );
        for command in [&workspace, &terminal] {
            let environment = command.get_envs().collect::<Vec<_>>();
            assert!(environment.iter().all(|(key, _)| *key != "XDG_CONFIG_HOME"));
            assert!(environment.iter().any(|(key, value)| {
                *key == "EON_CONFIG_HOME" && *value == Some(config.as_os_str())
            }));
            // Venus's link openers and `eon window new` must not carry the session of
            // an agent whose shell started Eon (eon-geigu).
            assert!(
                environment
                    .iter()
                    .any(|(key, value)| *key == "CLAUDE_CODE_MESSAGING_TOKEN" && value.is_none())
            );
        }
        assert_eq!(
            terminal.get_args().map(OsString::from).collect::<Vec<_>>(),
            [
                "--application-id",
                "eonbase",
                "--background-opacity",
                "1",
                "--padding-color",
                "extend",
                "--detect-local-hosts",
                "true",
                "/runtime/orbit.sock",
            ]
            .map(OsString::from)
        );

        let undecorated = venus_command(
            &inputs,
            &inputs.venus,
            config,
            Path::new("/runtime/orbit.sock"),
            LaunchMode::Terminal,
            &terminal_presentation(0.0, true),
            &inputs.defaults.bar(),
            "eonova",
            false,
            true,
            true,
            true,
        );
        assert_eq!(
            undecorated
                .get_args()
                .map(OsString::from)
                .collect::<Vec<_>>(),
            [
                "--no-decorations",
                "--application-id",
                "eonova",
                "--background-opacity",
                "0",
                "--padding-color",
                "extend",
                "--background-blur",
                "--detect-local-hosts",
                "true",
                "/runtime/orbit.sock",
            ]
            .map(OsString::from)
        );
    }

    #[test]
    fn native_new_window_baseline() {
        use crate::sessions::tests::command_environment;
        use eon_workspace_protocol::launch::{new_window_environment, new_window_variable};
        use std::ffi::OsStr;
        if std::env::var_os("EON_NATIVE_PWD_CHILD").is_none() {
            let root = TempDir::new();
            let alias = root.join("alias");
            std::os::unix::fs::symlink(&root, &alias).unwrap();
            let output = Command::new(std::env::current_exe().unwrap())
                .args(["--exact", "supervisor::tests::native_new_window_baseline"])
                .current_dir(&alias)
                .env("PWD", &alias)
                .env("EON_NATIVE_PWD_CHILD", &alias)
                .output()
                .unwrap();
            assert!(output.status.success(), "{output:?}");
            return;
        }
        let alias = PathBuf::from(std::env::var_os("EON_NATIVE_PWD_CHILD").unwrap());
        let mut inputs = crate::fixtures::inputs();
        let facts = crate::LaunchFacts::decode(
            b"EON-LAUNCH-1\0/installed/bin/eon\0/installed/bin/.eon-wrapped\0set\0EON_ORBIT\0/installed/orbit\0",
            Path::new("/installed/bin/eon"), Path::new("/installed/bin/.eon-wrapped"),
        ).unwrap();
        inputs.launch = crate::LaunchInputs::capture(
            &facts,
            vec!["eon".into()],
            [
                (
                    "EON_LAUNCH_FACTS".into(),
                    "/installed/share/eon/launch-environment".into(),
                ),
                ("EON_LAUNCH_SAVED_EON_ORBIT".into(), "+user orbit".into()),
                ("EON_ORBIT".into(), "/installed/orbit".into()),
                ("PATH".into(), "/user/bin".into()),
            ],
        );
        let command = venus_command(
            &inputs,
            &inputs.venus,
            Path::new("/config"),
            Path::new("/runtime/eon.sock"),
            LaunchMode::Workspace,
            &terminal_presentation(0.88, true),
            &inputs.defaults.bar(),
            "eon",
            true,
            false,
            false,
            false,
        );
        assert!(
            command
                .get_envs()
                .any(|(key, value)| key == "EON_NEW_WINDOW_EXECUTABLE"
                    && value == Some(OsStr::new("/installed/bin/eon")))
        );
        assert!(
            command
                .get_envs()
                .any(|(key, value)| key == "EON_NEW_WINDOW_ENVIRONMENT"
                    && value == Some(OsStr::new("1")))
        );
        assert!(command.get_envs().any(|(key, value)| key
            == "EON_NEW_WINDOW_ENV_454f4e5f4f52424954"
            && value == Some(OsStr::new("user orbit"))));
        let encoded = new_window_variable(OsStr::new("PWD"));
        assert_eq!(encoded, "EON_NEW_WINDOW_ENV_505744");
        assert!(command_environment(&command, &encoded).flatten() == Some(alias.as_os_str()));
        let environment = command
            .get_envs()
            .filter_map(|(key, value)| Some((key.to_owned(), value?.to_owned())));
        let decoded = new_window_environment(environment).unwrap().unwrap();
        assert!(decoded.get(OsStr::new("PWD")).unwrap().as_os_str() == alias.as_os_str());
        let physical = std::env::current_dir().unwrap();
        assert!(super::launch_directory(LaunchMode::Terminal, &None).unwrap() == physical);
        assert!(super::launch_directory(LaunchMode::Workspace, &None).unwrap() == alias);
        let command = inputs.supervisor_command().unwrap();
        assert_eq!(
            command_environment(&command, "PWD").flatten(),
            Some(alias.as_os_str())
        );
        inputs.launch = Err("unwrapped".into());
        let command = inputs.supervisor_command().unwrap();
        assert_eq!(
            command_environment(&command, "PWD").flatten(),
            Some(alias.as_os_str())
        );
    }

    #[test]
    fn runtime_directory_is_private() {
        let root = TempDir::new();
        let runtime = root.join("runtime");

        prepare_runtime(&runtime).unwrap();

        let metadata = fs::metadata(&runtime).unwrap();
        assert_eq!(metadata.uid(), effective_uid());
        assert_eq!(metadata.mode() & 0o777, 0o700);

        fs::set_permissions(&runtime, fs::Permissions::from_mode(0o777)).unwrap();
        assert_eq!(
            prepare_runtime(&runtime).unwrap_err(),
            format!(
                "runtime directory {} must be an owned private directory",
                runtime.display()
            )
        );
        assert_eq!(fs::metadata(&runtime).unwrap().mode() & 0o777, 0o777);
    }

    #[test]
    fn configuration_directory_is_private_only_when_created() {
        let root = TempDir::new();
        let config = root.join("config");

        prepare_configuration(&config).unwrap();
        assert_eq!(fs::metadata(&config).unwrap().mode() & 0o777, 0o700);

        fs::set_permissions(&config, fs::Permissions::from_mode(0o755)).unwrap();
        prepare_configuration(&config).unwrap();
        assert_eq!(fs::metadata(&config).unwrap().mode() & 0o777, 0o755);
    }

    #[test]
    fn configuration_home_precedence() {
        let explicit = std::env::current_dir().unwrap().join("cfg");
        let fallback = Some(Path::new("/h/.config/eon"));
        for (eon, xdg, home, expected) in [
            ("", "", "/h", fallback),
            ("", "", "", None),
            ("", "rel", "/h", fallback),
            ("", "/x", "rel", Some(Path::new("/x/eon"))),
            ("cfg", "/x", "/h", Some(explicit.as_path())),
            ("", "", "rel", None),
        ] {
            let result = super::config_from(|name| {
                let value = match name {
                    "EON_CONFIG_HOME" => eon,
                    "XDG_CONFIG_HOME" => xdg,
                    "HOME" => home,
                    _ => panic!("unexpected lookup: {name}"),
                };
                (!value.is_empty()).then(|| PathBuf::from(value))
            });
            assert_eq!(result.as_deref().ok(), expected, "{eon:?} {xdg:?} {home:?}");
        }
    }

    #[test]
    fn xdg_paths_must_be_absolute() {
        assert_eq!(xdg_path(Some("relative".into())), None);

        let absolute = PathBuf::from("/absolute");
        assert_eq!(xdg_path(Some(absolute.clone())), Some(absolute));
    }

    fn read_logs(log_root: &Path) -> String {
        fs::read_dir(log_root)
            .unwrap()
            .map(|entry| entry.unwrap().path())
            .filter(|path| path.is_file())
            .map(|path| fs::read_to_string(path).unwrap())
            .collect()
    }

    /// The first pane runs `eon run -- COMMAND` and owns its exit status
    /// whatever number it takes past a held terminal-1, and no later pane runs
    /// it; a recovered or restored window keeps terminal-1 (EON-C15, EON-C18).
    #[test]
    fn the_initial_command_follows_the_first_pane_past_a_held_terminal_1() {
        let mut initial = super::InitialPane::pending(vec!["command".into()]);
        assert!(initial.starts("terminal-2") && !initial.is("terminal-2"));
        initial.started("terminal-2");
        assert!(initial.is("terminal-2") && !initial.is("terminal-1"));
        assert!(!initial.starts("terminal-3") && initial.command.is_empty());
        let restored = super::InitialPane::default();
        assert!(restored.starts("terminal-1") && restored.is("terminal-1"));
        assert!(!restored.starts("terminal-2"));
        // An Update keeps a command not yet started, or a window whose first
        // pane has not started, pending; a recorded status ends it.
        let command = || vec![std::ffi::OsString::from("command")];
        assert!(super::InitialPane::restored(command(), false, false).starts("terminal-2"));
        assert_eq!(
            super::InitialPane::restored(Vec::new(), false, false),
            restored
        );
        let mut ended = super::InitialPane::restored(Vec::new(), false, true);
        assert!(!ended.starts("terminal-1") && !ended.finish("terminal-1"));
        assert!(!initial.finish("terminal-3") && initial.finish("terminal-2"));
        assert!(!initial.is("terminal-2") && !initial.unrestorable(false, &[]));
        assert!(!initial.unrestorable(true, &[]));
        assert!(super::InitialPane::pending(Vec::new()).unrestorable(false, &[]));
    }

    /// Only the terminal that ran the initial command sets its status:
    /// terminal-1, or terminal-2 when the first pane ran past a held terminal-1.
    #[test]
    fn a_signalled_initial_command_sets_initial_status_and_logs_signal() {
        for (number, initial) in [(1, "terminal-1"), (1, "terminal-2"), (2, "terminal-2")] {
            let root = TempDir::new();
            let go = root.join("go");
            let session = sessions::tests::leased_orbit_at(
                &root,
                number,
                &format!(
                    "while [ ! -e '{}' ]; do sleep 0.02; done; kill -TERM $$",
                    go.display()
                ),
                Duration::from_secs(5),
            );
            let orbit = orbit_pid(&session).cast_unsigned();
            fs::write(&go, "").unwrap();
            wait_until("Orbit never exited", Duration::from_secs(5), || {
                crate::platform::process(orbit)
                    .unwrap()
                    .is_some_and(|process| process.ended)
            });

            let record_bytes = fs::read(sessions::tests::record(&session)).unwrap();
            let record = orbit_protocol::management::decode_record(&record_bytes).unwrap();
            assert!(
                matches!(
                    record,
                    orbit_protocol::management::Record::Tombstone(
                        orbit_protocol::management::Tombstone {
                            reason: orbit_protocol::management::TerminationReason::NaturalExit,
                            outcome: orbit_protocol::management::ProcessOutcome::Signal(
                                libc::SIGTERM
                            ),
                            ..
                        }
                    )
                ),
                "{record:?}"
            );

            let mut state = admission_state(&root, None, vec![session]);
            state.initial_child = super::InitialPane::pending(Vec::new());
            state.initial_child.started(initial);
            let inputs = crate::fixtures::inputs();
            reap_finished_sessions(&mut state, &inputs, &root);
            assert!(state.sessions.is_empty());
            let records = initial == format!("terminal-{number}");
            let status = records.then_some(128 + libc::SIGTERM);
            assert_eq!(state.initial_status, status, "{initial}");
            assert_eq!(state.initial_child.is(initial), !records, "{initial}");
            let log = read_logs(&root.join("logs"));
            assert!(
                log.lines().any(|line| {
                    line.contains(&format!(
                        "terminal terminal-{number} ended with status {} (signal {})",
                        128 + libc::SIGTERM,
                        libc::SIGTERM
                    ))
                }),
                "{log}"
            );
        }
    }

    /// A confirmed close of the initial pane run past a held terminal-1 ends
    /// its tracking without a status, so it no longer refuses an Update.
    #[test]
    fn closing_the_initial_pane_ends_it_without_a_status() {
        use orbit_protocol::management::{ServerMessage, TerminationReason};
        let root = TempDir::new();
        let (mut state, peer, _, tombstone) =
            leased_window_at(&root, 2, TerminationReason::ExplicitStop);
        state.initial_child = super::InitialPane::pending(Vec::new());
        state.initial_child.started("terminal-2");
        assert!(state.initial_child.unrestorable(false, &state.sessions));
        let orbit = sessions::tests::answer(&peer, vec![ServerMessage::Stopped(tombstone)]);
        let closed = vec!["terminal-2".to_owned()];
        super::stop_closed_sessions(&mut state, closed, "pane-close-failed", &[], None).unwrap();
        orbit.join().unwrap();
        assert!(!state.initial_child.is("terminal-2") && state.initial_status.is_none());
        assert!(!state.initial_child.unrestorable(false, &state.sessions));
        drop((state, peer));
    }

    #[test]
    fn an_orbit_killed_by_signal_reports_status_one_and_logs_orbit_signal() {
        let root = TempDir::new();
        let session = leased_orbit(&root, "exec sleep 30");
        let orbit_log = session.orbit_log.clone().unwrap();
        let orbit = orbit_pid(&session);
        kill_process(Pid::from_raw(orbit).unwrap(), Signal::KILL).unwrap();

        let mut state = admission_state(&root, None, vec![session]);
        let inputs = crate::fixtures::inputs();
        let deadline = std::time::Instant::now() + std::time::Duration::from_secs(5);
        while !state.sessions.is_empty() {
            assert!(std::time::Instant::now() < deadline, "Orbit never exited");
            reap_finished_sessions(&mut state, &inputs, &root);
            std::thread::sleep(std::time::Duration::from_millis(10));
        }

        assert_eq!(state.initial_status, Some(1));
        let log = read_logs(&root.join("logs"));
        assert!(
            log.lines().any(|line| {
                line.contains(&format!(
                    "terminal terminal-1 ended without a terminal result (Orbit signal {}, status {}); Orbit exited without publishing a terminal result",
                    libc::SIGKILL,
                    128 + libc::SIGKILL
                )) && line.ends_with(&format!("; Orbit log: {}", orbit_log.display()))
            }),
            "{log}"
        );
    }

    #[test]
    fn a_recovered_orbit_without_known_exit_logs_unknown_status_and_reports_one() {
        let root = TempDir::new();
        let launcher = root.join("orbit-grandchild");
        script(
            &launcher,
            "#!/bin/sh\n\"$ORBIT_BIN\" \"$@\" &\nwait \"$!\"\n",
        );
        let session = sessions::tests::leased_orbit_with_program(&root, "exec sleep 30", &launcher);
        let sh_pid = orbit_pid(&session);
        let orbit = children(sh_pid)
            .into_iter()
            .next()
            .expect("launcher spawned Orbit");
        let orbit_logs = root.join("launch-logs/orbit");
        let orbit_log = orbit_logs.join(format!(
            "g1-00000000000000000000000000000001-terminal-1-{}.log",
            session.run_id()
        ));
        sessions::tests::release_lease(session);
        let (sessions, _) = sessions::recover_sessions(
            &root,
            LaunchMode::Workspace,
            "g1-00000000000000000000000000000001",
            Some(&orbit_logs),
            Instant::now() + SESSION_CLEANUP_TIMEOUT,
        )
        .unwrap();
        kill_orbit_worker(orbit);

        let mut state = admission_state(&root, None, sessions);
        let inputs = crate::fixtures::inputs();
        let deadline = std::time::Instant::now() + std::time::Duration::from_secs(5);
        while !state.sessions.is_empty() {
            assert!(std::time::Instant::now() < deadline, "Orbit never exited");
            reap_finished_sessions(&mut state, &inputs, &root);
            std::thread::sleep(std::time::Duration::from_millis(10));
        }

        assert_eq!(state.initial_status, Some(1));
        let log = read_logs(&root.join("logs"));
        assert!(
            log.lines().any(|line| {
                line.contains(
                    "terminal terminal-1 ended with unknown status; Orbit exited without publishing a terminal result",
                ) && line.ends_with(&format!("; Orbit log: {}", orbit_log.display()))
            }),
            "{log}"
        );
        let _ = rustix::process::waitpid(
            rustix::process::Pid::from_raw(sh_pid),
            rustix::process::WaitOptions::empty(),
        );
    }

    #[test]
    fn a_signalled_program_reconciled_during_close_logs_its_signal() {
        let root = TempDir::new();
        let go = root.join("go");
        let session = leased_orbit(
            &root,
            &format!(
                "while [ ! -e '{}' ]; do sleep 0.02; done; kill -TERM $$",
                go.display()
            ),
        );
        let orbit = orbit_pid(&session).cast_unsigned();
        fs::write(&go, "").unwrap();
        wait_until("Orbit never exited", Duration::from_secs(5), || {
            crate::platform::process(orbit)
                .unwrap()
                .is_some_and(|process| process.ended)
        });

        let log_root = root.join("logs");
        let log = DiagnosticLog::open_in(Ok(log_root.clone()), "g1-test", "eon");
        let mut sessions = vec![session];
        assert_eq!(
            stop_owned_session(&mut sessions, "terminal-1", &log),
            Ok(Some(128 + libc::SIGTERM))
        );
        assert!(sessions.is_empty());
        let supervisor_log = read_logs(&log_root);
        assert!(
            supervisor_log.lines().any(|line| {
                line.contains(&format!(
                    "terminal terminal-1 ended with status {} (signal {})",
                    128 + libc::SIGTERM,
                    libc::SIGTERM
                ))
            }),
            "{supervisor_log}"
        );
    }

    #[test]
    fn natural_end_rechecks_pending_pair() {
        use orbit_protocol::management::{self as mg, TerminationReason::NaturalExit};
        use std::io::{BufRead, BufReader};
        use std::process::Stdio;
        for held in [true, false] {
            let root = TempDir::private();
            let (m, g) = (LaunchMode::Workspace, ADMISSION_GENERATION);
            let rt = crate::generation::generation_directory(&root, g);
            super::prepare_runtime(&rt).unwrap();
            let lock = super::lock_supervisor_lifecycle(&root.join("l")).unwrap();
            // The shell owns and reaps the recovered host. EOF releases it after Stop.
            let host = "sessions::tests::pending_pair_host";
            let mut parent = ChildGuard::new(
                Command::new("sh")
                    .args(["-c", r#"exec 3<&0; "$@" <&3 & wait "$!""#, "sh"])
                    .arg(std::env::current_exe().unwrap())
                    .args(["--exact", host, "--nocapture"])
                    .env("EON_TEST_PAIR_HOST", &rt)
                    .stdin(Stdio::piped())
                    .stdout(Stdio::piped())
                    .spawn()
                    .unwrap(),
            );
            let mut lines = BufReader::new(parent.stdout.take().unwrap()).lines();
            assert!(lines.any(|line| line.unwrap().ends_with("pair ready")));
            let until = Instant::now() + crate::test_support::HANG;
            let (runs, pair) =
                sessions::recover_sessions(&rt, LaunchMode::Terminal, g, None, until).unwrap();
            let record = rt.join("terminal-2.sock.record");
            assert!(runs.is_empty() && pair && record.exists());
            let ctrl = crate::control::ControlListener::bind(&rt.join("eon.sock")).unwrap();
            let (session, peer, mut end) = sessions::tests::tombstoned_session(&rt, 1, NaturalExit);
            let state = admission_state(&root, None, vec![session]);
            let (log, inputs) = (state.log.clone(), crate::fixtures::inputs());
            let cleanup = super::GenerationCleanup {
                keep_metadata: std::cell::Cell::new(false),
                runtime: &rt,
                log: &log,
                file: None,
            };
            if !held {
                assert!(parent.wait().unwrap().success());
            }
            end.outcome = mg::ProcessOutcome::ExitCode(23);
            let bytes = mg::encode_record(&mg::Record::Tombstone(end)).unwrap();
            fs::write(sessions::tests::record(&state.sessions[0]), bytes).unwrap();
            drop(peer);
            let status = super::service(
                &inputs, &root, &lock, &root, &cleanup, &rt, g, m, &log, state, ctrl, None, None,
                None,
            )
            .unwrap();
            drop(cleanup);
            sessions::tests::release_host(parent);
            assert_eq!(status, 23);
            assert_eq!((rt.exists(), record.exists()), (held, held));
        }
    }

    #[test]
    fn service_drops_control_socket_before_draining_pending_replies() {
        use crate::control::{self, ControlListener, ControlResponse as CR};
        let (root, g) = (TempDir::new(), ADMISSION_GENERATION);
        let rt = root.join("g").join(g);
        fs::create_dir_all(&rt).unwrap();
        let sock = rt.join("eon.sock");
        let ctrl = ControlListener::bind(&sock).unwrap();
        let hist = control::test_history(1 << 20);
        let expected = eon_workspace_protocol::current::encode_response(&hist).unwrap();
        let mut slow = control::test_send(&sock, None, Action::Workspace(WorkspaceAction::Inspect));
        ctrl.accept(|_, _| (CR::Workspace(hist), false)).unwrap();
        assert!(!ctrl.flush_idle());
        let s = sock.clone();
        let reader = std::thread::spawn(move || {
            wait_until("socket bound", Duration::from_secs(2), || !s.exists());
            assert!(UnixStream::connect(&s).is_err());
            control::test_read_paced(&mut slow, 256 << 10, 10)
        });
        let lock = super::lock_supervisor_lifecycle(&root.join("l")).unwrap();
        let state = admission_state(&root, None, Vec::new());
        let (log, inputs) = (std::sync::Arc::clone(&state.log), crate::fixtures::inputs());
        let m = LaunchMode::Workspace;
        let cleanup = super::GenerationCleanup::new(&rt, &log, None);
        super::service(
            &inputs, &root, &lock, &root, &cleanup, &rt, g, m, &log, state, ctrl, None, None, None,
        )
        .unwrap();
        assert_eq!(reader.join().unwrap(), expected);
    }

    #[test]
    fn service_drops_control_socket_before_sending_stop_reply() {
        use crate::control::{self, ControlListener, EndpointFailureKind::Dead};
        use std::{ffi::OsStr, process::Command, sync::mpsc};
        let Some(root) = std::env::var_os("EON_TEST_STOP_DROP_DIR").map(PathBuf::from) else {
            let root = TempDir::private();
            let t = "supervisor::tests::service_drops_control_socket_before_sending_stop_reply";
            let out = Command::new(std::env::current_exe().unwrap())
                .args(["--exact", t, "--nocapture"])
                .env("EON_RUNTIME_DIR", &root)
                .env("EON_TEST_STOP_DROP_DIR", &root)
                .output()
                .unwrap();
            assert!(out.status.success(), "{out:?}");
            let s = String::from_utf8(out.stdout).unwrap();
            assert!(s.contains("\"stopped\":{\"generation\":"), "{s}");
            assert!(s.contains("\"window\":\"w-default\",\"results\":[]"), "{s}");
            return;
        };
        let inputs = crate::fixtures::inputs();
        let g = super::current_generation(&inputs).unwrap();
        let rt = root.join("generations").join(&g);
        super::prepare_runtime(&rt).unwrap();
        super::record_launcher(&inputs, &rt).unwrap();
        let (s, usock) = (rt.join("eon.sock"), rt.join("update.sock"));
        let lp = super::supervisor_lock_path(&root, &g);
        let lock = super::lock_supervisor_lifecycle(&lp).unwrap();
        let ctrl = ControlListener::bind(&s).unwrap();
        let (mut state, _pane, _) = leased_window(&root);
        let log = std::sync::Arc::clone(&state.log);
        let upd = crate::update::UpdateListener::bind(&rt, &log);
        assert!(upd.is_some() && usock.exists());
        state.sessions.clear();
        (state.created_build, state.active_build) = (g.clone(), g.clone());
        state.stopping = Some(super::StopReason::StopRequired);
        state.start_pump = ctrl.start_pump(log.clone());
        let (tx, rx) = mpsc::channel();
        control::tests::hold_after_stop_reply(rx);
        let (gid, rt_dir) = (g.clone(), rt.clone());
        let client = std::thread::spawn(move || {
            let (inputs, default) = (crate::fixtures::inputs(), OsStr::new("w-default"));
            let r1 = crate::windows::stop_window(&inputs, default, None, true);
            let (gone, ugone) = (!s.exists(), !usock.exists());
            let held = super::try_lock_supervisor_lifecycle(&lp).unwrap().is_none();
            let follow = (gone && ugone).then(|| {
                let r2 = crate::windows::stop_window(&inputs, default, None, true);
                (r2, control::probe_generation_runtime(&s), rt_dir.exists())
            });
            drop(tx);
            let _ = control::connect_control(&s).and_then(|c| control::send_stop_on(c, &gid));
            let (r2, probe, meta) = follow.expect("sockets survived Stop reply");
            assert_eq!((r1.unwrap(), held, r2.unwrap(), meta), (0, true, 0, true));
            assert_eq!(probe.unwrap_err().kind, Dead);
        });
        let m = LaunchMode::Workspace;
        super::service(
            &inputs,
            &root,
            &lock,
            &root,
            &super::GenerationCleanup::new(&rt, &log, None),
            &rt,
            &g,
            m,
            &log,
            state,
            ctrl,
            upd,
            None,
            None,
        )
        .unwrap();
        drop(lock);
        client.join().unwrap();
    }

    #[test]
    fn stopped_recovered_editor_refuses_edit_before_preparing_a_listener() {
        let root = TempDir::private();
        let inputs = crate::fixtures::inputs();
        let (mut state, _pane, _) = leased_window(&root);
        let _editor = lease_test_popup(&mut state, &root, "editor");
        let core = state
            .workspaces
            .as_ref()
            .unwrap()
            .recovery_core(1, &|id| super::durability::live_run(&state.sessions, id))
            .unwrap();
        let (mut recovered, _) = WorkspaceSet::restore_crashed(
            &core,
            &state.sessions[..1],
            crate::workspace::IdAllocator::new(root.to_path_buf(), 1).unwrap(),
            None,
            None,
            &root,
            scrollback_catalog(),
        )
        .unwrap();
        let before = recovered.snapshot();
        assert!(before.tabs[0].popups[0].endpoint.is_empty());
        assert!(before.tabs[0].popups[0].stopped_reason.is_some());
        let err = recovered
            .edit(
                "edit-stopped",
                None,
                b"/file.rs".to_vec(),
                |directory, file, live, available| {
                    crate::managed_environment::prepare_edit(
                        &root,
                        &inputs.defaults,
                        &inputs.managed,
                        directory,
                        file,
                        live,
                        available,
                        None,
                    )
                },
                |_| panic!("a stopped editor must not start or stop a terminal"),
            )
            .unwrap_err();
        assert_eq!(err.code, "unavailable", "{err:?}");
        assert_eq!(recovered.snapshot().tabs, before.tabs);
    }

    #[test]
    fn successful_editor_reuse_persists_the_new_selection() {
        use crate::checkpoint::{Checkpoint, Header};
        use crate::editor::ListenerKind;
        use eon_workspace_protocol::current::PopupKey;
        let root = TempDir::private();
        let generation = ADMISSION_GENERATION;
        let runtime = crate::generation::generation_directory(&root, generation);
        prepare_runtime(&runtime).unwrap();
        let inputs = crate::fixtures::inputs();
        let (mut state, _pane, _) = leased_window(&runtime);
        let _editor = lease_test_popup(&mut state, &runtime, "editor");
        let members = state.workspaces.as_mut().unwrap();
        let popup = members.snapshot().tabs[0].popups[0].clone();
        members
            .dispatch(
                "hide",
                None,
                Action::InvokePopup {
                    tab: "t1".into(),
                    entry: "editor".into(),
                    expected_instance: Some(popup.id.clone()),
                    intent: eon_workspace_protocol::current::InvokeIntent::Toggle,
                },
                crate::workspace::tests::prepared,
                |_| panic!("hiding a keep-alive Editor must not stop it"),
            )
            .unwrap();
        assert!(members.snapshot().tabs[0].selected_popup.is_none());
        let header = Header {
            namespace: root.to_str().unwrap().into(),
            generation: generation.into(),
            created_build: generation.into(),
            active_build: generation.into(),
        };
        state
            .start_pump
            .open_checkpoint(header.clone(), None)
            .unwrap();
        state.commit_observed_topology(&inputs, false).unwrap();
        let disk = || {
            Checkpoint::decode(
                &fs::read(runtime.join("recovery.checkpoint")).unwrap(),
                &header,
                &[],
            )
            .unwrap()
            .core
        };
        let before = disk();
        assert!(before.sessions[0].tabs[0].selected_popup.is_none());
        let endpoint = state.sessions[1].endpoint.clone();
        let (tx, _jobs) = std::sync::mpsc::channel();
        let (done, rx) = std::sync::mpsc::channel();
        state.edit_queues.push(super::EditorQueue {
            endpoint: endpoint.clone(),
            tx,
            rx,
            streams: [None].into(),
        });
        done.send((
            crate::workspace::EditReuse {
                request_id: "edit-reuse".into(),
                workspace: "s1".into(),
                tab: "t1".into(),
                popup: popup.id.clone(),
                selected_popup: None,
                endpoint,
                file: "/file.rs".into(),
                kind: ListenerKind::Helix,
                key: PopupKey::Unbound,
            },
            Ok(()),
        ))
        .unwrap();
        state.poll_pending_edits();
        assert_eq!(
            state.workspace_snapshot().unwrap().tabs[0]
                .selected_popup
                .as_deref(),
            Some(popup.id.as_str())
        );
        assert_eq!(disk(), before);
        let deadline = state
            .start_pump
            .durability
            .selection
            .expect("selection was deferred");
        state.poll_checkpoint_selection(deadline, &inputs);
        let after = disk();
        assert_eq!(after.revision, before.revision + 1);
        assert_eq!(
            after.sessions[0].tabs[0].selected_popup.as_deref(),
            Some(popup.id.as_str())
        );
    }

    #[test]
    fn hung_editor_reuse_does_not_stall_window_actions_and_serializes_same_editor() {
        use crate::editor::ListenerKind::Neovim;
        use WorkspaceAction::{FocusId, Inspect, NewWorkspace, SwitchWorkspace};
        use eon_workspace_protocol::current as p;
        use std::{io, io::Write, os::unix::net::UnixListener, sync::mpsc};

        let root = TempDir::private();
        let inputs = crate::fixtures::inputs();
        let t5 = Duration::from_secs(5);
        let (mut state, pane_peer, _) = leased_window(&root);
        let mut peers = vec![pane_peer, lease_test_popup(&mut state, &root, "editor")];
        let dir = root.as_os_str().as_encoded_bytes().to_vec();
        let tab2 = Action::LaunchTab {
            directory: dir,
            focus: false,
            argv: vec![],
        };
        let ws2 = Action::Workspace(NewWorkspace {
            name: None,
            focus: false,
        });
        for (id, act, n) in [("t2", tab2, 3), ("s2", ws2, 4)] {
            let ws = state.workspaces.as_mut().unwrap();
            ws.dispatch(id, None, act, crate::workspace::tests::prepared, |_| Ok(()))
                .unwrap();
            let reason = orbit_protocol::management::TerminationReason::NaturalExit;
            let (s, peer, _) = sessions::tests::tombstoned_session(&root, n, reason);
            state.sessions.push(s);
            peers.push(peer);
        }
        let snap0 = state.workspace_snapshot().unwrap();
        let pop = snap0.tabs[0].popups[0].id.clone();
        let ep = &state.sessions[1].endpoint;
        let sock = Sockets::default().prepare(ep, &[], Neovim).unwrap();
        let listener = UnixListener::bind(sock).unwrap();
        let ((ready_tx, ready_rx), (go_tx, go_rx)) = (mpsc::channel(), mpsc::channel());
        let editor = std::thread::spawn(move || {
            let accept_req = |end: &[u8]| {
                let (mut s, _) = listener.accept().unwrap();
                s.set_read_timeout(Some(t5)).unwrap();
                let (mut buf, mut chunk) = (Vec::new(), [0; 512]);
                while !buf.ends_with(end) {
                    let n = s.read(&mut chunk).unwrap();
                    assert!(n > 0);
                    buf.extend_from_slice(&chunk[..n]);
                }
                s
            };
            let ok = b"\x94\x01\x01\xc0\xc3";
            let hung = accept_req(b"/a.rs\xc0\xc0");
            let _ = ready_tx.send(());
            let mut first = accept_req(b"/first.rs\xc0\xc0");
            let _ = ready_tx.send(());
            if go_rx.recv_timeout(t5).is_err() {
                return;
            }
            listener.set_nonblocking(true).unwrap();
            assert!(listener.accept().is_err(), "second edit raced first");
            listener.set_nonblocking(false).unwrap();
            first.write_all(ok).unwrap();
            let mut second = accept_req(b"/second.rs\xc0\xc0");
            if go_rx.recv_timeout(t5).is_ok() {
                second.write_all(ok).unwrap();
            }
            drop(hung);
        });
        let eon_sock = root.join("eon.sock");
        let control = super::ControlListener::bind(&eon_sock).unwrap();
        let lock = super::lock_supervisor_lifecycle(&root.join("lifecycle.lock")).unwrap();
        let log = std::sync::Arc::clone(&state.log);
        let client = std::thread::spawn(move || {
            let _peers = peers;
            let send = |id: &str, action| {
                let mut s = UnixStream::connect(&eon_sock).unwrap();
                let r = owner_request(id.into(), action);
                s.write_all(&p::encode_request(&r).unwrap()).unwrap();
                s
            };
            let reply = |mut s: UnixStream| {
                let mut buf = vec![0; p::HEADER_BYTES];
                s.read_exact(&mut buf).unwrap();
                buf.resize(p::declared_message_len(&buf).unwrap(), 0);
                s.read_exact(&mut buf[p::HEADER_BYTES..]).unwrap();
                p::decode_response(&buf).unwrap()
            };
            let snap = |r| match r {
                super::Response::Snapshot(s) => s,
                other => panic!("expected snapshot: {other:?}"),
            };
            let req = |id, action| snap(reply(send(id, action)));
            let edit = |f: &[u8]| Action::Edit { file: f.to_vec() };
            let toggle = || Action::InvokePopup {
                tab: "t1".into(),
                entry: "editor".into(),
                expected_instance: Some(pop.clone()),
                intent: p::InvokeIntent::Toggle,
            };
            let shown = |s: &p::Snapshot| s.tabs[0].selected_popup.as_deref() == Some(pop.as_str());
            req("hide", toggle());
            let mut edit1 = send("edit-1", edit(b"/a.rs"));
            ready_rx.recv_timeout(t5).unwrap();
            let started = Instant::now();
            let toggled = req("toggle", toggle());
            let (ms, dt) = (Duration::from_millis(100), started.elapsed());
            assert!(dt < ms && shown(&toggled), "toggle stalled: {dt:?}");
            edit1.set_nonblocking(true).unwrap();
            assert!(edit1.read(&mut [0]).unwrap_err().kind() == io::ErrorKind::WouldBlock);
            edit1.set_nonblocking(false).unwrap();
            let super::Response::Failure(e) = reply(edit1) else {
                panic!("expected timeout")
            };
            assert_eq!(e.code, "editor-unresponsive");
            assert!(e.detail.contains("may be waiting for input"));
            req("hide2", toggle());
            let socket = eon_sock.clone();
            let edit2 = std::thread::spawn(move || {
                crate::workspace::tests::edit_json(socket, edit(b"/first.rs"))
            });
            ready_rx.recv_timeout(t5).unwrap();
            let edit3 = send("edit-3", edit(b"/second.rs"));
            req("sync", Action::Workspace(Inspect));
            req("sw-t2", Action::Workspace(FocusId("t2".into())));
            go_tx.send(()).unwrap();
            let j = edit2.join().unwrap();
            let t = &j["tabs"];
            assert!(j["session"] == "s1" && j["active_tab"] == "t2");
            assert!(t[0]["selected_popup"] == pop.as_str() && t[1]["selected_popup"].is_null());
            assert!(j.get("created").is_none(), "CLI reported created: {j}");
            assert_eq!(j["edited_popup"], pop);
            req("sw-t1", Action::Workspace(FocusId("t1".into())));
            req("hide3", toggle());
            let workspace = p::WorkspaceTarget::LocalId("s2".into());
            req("sw-s2", Action::Workspace(SwitchWorkspace { workspace }));
            go_tx.send(()).unwrap();
            let p::Response::Edited {
                snapshot: r3,
                target,
            } = reply(edit3)
            else {
                panic!("expected an Editor reply")
            };
            assert_eq!(target, p::TargetId::Popup(pop.clone()));
            assert!(r3.workspace == "s1" && r3.active_workspace == "s2" && shown(&r3));
        });
        super::service(
            &inputs,
            &root,
            &lock,
            &root,
            &super::GenerationCleanup::new(&root, &log, None),
            &root,
            ADMISSION_GENERATION,
            LaunchMode::Workspace,
            &log,
            state,
            control,
            None,
            None,
            None,
        )
        .unwrap();
        client.join().unwrap();
        editor.join().unwrap();
    }
}
