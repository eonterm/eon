use super::super::{
    Action, ControlResponse, LaunchMode, Response, dispatch_control_request, request_id,
    tests::{admission_state, owner_request},
};
use super::*;
use crate::{
    diagnostics::DiagnosticLog,
    editor::Sockets,
    managed_environment::PreparedCommand,
    private_file::Stage,
    session_registry::Registry,
    sessions::{self, FailedStarts},
    supervisor::{PairStart, apply_session_operation, prepare_runtime},
    test_support::TempDir,
    workspace::{IdAllocator, WorkspaceSet},
};
use std::{fs, sync::mpsc, thread};

#[test]
fn a_temporary_start_waits_for_directory_sync_before_creating_the_record_or_spawning() {
    let root = TempDir::private();
    let generation = "g1-00000000000000000000000000000001";
    let runtime = crate::generation::generation_directory(&root, generation);
    prepare_runtime(&runtime).unwrap();
    let mut inputs = crate::fixtures::inputs();
    inputs.orbit = root.join("orbit-wrapper");
    let marker = root.join("starts");
    sessions::tests::script(
        &inputs.orbit,
        &format!(
            "#!/bin/sh\necho start >> '{}'\nexec \"$ORBIT_BIN\" \"$@\"\n",
            marker.display(),
        ),
    );
    let header = Header {
        namespace: root.to_str().unwrap().into(),
        generation: generation.into(),
        created_build: generation.into(),
        active_build: generation.into(),
    };
    let (pause, paused) = mpsc::sync_channel(0);
    let (release, released) = mpsc::sync_channel(0);
    let timeout = Duration::from_secs(10);
    let mut once = Some((pause, released));
    let worker = Worker::start_with(header.clone(), move |stage| {
        if stage == Stage::DirectorySync
            && let Some((pause, released)) = once.take()
        {
            pause.send(()).unwrap();
            released
                .recv_timeout(timeout)
                .expect("the observer released the directory sync");
        }
        Ok(())
    })
    .unwrap();
    let mut pump = StartPump::default();
    pump.durability.header = Some(header.clone());
    pump.durability.worker = Some(worker);
    let registry = Registry::in_test_directory(root.join("sessions"));
    let member = registry.create(None).unwrap();
    let log = DiagnosticLog::open_in(Ok(root.join("logs")), generation, "eon");
    let mut rows = Vec::new();
    thread::scope(|scope| {
        let (header, runtime, marker) = (&header, &runtime, &marker);
        scope.spawn(move || {
            paused
                .recv_timeout(timeout)
                .expect("the writer reached directory sync");
            let bytes = fs::read(runtime.join("recovery.checkpoint")).unwrap();
            let saved = Checkpoint::decode(&bytes, header, &[]).unwrap();
            assert_eq!(saved.core.terminal_id_high_water, 2);
            assert!(saved.core.sessions[0].tabs[0].popups.is_empty());
            assert!(!runtime.join("terminal-2.sock.record").exists());
            assert!(!marker.exists());
            release.send(()).unwrap();
        });
        let (_workspace, fallback) = WorkspaceSet::registered_pending(
            Some(registry),
            member,
            IdAllocator::new(runtime.clone(), 0).unwrap(),
            root.to_path_buf(),
            None,
            crate::workspace::tests::catalog(),
            true,
            |_, _| {
                Ok(PreparedCommand {
                    argv: vec!["sh".into(), "-c".into(), "exec sleep 90".into()],
                    listener: None,
                })
            },
            |operation| {
                apply_session_operation(
                    &inputs,
                    &root,
                    &log,
                    generation,
                    &mut rows,
                    &mut FailedStarts::default(),
                    &mut pump,
                    &mut crate::supervisor::InitialPane::default(),
                    &mut Sockets::default(),
                    operation,
                    PairStart::Later,
                    None,
                    None,
                )
            },
        )
        .unwrap();
        assert_eq!(fallback, None);
    });
    assert_eq!(rows.len(), 1);
    assert_eq!(rows[0].id, "terminal-2");
    assert_eq!(fs::read_to_string(&marker).unwrap(), "start\n");
    sessions::stop_managed_sessions(&mut rows, Duration::from_secs(5)).unwrap();
}

const CUT: &str = "EON_TEST_CRASH_START_AT";
const LIFE: &str = "g1-00000000000000000000000000000001";

pub(crate) fn crash_start_at(point: &str) {
    if std::env::var(CUT).as_deref() == Ok(point) {
        rustix::process::kill_process(rustix::process::getpid(), rustix::process::Signal::KILL)
            .unwrap();
    }
}

fn header(root: &std::path::Path) -> Header {
    let build = crate::generation::current_generation(&crate::fixtures::inputs()).unwrap();
    Header {
        namespace: root.to_str().unwrap().into(),
        generation: LIFE.into(),
        created_build: build.clone(),
        active_build: build,
    }
}

#[test]
fn soak_r13_files() {
    use super::super::{
        Dispatched, Incoming, Principal, dismiss_pending_pairs, dispatch_as, tests::SETTLED_PAIRS,
    };
    use eon_workspace_protocol::current::PopupTarget;
    use std::sync::{
        Arc,
        atomic::{AtomicBool, Ordering},
    };

    for pending_sync in [false, true] {
        let root = TempDir::private();
        let runtime = crate::generation::generation_directory(&root, LIFE);
        prepare_runtime(&runtime).unwrap();
        let mut inputs = crate::fixtures::inputs();
        inputs.orbit = root.join("orbit-wrapper");
        inputs.defaults.shell.command = vec!["sleep".into(), "90".into()];
        let starts = root.join("starts");
        sessions::tests::script(
            &inputs.orbit,
            &format!(
                "#!/bin/sh\necho start >> '{}'\nexec \"$ORBIT_BIN\" \"$@\"\n",
                starts.display(),
            ),
        );
        let registry = Registry::in_test_directory(root.join("sessions"));
        let member = registry.create(None).unwrap();
        let (set, _) = WorkspaceSet::registered_pending(
            Some(registry),
            member,
            IdAllocator::new(runtime.clone(), 0).unwrap(),
            root.to_path_buf(),
            None,
            crate::workspace::tests::catalog(),
            true,
            crate::workspace::tests::prepared,
            |_| Ok(()),
        )
        .unwrap();
        let files =
            sessions::tests::leased_orbit_at(&runtime, 2, "exec sleep 90", Duration::from_secs(5));
        let mark = sessions::pending_pair_marker(&files.endpoint);
        sessions::mark_pending_pair(&files.endpoint).unwrap();
        let run = files.run_id().to_owned();
        let mut state = admission_state(&root, Some(set), vec![files]);
        let enabled = Arc::new(AtomicBool::new(false));
        let inject = enabled.clone();
        let header = header(&root);
        crate::generation::Identity::initial(LIFE, &header.active_build, None)
            .publish(&runtime)
            .unwrap();
        state.start_pump.durability.header = Some(header.clone());
        state.start_pump.durability.worker = Some(
            Worker::start_with(header, move |stage| {
                match (inject.load(Ordering::Relaxed), pending_sync, stage) {
                    (true, true, Stage::DirectorySync) => {
                        Err(PublishError::Uncertain("Files save awaiting sync".into()))
                    }
                    (true, false, Stage::FileSync) => {
                        Err(PublishError::Failed("Files save rejected".into()))
                    }
                    _ => Ok(()),
                }
            })
            .unwrap(),
        );
        let mut intent = state.next_topology_checkpoint(false).unwrap().unwrap();
        // Pending Files reserves its terminal number. Leave selection for the observed save.
        intent.sessions[0].active_tab = None;
        state.start_pump.commit_checkpoint(intent, None).unwrap();
        enabled.store(true, Ordering::Relaxed);
        state.publish_observed_terminals(&inputs, &[], false);
        assert_eq!(state.start_pump.durability.sync_pending(), pending_sync);
        let before = state.workspace_snapshot().unwrap();
        let old = before.checkpoint_failure.as_ref().unwrap();
        assert_eq!(old.checkpoint.as_ref().unwrap().started, ["terminal-2"]);
        let tab = &before.tabs[0];
        assert!(tab.pending && mark.is_file());
        let canonical = runtime.join("recovery.checkpoint");
        let disk = fs::read(&canonical).ok();
        let settled = SETTLED_PAIRS.get();

        dismiss_pending_pairs(&mut state, &inputs, &root);
        assert_eq!(state.sessions.len(), 1, "detachment killed the Files run");
        assert_eq!(state.sessions[0].run_id(), run);
        assert!(mark.is_file());
        assert_eq!(state.workspace_snapshot().unwrap(), before);
        assert_eq!(state.start_pump.durability.sync_pending(), pending_sync);
        assert_eq!(fs::read(&canonical).ok(), disk);
        if pending_sync {
            assert_eq!(SETTLED_PAIRS.get(), settled);
        }
        assert!(!starts.exists());

        enabled.store(false, Ordering::Relaxed);
        let action = Action::DismissPopup(PopupTarget {
            tab: tab.id.clone(),
            instance: tab.selected_popup.clone().unwrap(),
        });
        let reply = dispatch_as(
            Incoming::Request(owner_request(request_id(), action)),
            Principal::Owner,
            &mut state,
            &inputs,
            &root,
            &runtime,
            LIFE,
        );
        let rows = sessions::tests::OrbitSessions {
            sessions: std::mem::take(&mut state.sessions),
        };
        let Dispatched::Reply(reply, shutdown) = reply else {
            panic!("expected a reply to DismissPopup")
        };
        let ControlResponse::Workspace(Response::Snapshot(after)) = reply else {
            panic!("{reply:?}")
        };
        assert!(!shutdown && !after.tabs[0].pending && !mark.exists());
        assert!(!state.start_pump.durability.sync_pending());
        assert_eq!(rows.sessions.len(), 2);
        assert_eq!(rows.sessions[0].run_id(), run);
        assert_eq!(rows.sessions[1].id, "terminal-1");
        assert_eq!(fs::read_to_string(&starts).unwrap(), "start\n");
    }
}

#[test]
fn soak_r13_close() {
    use crate::platform::process;
    use eon_workspace_protocol::current::{CloseEnd, StoppedReason, UntrackedRun};

    let root = TempDir::private();
    let runtime = crate::generation::generation_directory(&root, LIFE);
    prepare_runtime(&runtime).unwrap();
    let launch = |number| {
        sessions::tests::leased_orbit_at(&runtime, number, "exec sleep 90", Duration::from_secs(5))
    };
    let a = launch(1);
    let b = launch(2);
    let alive = [&a, &b].map(|row| {
        let pid = sessions::tests::orbit_pid(row) as u32;
        let start = process(pid).unwrap().unwrap().start;
        (pid, start, row.endpoint.with_extension("sock.record"))
    });
    let mut saved = crate::checkpoint::tests::full_slots(2).core;
    let member = &mut saved.sessions[0];
    let mut second = member.tabs[0].clone();
    second.id = "t2".into();
    second.columns.remove(0);
    second.selected_pane = Some("p2".into());
    let known = UntrackedRun {
        terminal: b.id.clone(),
        run: b.run_id().to_owned(),
    };
    second.columns[0].panes[0].run.run_id = known.run.clone();
    let owned = vec![a];
    member.tabs[0].columns.truncate(1);
    member.tabs[0].columns[0].panes[0].run = live_run(&owned, "terminal-1").unwrap();
    member.tabs.push(second);
    let (set, _) = WorkspaceSet::restore_crashed(
        &saved,
        &owned,
        IdAllocator::new(runtime.clone(), 1).unwrap(),
        None,
        None,
        &root,
        crate::workspace::tests::catalog(),
    )
    .unwrap();
    assert_eq!(
        set.snapshot().tabs[1].columns[0].panes[0].stopped_reason,
        Some(StoppedReason::StartUnconfirmed)
    );
    let mut state = admission_state(&root, Some(set), owned);
    sessions::tests::release_lease(b);
    let inputs = crate::fixtures::inputs();
    let mut request = owner_request(request_id(), Action::ClosePane { pane: "p1".into() });
    let (reply, shutdown) =
        dispatch_control_request(request.clone(), &mut state, &inputs, &root, &runtime, LIFE);
    let ControlResponse::Workspace(Response::Confirm(scope)) = reply else {
        panic!("{reply:?}")
    };
    assert!(!shutdown && scope.end == CloseEnd::Window && scope.stopped.is_empty());
    assert_eq!(scope.untracked, [known]);
    for (pid, start, record) in &alive {
        assert!(
            record.is_file()
                && process(*pid)
                    .unwrap()
                    .is_some_and(|p| p.start == *start && !p.ended)
        );
    }
    request.id = request_id();
    request.consent = scope.consent().map(Box::new);
    let (reply, shutdown) =
        dispatch_control_request(request, &mut state, &inputs, &root, &runtime, LIFE);
    let remaining = sessions::tests::OrbitSessions {
        sessions: std::mem::take(&mut state.sessions),
    };
    for (pid, start, record) in &alive {
        assert!(
            !record.exists()
                && process(*pid)
                    .unwrap()
                    .is_none_or(|p| p.start != *start || p.ended),
            "run {pid} survived confirmed close"
        );
    }
    assert!(remaining.sessions.is_empty());
    let (runs, pending) = sessions::untracked_runs(
        &runtime,
        LaunchMode::Workspace,
        LIFE,
        &[],
        Instant::now() + Duration::from_secs(5),
    )
    .unwrap();
    assert!(runs.is_empty() && pending == 0);
    assert!(
        shutdown && matches!(reply, ControlResponse::Workspace(Response::Ended(_))),
        "{reply:?}"
    );
}

#[test]
fn soak_r13_retry() {
    let root = TempDir::private();
    let runtime = crate::generation::generation_directory(&root, LIFE);
    let (set, mut pump, runs, _) = launch_initial_pane(&root, false);
    let header = header(&root);
    let mut saves = 0;
    pump.durability.worker = Some(
        Worker::start_with(header.clone(), move |stage| {
            if stage == Stage::FileSync {
                saves += 1;
                if saves == 2 {
                    return Err(PublishError::Failed("rollback file sync".into()));
                }
            }
            Ok(())
        })
        .unwrap(),
    );
    let mut state = admission_state(&root, Some(set), runs);
    state.start_pump = pump;
    let mut inputs = crate::fixtures::inputs();
    inputs.defaults.shell.command = vec!["sleep".into(), "90".into()];
    let create = |state: &mut SupervisorState, inputs: &crate::Inputs| {
        let action = Action::CreatePane {
            tab: None,
            argv: vec![],
            focus: true,
        };
        dispatch_control_request(
            owner_request(request_id(), action),
            state,
            inputs,
            &root,
            &runtime,
            LIFE,
        )
        .0
    };
    inputs.orbit = root.join("missing-orbit");
    let refused = create(&mut state, &inputs);
    assert!(
        matches!(refused, ControlResponse::Workspace(Response::Failure(ref f))
        if f.code == "checkpoint-unavailable" && f.detail.contains("rollback file sync")),
        "{refused:?}"
    );
    let read = || {
        Checkpoint::decode(
            &fs::read(runtime.join("recovery.checkpoint")).unwrap(),
            &header,
            &[],
        )
        .unwrap()
        .core
    };
    let intent = read();
    let prior = &intent.sessions[0].tabs[0].columns[0].panes[1];
    assert_eq!(prior.run.kind, RunKind::StartIntent);
    assert_eq!(state.sessions.len(), 1);
    assert!(!sessions::launch_holds_number(&runtime.join("terminal-2.sock")).unwrap());
    inputs.orbit = root.join("orbit-wrapper");
    let reply = create(&mut state, &inputs);
    let running = sessions::tests::OrbitSessions {
        sessions: std::mem::take(&mut state.sessions),
    };
    assert!(
        matches!(reply, ControlResponse::Workspace(Response::Snapshot(_))),
        "{reply:?}"
    );
    let confirmed = read();
    let next = &confirmed.sessions[0].tabs[0].columns[0].panes[1];
    assert_ne!(next.id, prior.id);
    assert_ne!(next.run.terminal_id, prior.run.terminal_id);
    assert_ne!(next.run.run_id, prior.run.run_id);
    assert_eq!(confirmed.revision, intent.revision + 2);
    assert_eq!(
        Some(next.run.clone()),
        live_run(&running.sessions, &next.run.terminal_id)
    );
    assert_eq!(
        fs::read_to_string(root.join("starts")).unwrap(),
        "start\nstart\n"
    );
}

#[test]
fn focus_removing_a_stopped_popup_waits_for_its_own_publication() {
    use crate::{
        checkpoint::{Popup, RunKind},
        control::{ControlListener, ControlResponse, send_action_from_until},
        supervisor::{dispatch, dispatch_control_request, tests::leased_window},
    };
    use eon_workspace_protocol::current::{
        Action, Request, Response, WorkspaceAction, decode_response, encode_request,
    };
    use std::{
        io::{Read, Write},
        os::unix::net::UnixStream,
    };

    let root = TempDir::private();
    let runtime = crate::generation::generation_directory(&root, LIFE);
    prepare_runtime(&runtime).unwrap();
    let (mut state, _lease, pane) = leased_window(&runtime);
    let mut saved = state
        .workspaces
        .as_ref()
        .unwrap()
        .recovery_core(1, &|id| live_run(&state.sessions, id))
        .unwrap();
    saved.terminal_id_high_water = 2;
    let tab = &mut saved.sessions[0].tabs[0];
    tab.popups.push(Popup {
        id: "u1".into(),
        entry: "agent".into(),
        label: "Agent".into(),
        launch_directory: root.as_os_str().as_encoded_bytes().to_vec(),
        run: Run {
            kind: RunKind::Confirmed,
            terminal_id: "terminal-2".into(),
            run_id: "old-run".into(),
        },
    });
    tab.selected_popup = Some("u1".into());
    state.workspaces = Some(
        WorkspaceSet::restore_crashed(
            &saved,
            &state.sessions,
            IdAllocator::new(runtime.clone(), 1).unwrap(),
            None,
            None,
            &root,
            crate::workspace::tests::catalog(),
        )
        .unwrap()
        .0,
    );
    let socket = runtime.join("eon.sock");
    let control = ControlListener::bind(&socket).unwrap();
    state.start_pump = control.start_pump(state.log.clone());
    let header = header(&root);
    let (pause, paused) = mpsc::channel();
    let (release, released) = mpsc::channel();
    let timeout = Duration::from_secs(10);
    let mut saves = 0;
    state.start_pump.durability.worker = Some(
        Worker::start_with(header.clone(), move |stage| {
            if stage == Stage::Rename {
                saves += 1;
                if saves == 2 {
                    pause.send(()).unwrap();
                    released.recv_timeout(timeout).unwrap();
                }
            }
            Ok(())
        })
        .unwrap(),
    );
    state.start_pump.durability.header = Some(header.clone());
    let inputs = crate::fixtures::inputs();
    state
        .publish_topology(&inputs, Some(&root), false, None)
        .unwrap();
    let disk = || {
        Checkpoint::decode(
            &fs::read(runtime.join("recovery.checkpoint")).unwrap(),
            &header,
            &[],
        )
        .unwrap()
        .core
    };
    assert_eq!(disk().sessions[0].tabs[0].popups.len(), 1);
    let focus = Request {
        consent: None,
        id: "focus-stopped-popup".into(),
        caller: None,
        action: Action::Workspace(WorkspaceAction::FocusId(pane.clone())),
    };
    let rename = Request {
        consent: None,
        id: "rename-during-focus".into(),
        caller: None,
        action: Action::RenamePane {
            pane,
            name: Some("saved".into()),
            tag: None,
        },
    };
    let (mut stream, inspection) = thread::scope(|scope| {
        let observer = scope.spawn(move || {
            paused.recv_timeout(timeout).unwrap();
            let mut stream = UnixStream::connect(&socket).unwrap();
            stream.write_all(&encode_request(&focus).unwrap()).unwrap();
            let inspection = send_action_from_until(
                &socket,
                None,
                Action::Workspace(WorkspaceAction::Inspect),
                Instant::now() + timeout,
            );
            release.send(()).unwrap();
            (stream, inspection.unwrap())
        });
        let reply = dispatch_control_request(rename, &mut state, &inputs, &root, &runtime, LIFE).0;
        assert!(
            matches!(reply, ControlResponse::Workspace(Response::Snapshot(_))),
            "{reply:?}"
        );
        observer.join().unwrap()
    });
    let ControlResponse::Workspace(Response::Snapshot(inspection)) = inspection else {
        panic!("{inspection:?}")
    };
    assert_eq!(
        inspection.tabs[0].popups.len(),
        1,
        "focus removed a popup before its own save"
    );
    assert_eq!(disk().sessions[0].tabs[0].popups.len(), 1);
    let deferred = state
        .start_pump
        .next_held()
        .expect("focus should await publication");
    control.serve_client(deferred, |incoming, peer| {
        dispatch(incoming, &mut state, &inputs, &root, &runtime, LIFE, peer)
    });
    stream.set_read_timeout(Some(timeout)).unwrap();
    let mut reply = vec![];
    stream.read_to_end(&mut reply).unwrap();
    let Response::Snapshot(snapshot) = decode_response(&reply).unwrap() else {
        panic!("focus did not return a snapshot");
    };
    assert!(snapshot.tabs[0].popups.is_empty());
    assert!(disk().sessions[0].tabs[0].popups.is_empty());
}

#[test]
fn saturated_terminal_send_has_no_effect_during_checkpoint_publication() {
    use crate::control::{ControlListener, ControlResponse, send_action_from_until};
    use crate::supervisor::tests::{lease_untouched, leased_window};
    use eon_workspace_protocol::current::{Action, Response, SendTarget, TerminalInput};

    let root = TempDir::private();
    let (mut state, lease, pane) = leased_window(&root);
    let socket = root.join("eon.sock");
    let control = ControlListener::bind(&socket).unwrap();
    let terminal = &state.sessions[0];
    let caller = sessions::terminal_identity(&terminal.id, terminal.run_id());
    let timeout = Duration::from_secs(10);
    let _stalled = control.stall_test_client(&caller, Instant::now() + timeout * 2);
    state.start_pump = control.start_pump(state.log.clone());

    let header = header(&root);
    prepare_runtime(&crate::generation::generation_directory(&root, LIFE)).unwrap();
    let (pause, paused) = mpsc::channel();
    let (release, released) = mpsc::channel();
    let worker = Worker::start_with(header.clone(), move |stage| {
        if stage == Stage::Rename {
            pause.send(()).unwrap();
            released.recv_timeout(timeout).unwrap();
        }
        Ok(())
    })
    .unwrap();
    state.start_pump.durability.header = Some(header);
    state.start_pump.durability.worker = Some(worker);
    let core = Core {
        revision: 1,
        sessions: vec![],
        shown_session: None,
        terminal_id_high_water: 0,
    };
    let reply = thread::scope(|scope| {
        let client = scope.spawn(move || {
            paused.recv_timeout(timeout).unwrap();
            let action = Action::SendTerminal {
                target: SendTarget::Id(pane),
                input: TerminalInput::Enter,
                force: true,
            };
            let reply =
                send_action_from_until(&socket, Some(caller), action, Instant::now() + timeout);
            release.send(()).unwrap();
            reply.unwrap()
        });
        state
            .publish_core(&crate::fixtures::inputs(), Some(&root), core, None, None)
            .unwrap();
        client.join().unwrap()
    });
    assert!(
        matches!(reply, ControlResponse::Workspace(Response::Failure(ref f)) if f.code == "supervisor-unavailable"),
        "{reply:?}"
    );
    assert!(lease_untouched(&lease), "refused send reached the terminal");
}

#[test]
fn a_stop_received_during_start_pump_publication_precedes_queued_changes() {
    use crate::control::{ControlListener, Incoming};
    use eon_workspace_protocol::{
        current::{Action, Request, WorkspaceAction, encode_request},
        stop,
    };
    use std::{io::Write, os::unix::net::UnixStream};

    let root = TempDir::private();
    let runtime = crate::generation::generation_directory(&root, LIFE);
    prepare_runtime(&runtime).unwrap();
    let control = ControlListener::bind(&runtime.join("eon.sock")).unwrap();
    let log = DiagnosticLog::open_in(Ok(root.join("logs")), LIFE, "eon");
    let mut pump = control.start_pump(log);
    let (pause, paused) = mpsc::channel();
    let (release, released) = mpsc::channel();
    let timeout = Duration::from_secs(5);
    pump.durability.worker = Some(
        Worker::start_with(header(&root), move |stage| {
            if stage == Stage::Rename {
                pause.send(()).unwrap();
                released.recv_timeout(timeout).unwrap();
            }
            Ok(())
        })
        .unwrap(),
    );
    pump.durability.header = Some(header(&root));
    let core = Core {
        revision: 1,
        terminal_id_high_water: 0,
        shown_session: None,
        sessions: vec![],
    };
    let mut core = core;
    pump.begin_checkpoint(&mut core, None).unwrap();
    paused.recv_timeout(timeout).unwrap();

    let socket = runtime.join("eon.sock");
    let connect = |bytes: &[u8]| {
        let mut stream = UnixStream::connect(&socket).unwrap();
        stream.write_all(bytes).unwrap();
        stream
    };
    let _queued = connect(
        &encode_request(&Request {
            consent: None,
            id: "new-tab".into(),
            caller: None,
            action: Action::Workspace(WorkspaceAction::CreateTab),
        })
        .unwrap(),
    );
    let _wrong_stop =
        connect(&stop::encode_request("g1-00000000000000000000000000000002").unwrap());
    pump.wait(Instant::now() + Duration::from_millis(100));
    let wrong_did_not_cancel = !pump.durability.stopping;

    let _stop = connect(&stop::encode_request(LIFE).unwrap());
    pump.wait(Instant::now() + Duration::from_millis(100));
    let cancelled = pump.durability.stopping;
    let first = pump.next_held().and_then(|client| client.incoming.ok());
    let next = pump.next_held().and_then(|client| client.incoming.ok());
    release.send(()).unwrap();
    pump.fence_checkpoint();

    assert!(wrong_did_not_cancel);
    assert!(cancelled);
    assert!(matches!(first, Some(Incoming::Stop(ref generation)) if generation == LIFE));
    assert!(matches!(next, Some(Incoming::Request(ref request)) if request.id == "new-tab"));
}

#[test]
fn stop_keeps_a_checkpoint_result_already_delivered_by_the_worker() {
    let root = TempDir::private();
    let runtime = crate::generation::generation_directory(&root, LIFE);
    prepare_runtime(&runtime).unwrap();
    let header = header(&root);
    let (pause, paused) = mpsc::channel();
    let (release, released) = mpsc::channel();
    let (worker_lifetime, terminated) = mpsc::channel::<()>();
    let mut pump = StartPump::default();
    let timeout = Duration::from_secs(5);
    pump.durability.worker = Some(
        Worker::start_with(header.clone(), move |stage| {
            // The sender drops only when the worker has sent its completion and exited.
            let _ = &worker_lifetime;
            if stage == Stage::DirectorySync {
                pause.send(()).unwrap();
                released.recv_timeout(timeout).unwrap();
            }
            Ok(())
        })
        .unwrap(),
    );
    pump.durability.header = Some(header.clone());
    let mut core = Core {
        revision: 1,
        terminal_id_high_water: 0,
        shown_session: None,
        sessions: vec![],
    };
    pump.begin_checkpoint(&mut core, None).unwrap();
    paused.recv_timeout(timeout).unwrap();
    assert!(pump.observe_stop_while_writing(LIFE));
    release.send(()).unwrap();
    assert_eq!(
        terminated.recv_timeout(timeout),
        Err(mpsc::RecvTimeoutError::Disconnected)
    );
    assert_eq!(pump.poll_checkpoint_completion(&core), Some(Ok(())));
    assert_eq!(pump.committed_checkpoint().unwrap().core, core);
    assert_eq!(
        Checkpoint::decode(
            &fs::read(runtime.join("recovery.checkpoint")).unwrap(),
            &header,
            &[]
        )
        .unwrap()
        .core,
        core
    );
    pump.fence_checkpoint();
}

#[test]
fn stop_during_the_first_save_replies_and_fences_before_cleanup() {
    use crate::test_support::{ChildGuard, wait_for};
    use eon_workspace_protocol::stop;
    use std::{
        env,
        io::{Read, Write},
        os::unix::net::{UnixListener, UnixStream},
        process::Command,
    };
    let root = TempDir::private();
    sessions::tests::script(&root.join("venus"), super::super::tests::ADMITTED_VENUS);
    sessions::tests::script(
        &root.join("orbit-wrapper"),
        &format!(
            "#!/bin/sh\necho start >> '{}'\nexec \"$ORBIT_BIN\" \"$@\"\n",
            root.join("starts").display(),
        ),
    );
    fs::write(
        root.join("config.toml"),
        "[terminal]\nfont_fallbacks = []\n[anima]\nenabled = false\n",
    )
    .unwrap();
    let gate = UnixListener::bind(root.join("worker.sock")).unwrap();
    gate.set_nonblocking(true).unwrap();
    let child = Command::new(env::current_exe().unwrap())
        .args(["--exact", "supervisor::durability::tests::crash_across_start_publication_never_replays_a_missing_or_live_run", "--nocapture"])
        .env("EON_TEST_START_REPLACEMENT", &root)
        .env("EON_TEST_HOSTLESS", &root)
        .env("EON_TEST_STOP_WRITER_GATE", root.join("worker.sock"))
        .env("EON_RUNTIME_DIR", &root)
        .env_remove("EON_WINDOW_RUNTIME_DIR")
        .env("EON_CONFIG_HOME", &root)
        .env("HOME", &root)
        .env("XDG_STATE_HOME", root.join("state"))
        .current_dir(&root)
        .spawn().unwrap();
    let mut child = ChildGuard::new(child);
    let timeout = Duration::from_secs(10);
    let mut held = wait_for("first save after rename", timeout, || {
        gate.accept().ok().map(|(stream, _)| stream)
    });
    let (generation, runtime) = fs::read_dir(root.join("generations"))
        .unwrap()
        .flatten()
        .find_map(|entry| {
            let path = entry.path();
            path.join("recovery.checkpoint")
                .exists()
                .then(|| (entry.file_name().into_string().unwrap(), path))
        })
        .unwrap();
    let mut stop = UnixStream::connect(runtime.join("eon.sock")).unwrap();
    stop.write_all(&stop::encode_request(&generation).unwrap())
        .unwrap();
    stop.set_read_timeout(Some(timeout)).unwrap();
    // The pump answers malformed requests while the writer is held. A
    // following connection proves that it has already received the Stop.
    let mut monitor = UnixStream::connect(runtime.join("eon.sock")).unwrap();
    monitor.set_read_timeout(Some(timeout)).unwrap();
    monitor
        .write_all(&[0xff; eon_workspace_protocol::current::HEADER_BYTES])
        .unwrap();
    let mut barrier = Vec::new();
    monitor.read_to_end(&mut barrier).unwrap();
    assert!(
        !barrier.is_empty(),
        "the pump ended before fencing its writer"
    );
    // The canonical file must remain available until the held writer completes.
    assert!(runtime.join("recovery.checkpoint").is_file());
    held.write_all(&[1]).unwrap();
    let mut reply = Vec::new();
    stop.read_to_end(&mut reply).unwrap();
    assert!(
        matches!(stop::decode_reply(&reply).unwrap(), stop::Reply::Stopped { terminals, .. } if terminals.is_empty())
    );
    assert!(child.wait().unwrap().success());
    assert_eq!(
        fs::read_to_string(root.join("replacement-result")).unwrap(),
        "exit 0"
    );
    assert!(!runtime.join("recovery.checkpoint").exists());
    assert!(!root.join("starts").exists());
}

fn launch_initial_pane(
    root: &std::path::Path,
    mut fail_confirmation_sync: bool,
) -> (
    WorkspaceSet,
    StartPump,
    Vec<RunningSession>,
    crate::session_registry::Registration,
) {
    let runtime = crate::generation::generation_directory(root, LIFE);
    prepare_runtime(&runtime).unwrap();
    let build = header(root).active_build;
    crate::generation::Identity::initial(LIFE, &build, None)
        .publish(&runtime)
        .unwrap();
    let mut inputs = crate::fixtures::inputs();
    inputs.orbit = root.join("orbit-wrapper");
    sessions::tests::script(
        &inputs.orbit,
        &format!(
            "#!/bin/sh\necho start >> '{}'\nexec \"$ORBIT_BIN\" \"$@\"\n",
            root.join("starts").display(),
        ),
    );
    let mut revision = 0;
    let mut fail_retry_file_sync = false;
    let canonical = runtime.join("recovery.checkpoint");
    let rename_race = root.join("checkpoint-rename-race");
    let worker = Worker::start_with(header(root), move |stage| {
        if stage == Stage::Write {
            fail_retry_file_sync = false;
        }
        if stage == Stage::FileSync && std::mem::take(&mut fail_retry_file_sync) {
            return Err(PublishError::Failed("confirmation file sync".into()));
        }
        if stage == Stage::Rename {
            if let Ok(bytes) = fs::read(&rename_race) {
                use std::io::Write;
                fs::remove_file(&rename_race).unwrap();
                crate::private_file::create(&canonical)
                    .unwrap()
                    .write_all(&bytes)
                    .unwrap();
            }
            revision += 1;
            crash_start_at(if revision == 1 {
                "before-intent"
            } else {
                "after-ready"
            });
        }
        if stage == Stage::DirectorySync && revision == 2 && fail_confirmation_sync {
            fail_confirmation_sync = false;
            fail_retry_file_sync = true;
            return Err(PublishError::Uncertain(
                "confirmation directory sync".into(),
            ));
        }
        Ok(())
    })
    .unwrap();
    let mut pump = StartPump::default();
    pump.durability.header = Some(header(root));
    pump.durability.worker = Some(worker);
    let registry = Registry::in_test_directory(root.join("state/eon/sessions"));
    let member = registry.create(None).unwrap();
    let log = DiagnosticLog::open_in(Ok(root.join("logs")), LIFE, "eon");
    let mut rows = Vec::new();
    let mut initial = crate::supervisor::InitialPane::pending(vec!["sleep".into(), "60".into()]);
    let (set, _) = WorkspaceSet::registered_pending(
        Some(registry),
        member.clone(),
        IdAllocator::new(runtime, 0).unwrap(),
        root.into(),
        None,
        crate::workspace::tests::catalog(),
        false,
        |_, _| unreachable!(),
        |op| {
            apply_session_operation(
                &inputs,
                root,
                &log,
                LIFE,
                &mut rows,
                &mut FailedStarts::default(),
                &mut pump,
                &mut initial,
                &mut Sockets::default(),
                op,
                PairStart::Later,
                None,
                None,
            )
        },
    )
    .unwrap();
    crash_start_at("after-confirmation");
    (set, pump, rows, member)
}

#[test]
fn uncertain_initial_confirmation_keeps_the_ready_run_and_reports_registration() {
    use super::super::{
        Action, ControlResponse, Dispatched, Incoming, Principal, Request, Response,
    };
    use super::super::{dispatch_as, request_id, tests::admission_state};

    let root = TempDir::private();
    let (set, mut pump, rows, member) = launch_initial_pane(&root, true);
    let report = pump.bootstrap_checkpoint_failure(Some(&member)).unwrap();
    let failure = pump.durability.last_checkpoint_failure.as_ref().unwrap();
    let effect = failure.checkpoint.as_ref().unwrap();
    assert_eq!(failure.code, "checkpoint-failed");
    assert_eq!(
        effect.durability,
        eon_workspace_protocol::current::Durability::Uncertain
    );
    assert_eq!(effect.started, [rows[0].id.clone()]);
    assert_eq!(effect.registrations, [member.id]);
    assert!(report.contains("save unconfirmed"));
    assert!(pump.durability.sync_pending());
    let runtime = crate::generation::generation_directory(&root, LIFE);
    let canonical = runtime.join("recovery.checkpoint");
    let pending = pump.durability.committed.as_mut().unwrap();
    pending.sections = crate::checkpoint::tests::fixture().sections;
    let intended = pending.encode().unwrap();
    let mut conflict = pending.clone();
    conflict.sections.push(crate::checkpoint::Section {
        name: "other".into(),
        required: false,
        payload: vec![],
    });
    let competing = conflict.encode().unwrap();
    let mut state = admission_state(&root, Some(set), rows);
    state.start_pump = pump;
    let mut inputs = crate::fixtures::inputs();
    inputs.orbit = root.join("orbit-wrapper");
    let request = Request {
        consent: None,
        id: request_id(),
        caller: Some(sessions::terminal_identity(
            &state.sessions[0].id,
            state.sessions[0].run_id(),
        )),
        action: Action::CreatePane {
            tab: None,
            argv: vec!["sleep".into(), "60".into()],
            focus: false,
        },
    };
    let start = |state: &mut SupervisorState| {
        dispatch_as(
            Incoming::Request(request.clone()),
            Principal::Owner,
            state,
            &inputs,
            &root,
            &runtime,
            LIFE,
        )
    };
    let starts = || fs::read_to_string(root.join("starts")).unwrap();
    let refused = |state: &mut SupervisorState, detail: &str| {
        let Dispatched::Reply(ControlResponse::Workspace(Response::Failure(failure)), _) =
            start(state)
        else {
            panic!("Start must be refused while {detail}");
        };
        assert_eq!(failure.code, "checkpoint-unavailable", "{failure:?}");
        assert!(failure.detail.contains("save unconfirmed"), "{failure:?}");
        assert!(failure.detail.contains(detail), "{failure:?}");
        assert!(state.start_pump.durability.sync_pending());
        assert_eq!(state.sessions.len(), 1);
        assert_eq!(starts(), "start\n");
        failure.detail
    };
    for (bytes, detail) in [
        (&competing, "checkpoint conflict"),
        (&intended, "confirmation file sync"),
    ] {
        fs::write(&canonical, bytes).unwrap();
        refused(&mut state, detail);
        assert_eq!(&fs::read(&canonical).unwrap(), bytes);
    }

    fs::write(&canonical, &competing).unwrap();
    let backup = root.join("checkpoint-backup");
    fs::rename(&canonical, &backup).unwrap();
    let entrant = b"another file appeared while the writer was publishing";
    fs::write(root.join("checkpoint-rename-race"), entrant).unwrap();
    let detail = refused(&mut state, "checkpoint conflict");
    assert!(detail.contains(canonical.to_str().unwrap()), "{detail}");
    assert!(
        detail.contains("outside this generation's runtime directory"),
        "{detail}"
    );
    assert_eq!(fs::read(&canonical).unwrap(), entrant);
    assert_eq!(fs::read(&backup).unwrap(), competing);
    let raced_backup = root.join("checkpoint-race-backup");
    fs::rename(&canonical, &raced_backup).unwrap();
    assert!(matches!(
        start(&mut state),
        Dispatched::Reply(ControlResponse::Workspace(Response::Snapshot(_)), _)
    ));
    assert!(!state.start_pump.durability.sync_pending());
    assert!(
        state
            .start_pump
            .durability
            .last_checkpoint_failure
            .is_none()
    );
    assert_eq!(state.sessions.len(), 2);
    assert_eq!(starts(), "start\nstart\n");
    assert_eq!(fs::read(backup).unwrap(), competing);
    assert_eq!(fs::read(raced_backup).unwrap(), entrant);
    let saved = Checkpoint::decode(&fs::read(&canonical).unwrap(), &header(&root), &[]).unwrap();
    assert_eq!(saved.sections, crate::checkpoint::tests::fixture().sections);
    // Stop after a successful Start confirmation must not force a redundant
    // publication of the exact core already saved by that confirmation.
    state.start_pump.durability.stopping = true;
    assert!(state.next_topology_checkpoint(false).unwrap().is_none());
    sessions::stop_managed_sessions(&mut state.sessions, Duration::from_secs(5)).unwrap();
}

#[test]
fn crash_across_start_publication_never_replays_a_missing_or_live_run() {
    use crate::{
        control, supervisor,
        test_support::{ChildGuard, wait_for},
    };
    use eon_workspace_protocol::current::{Action, Response, WorkspaceAction};
    use std::{
        env,
        os::unix::{net::UnixStream, process::ExitStatusExt},
        path::PathBuf,
        process::Command,
    };

    const TEST: &str = "supervisor::durability::tests::crash_across_start_publication_never_replays_a_missing_or_live_run";
    if let Some(root) = env::var_os("EON_TEST_START_CUT_ROOT").map(PathBuf::from) {
        launch_initial_pane(&root, false);
        panic!("Start did not reach the requested crash point");
    }
    if let Some(root) = env::var_os("EON_TEST_START_REPLACEMENT").map(PathBuf::from) {
        let mut inputs = crate::fixtures::inputs();
        inputs.orbit = root.join("orbit-wrapper");
        inputs.venus = root.join("venus");
        let result = supervisor::launch_current(
            &inputs,
            supervisor::LaunchMode::Workspace,
            &[],
            true,
            false,
            "eon",
            &supervisor::LaunchOptions {
                directory: env::var_os("EON_TEST_HOSTLESS").map(PathBuf::from),
                lifetime: env::var_os("EON_TEST_EXACT_LIFETIME").map(|_| LIFE.into()),
                ..Default::default()
            },
        );
        fs::write(
            root.join("replacement-result"),
            match result {
                Ok(status) => format!("exit {status}"),
                Err(error) => error,
            },
        )
        .unwrap();
        return;
    }
    for cut in [
        "before-intent",
        "damaged",
        "before-record",
        "empty-record",
        "after-ready",
        "after-confirmation",
    ] {
        let root = TempDir::private();
        let runtime = crate::generation::generation_directory(&root, LIFE);
        prepare_runtime(&runtime).unwrap();
        let header = header(&root);
        crate::generation::Identity::initial(LIFE, &header.active_build, None)
            .publish(&runtime)
            .unwrap();
        // The crashed supervisor had already allocated this lifetime.
        drop(
            supervisor::lock_supervisor_lifecycle(&supervisor::supervisor_lock_path(&root, LIFE))
                .unwrap(),
        );
        let image = env::current_exe().unwrap();
        let status = Command::new(&image)
            .args(["--exact", TEST])
            .env("EON_TEST_START_CUT_ROOT", &root)
            .env(
                CUT,
                if cut == "damaged" {
                    "before-intent"
                } else {
                    cut
                },
            )
            .status()
            .unwrap();
        assert_eq!(status.signal(), Some(9), "{cut}");

        let file = runtime.join("recovery.checkpoint");
        let record = crate::workspace::terminal_endpoint(&runtime, 1).with_extension("sock.record");
        let slot = fs::read(file).ok().map(|bytes| {
            let saved = Checkpoint::decode(&bytes, &header, &[]).unwrap();
            saved.core.sessions[0].tabs[0].columns[0].panes[0].clone()
        });
        if let Some(slot) = &slot {
            assert_eq!(
                slot.run.kind,
                if cut == "after-confirmation" {
                    RunKind::Confirmed
                } else {
                    RunKind::StartIntent
                }
            );
        }
        assert_eq!(slot.is_none(), matches!(cut, "before-intent" | "damaged"));
        if matches!(cut, "before-intent" | "damaged") {
            assert!(runtime.join(".recovery.checkpoint.tmp").is_file());
        }
        assert_eq!(
            record.exists(),
            matches!(cut, "empty-record" | "after-ready" | "after-confirmation")
        );
        if cut == "empty-record" {
            assert_eq!(fs::metadata(&record).unwrap().len(), 0);
        }
        let starts = || fs::read_to_string(root.join("starts")).unwrap_or_default();
        let live = matches!(cut, "after-ready" | "after-confirmation");
        assert_eq!(starts(), if live { "start\n" } else { "" });

        sessions::tests::script(&root.join("venus"), supervisor::tests::ADMITTED_VENUS);
        fs::write(
            root.join("config.toml"),
            "[terminal]\nfont_fallbacks = []\n[anima]\nenabled = false\n[shell]\ncommand = [\"sh\", \"-c\", \"exec sleep 60\"]\n",
        )
        .unwrap();
        if cut == "damaged" {
            crate::private_file::publish(&runtime.join("recovery.checkpoint"), b"invalid").unwrap();
        }
        let fresh = matches!(cut, "before-intent" | "before-record" | "damaged");
        let mut command = Command::new(&image);
        if fresh {
            command.env("EON_TEST_HOSTLESS", &root);
        }
        let child = command
            .args(["--exact", TEST, "--nocapture"])
            .env("EON_TEST_START_REPLACEMENT", &root)
            .env("EON_RUNTIME_DIR", &root)
            .env_remove("EON_WINDOW_RUNTIME_DIR")
            .env("EON_CONFIG_HOME", &root)
            .env("HOME", &root)
            .env("XDG_STATE_HOME", root.join("state"))
            .current_dir(&root)
            .spawn()
            .unwrap();
        let mut child = ChildGuard::new(child);
        let result = root.join("replacement-result");
        let bound = Duration::from_secs(10);
        if fresh {
            let (generation, sock, snapshot) = wait_for(
                "fresh replacement in same launch",
                bound,
                || {
                    assert!(!result.exists(), "{cut}: {:?}", fs::read_to_string(&result));
                    let entries = fs::read_dir(root.join("generations")).ok()?;
                    for entry in entries.flatten() {
                        let generation = entry.file_name().into_string().ok()?;
                        if generation == LIFE {
                            continue;
                        }
                        let sock = entry.path().join("eon.sock");
                        if let Ok(control::ControlResponse::Workspace(Response::Snapshot(snapshot))) =
                            control::send_action(&sock, Action::Workspace(WorkspaceAction::Inspect))
                            && snapshot
                                .tabs
                                .iter()
                                .any(|tab| tab.panes().any(|pane| pane.live))
                        {
                            return Some((generation, sock, snapshot));
                        }
                    }
                    None
                },
            );
            assert!(snapshot.recovery.is_none());
            assert!(!runtime.join("identity").exists());
            assert!(!runtime.join("recovery.checkpoint").exists());
            if cut == "damaged" {
                let entries = fs::read_dir(&runtime)
                    .unwrap()
                    .collect::<Result<Vec<_>, _>>()
                    .unwrap();
                assert_eq!(entries.len(), 1);
                assert!(
                    entries[0]
                        .file_name()
                        .to_string_lossy()
                        .starts_with("recovery.checkpoint.preserved.")
                );
                assert_eq!(fs::read(entries[0].path()).unwrap(), b"invalid");
            }
            assert!(matches!(
                control::send_stop_on(UnixStream::connect(sock).unwrap(), &generation).unwrap(),
                eon_workspace_protocol::stop::Reply::Stopped { .. }
            ));
        } else if live {
            let sock = runtime.join("eon.sock");
            let slot = slot.unwrap();
            let snapshot = wait_for("replacement snapshot", bound, || {
                assert!(!result.exists(), "{cut}: {:?}", fs::read_to_string(&result));
                match control::send_action(&sock, Action::Workspace(WorkspaceAction::Inspect)) {
                    Ok(control::ControlResponse::Workspace(Response::Snapshot(s))) => Some(s),
                    _ => None,
                }
            });
            assert_eq!(snapshot.recovery.unwrap().code, "checkpoint-restored");
            let pane = &snapshot.tabs[0].columns[0].panes[0];
            assert_eq!(pane.id, slot.id);
            assert!(pane.live);
            let status = control::probe_generation_runtime(&sock).unwrap();
            assert_eq!(status.terminal_inventory.len(), 1);
            assert_eq!(status.terminal_inventory[0].terminal, slot.run.terminal_id);
            assert_eq!(status.terminal_inventory[0].run, slot.run.run_id);
            assert!(matches!(
                control::send_stop_on(UnixStream::connect(sock).unwrap(), LIFE).unwrap(),
                eon_workspace_protocol::stop::Reply::Stopped { .. }
            ));
        }
        let result = wait_for("replacement completed", bound, || {
            fs::read_to_string(&result).ok()
        });
        assert!(child.wait().unwrap().success());
        let expected = if live || fresh { "exit 0" } else { "record" };
        assert!(result.contains(expected), "{cut}: {result}");
        if fresh {
            assert!(!result.contains("retained"), "{cut}: {result}");
            assert_eq!(
                crate::generation::NamespaceLock::acquire(
                    crate::generation::Namespace::standalone(&root)
                )
                .unwrap()
                .select(&header.active_build)
                .unwrap(),
                None
            );
        }
        assert_eq!(
            starts(),
            if live || fresh { "start\n" } else { "" },
            "{cut}"
        );
    }
}

#[test]
fn hostless_recovery_refuses_unsafe_checkpoint_and_never_redirects_exact_attach() {
    use std::{env, process::Command};
    const TEST: &str = "supervisor::durability::tests::crash_across_start_publication_never_replays_a_missing_or_live_run";
    for case in [
        "damaged-exact",
        "unsafe",
        "exact",
        "version",
        "required",
        "build",
        "identity",
    ] {
        let root = TempDir::private();
        let runtime = crate::generation::generation_directory(&root, LIFE);
        prepare_runtime(&runtime).unwrap();
        let header = header(&root);
        crate::generation::Identity::initial(LIFE, &header.active_build, None)
            .publish(&runtime)
            .unwrap();
        drop(
            crate::supervisor::lock_supervisor_lifecycle(&crate::supervisor::supervisor_lock_path(
                &root, LIFE,
            ))
            .unwrap(),
        );
        let canonical = runtime.join("recovery.checkpoint");
        let mut saved = crate::checkpoint::tests::fixture();
        saved.header = header;
        let bytes = match case {
            "damaged-exact" => Some(b"invalid".to_vec()),
            "version" => {
                let mut bytes = saved.encode().unwrap();
                bytes[4] = 2;
                Some(bytes)
            }
            "required" => {
                saved.sections.push(crate::checkpoint::Section {
                    name: "future-required".into(),
                    required: true,
                    payload: vec![],
                });
                Some(saved.encode().unwrap())
            }
            "build" => {
                saved.header.active_build = "g1-44444444444444444444444444444444".into();
                Some(saved.encode().unwrap())
            }
            _ => None,
        };
        if let Some(bytes) = &bytes {
            crate::private_file::publish(&canonical, bytes).unwrap();
        }
        if case == "identity" {
            crate::private_file::publish(&runtime.join("identity"), b"invalid").unwrap();
        }
        if case == "unsafe" {
            std::os::unix::fs::symlink(root.join("elsewhere"), &canonical).unwrap();
        }
        let mut child = Command::new(env::current_exe().unwrap());
        child
            .args(["--exact", TEST, "--nocapture"])
            .env("EON_TEST_START_REPLACEMENT", &root)
            .env("EON_RUNTIME_DIR", &root)
            .env_remove("EON_WINDOW_RUNTIME_DIR")
            .env("EON_CONFIG_HOME", &root)
            .env("HOME", &root)
            .env("XDG_STATE_HOME", root.join("state"))
            .current_dir(&root);
        if matches!(case, "exact" | "damaged-exact") {
            child.env("EON_TEST_EXACT_LIFETIME", "1");
        }
        let result = child.output().unwrap();
        assert!(result.status.success(), "{result:?}");
        let result = fs::read_to_string(root.join("replacement-result")).unwrap();
        match case {
            "exact" => {
                assert!(result.contains("named lifetime has ended"), "{result}");
                assert!(!runtime.exists());
            }
            "damaged-exact" => {
                assert!(result.contains("named lifetime has ended"), "{result}");
                assert!(!runtime.join("identity").exists());
                assert!(!canonical.exists());
                let entries = fs::read_dir(&runtime)
                    .unwrap()
                    .collect::<Result<Vec<_>, _>>()
                    .unwrap();
                assert_eq!(entries.len(), 1);
                assert!(
                    entries[0]
                        .file_name()
                        .to_string_lossy()
                        .starts_with("recovery.checkpoint.preserved.")
                );
                assert_eq!(fs::read(entries[0].path()).unwrap(), b"invalid");
            }
            _ => {
                assert!(runtime.join("identity").exists());
                let path = if case == "identity" {
                    runtime.join("identity")
                } else {
                    canonical.clone()
                };
                assert!(result.contains(path.to_str().unwrap()), "{case}: {result}");
                assert!(result.contains("move"), "{case}: {result}");
                match case {
                    "unsafe" => {
                        assert!(result.contains("unsafe checkpoint"), "{result}");
                        assert_eq!(fs::read_link(&canonical).unwrap(), root.join("elsewhere"));
                    }
                    "identity" => {
                        assert!(result.contains("invalid private identity"), "{result}");
                        assert_eq!(fs::read(runtime.join("identity")).unwrap(), b"invalid");
                    }
                    _ => {
                        let code = if case == "build" {
                            "checkpoint-build-mismatch"
                        } else {
                            "checkpoint-unavailable"
                        };
                        assert!(result.contains(code), "{case}: {result}");
                        assert_eq!(fs::read(&canonical).unwrap(), bytes.unwrap());
                    }
                }
            }
        }
        assert!(
            fs::read_dir(root.join("generations"))
                .unwrap()
                .all(|entry| { entry.unwrap().file_name() == LIFE }),
            "no fresh lifetime without authorization"
        );
        assert!(!root.join("starts").exists());
    }
}

#[test]
fn confirming_older_checkpoint_keeps_newer_failure() {
    for (report_first, newer) in [(true, true), (false, true), (true, false)] {
        let root = TempDir::private();
        let runtime = crate::generation::generation_directory(&root, LIFE);
        prepare_runtime(&runtime).unwrap();
        let header = header(&root);
        crate::generation::Identity::initial(LIFE, &header.active_build, None)
            .publish(&runtime)
            .unwrap();
        let mut pump = StartPump::default();
        pump.durability.header = Some(header.clone());
        let mut first = true;
        pump.durability.worker = Some(
            Worker::start_with(header, move |stage| {
                if stage == Stage::DirectorySync && std::mem::take(&mut first) {
                    return Err(PublishError::Uncertain("save A".into()));
                }
                Ok(())
            })
            .unwrap(),
        );
        let core = crate::checkpoint::tests::fixture().core;
        let failure_a = pump.commit_checkpoint(core, None).unwrap_err();
        assert!(pump.durability.sync_pending());
        let revision = failure_a.unconfirmed_revision();
        assert!(revision.is_some());
        let report_a =
            super::super::structural::persistence_error(failure_a, vec![], vec![], vec![], vec![]);
        if report_first {
            pump.durability.report_failure(report_a, revision);
        }
        // Another observed process exit cannot publish while A still needs sync.
        let report_b = super::super::structural::persistence_error(
            Error::Io("save B failed".into()),
            vec![],
            vec!["terminal-99".into()],
            vec![],
            vec![],
        );
        if newer {
            pump.durability.report_failure(report_b.clone(), None);
        }
        let core = pump.begin_sync_confirmation().unwrap();
        let deadline = Instant::now() + Duration::from_secs(10);
        loop {
            if let Some(result) = pump.poll_checkpoint_completion(&core) {
                result.unwrap();
                break;
            }
            assert!(Instant::now() < deadline);
            thread::sleep(Duration::from_millis(1));
        }
        assert!(!pump.durability.sync_pending());
        assert_eq!(
            pump.durability.last_checkpoint_failure,
            newer.then_some(report_b)
        );
    }
}

#[test]
fn selection_while_save_is_unconfirmed_remains_scheduled() {
    let root = TempDir::private();
    let runtime = crate::generation::generation_directory(&root, LIFE);
    prepare_runtime(&runtime).unwrap();
    let header = header(&root);
    crate::generation::Identity::initial(LIFE, &header.active_build, None)
        .publish(&runtime)
        .unwrap();
    let (mut state, _lease, _) = crate::supervisor::tests::leased_window(&runtime);
    let mut once = true;
    state.start_pump.durability.header = Some(header.clone());
    state.start_pump.durability.worker = Some(
        Worker::start_with(header, move |stage| {
            if stage == Stage::DirectorySync && std::mem::take(&mut once) {
                return Err(PublishError::Uncertain("first save".into()));
            }
            Ok(())
        })
        .unwrap(),
    );
    let core = state
        .workspaces
        .as_ref()
        .unwrap()
        .recovery_core(1, &|id| live_run(&state.sessions, id))
        .unwrap();
    assert!(
        state
            .start_pump
            .commit_checkpoint(core, None)
            .unwrap_err()
            .uncertain()
    );
    let now = Instant::now();
    state.defer_checkpoint_selection(now);
    let deadline = now + SELECTION_INTERVAL;
    assert_eq!(state.start_pump.durability.selection, Some(deadline));
    // An overdue selection must not cause a busy idle loop while sync is blocked.
    assert_eq!(state.start_pump.durability.runnable_selection(), None);
    state.poll_checkpoint_selection(deadline, &crate::fixtures::inputs());
    assert_eq!(state.start_pump.durability.selection, Some(deadline));
    let core = state.start_pump.begin_sync_confirmation().unwrap();
    let timeout = Instant::now() + Duration::from_secs(10);
    loop {
        if let Some(result) = state.start_pump.poll_checkpoint_completion(&core) {
            result.unwrap();
            break;
        }
        assert!(Instant::now() < timeout);
        thread::sleep(Duration::from_millis(1));
    }
    assert_eq!(
        state.start_pump.durability.runnable_selection(),
        Some(deadline)
    );
    state.poll_checkpoint_selection(deadline, &crate::fixtures::inputs());
    assert!(state.start_pump.durability.selection.is_none());
}

#[test]
fn recovered_last_live_close_does_not_mutate_inert_tabs_before_consent() {
    use crate::checkpoint::{RunKind, Tab};
    use crate::supervisor::{close_target, close_workspace_column, tests::leased_window};
    use eon_workspace_protocol::current::{
        Action, CloseEnd, Request, Response, WorkspaceAction, WorkspaceTarget,
    };
    let root = TempDir::private();
    let runtime = crate::generation::generation_directory(&root, LIFE);
    prepare_runtime(&runtime).unwrap();
    let (mut state, lease, live) = leased_window(&runtime);
    let mut saved = state
        .workspaces
        .as_ref()
        .unwrap()
        .recovery_core(1, &|id| live_run(&state.sessions, id))
        .unwrap();
    let member = &mut saved.sessions[0];
    let mut stopped = member.tabs[0].columns[0].panes[0].clone();
    stopped.id = "p2".into();
    stopped.run = Run {
        kind: RunKind::Confirmed,
        terminal_id: "terminal-2".into(),
        run_id: "stopped-run".into(),
    };
    member.tabs[0].columns.push(crate::checkpoint::Column {
        panes: vec![stopped],
        expanded: "p2".into(),
    });
    member.tabs.push(Tab {
        id: "t2".into(),
        directory: root.as_os_str().as_encoded_bytes().to_vec(),
        columns: vec![],
        popups: vec![],
        selected_pane: None,
        selected_popup: None,
    });
    saved.terminal_id_high_water = 2;
    state.workspaces = Some(
        WorkspaceSet::restore_crashed(
            &saved,
            &state.sessions,
            IdAllocator::new(runtime.clone(), 1).unwrap(),
            None,
            None,
            &root,
            crate::workspace::tests::catalog(),
        )
        .unwrap()
        .0,
    );
    let before = state.workspaces.as_ref().unwrap().snapshot();
    let generation = state.component_generation.clone();
    let request = |action, end, tab| Request {
        id: crate::supervisor::request_id(),
        caller: None,
        action,
        consent: Some(Box::new(eon_workspace_protocol::current::CloseConsent {
            workspace: before.workspace.clone(),
            tab,
            generation: generation.clone(),
            end,
            runs: vec![],
            stopped: vec![],
            check_busy: false,
            override_ids: vec![],
        })),
    };
    let last = request(
        Action::ClosePane { pane: live },
        CloseEnd::Target,
        Some(before.tabs[0].id.clone()),
    );
    let answer = close_target(
        &last,
        &mut state,
        &runtime,
        &generation,
        "pane-close-failed",
    )
    .unwrap();
    assert!(matches!(answer, Response::Confirm(scope) if scope.end == CloseEnd::Window));
    let last = request(
        Action::Workspace(WorkspaceAction::CloseWorkspace {
            workspace: WorkspaceTarget::LocalId(before.workspace.clone()),
        }),
        CloseEnd::Session,
        None,
    );
    let answer = close_target(
        &last,
        &mut state,
        &runtime,
        &generation,
        "workspace-close-failed",
    )
    .unwrap();
    assert!(matches!(answer, Response::Confirm(scope) if scope.end == CloseEnd::Window));
    assert_eq!(state.workspaces.as_ref().unwrap().snapshot(), before);
    assert!(crate::supervisor::tests::lease_untouched(&lease));

    // A stopped-only Stack is a structural close. It still asks, names no live
    // runs in its consent, and does not send any stop to the remaining lease.
    let mut column = Request {
        id: crate::supervisor::request_id(),
        caller: None,
        action: Action::CloseColumn {
            pane: "p2".into(),
            consent: None,
        },
        consent: None,
    };
    let Response::Confirm(scope) =
        close_workspace_column(&column, None, &mut state, &runtime, &generation).unwrap()
    else {
        panic!("a stopped Stack must ask");
    };
    assert_eq!(scope.stopped, ["terminal-2"]);
    assert!(scope.terminals.is_empty());
    assert_eq!(scope.end, CloseEnd::Column);
    assert_eq!(state.workspaces.as_ref().unwrap().snapshot(), before);
    let consent = scope.consent().unwrap();
    column.id = crate::supervisor::request_id();
    column.action = Action::CloseColumn {
        pane: "p2".into(),
        consent: Some(consent.clone()),
    };
    let Response::Snapshot(after) =
        close_workspace_column(&column, Some(&consent), &mut state, &runtime, &generation).unwrap()
    else {
        panic!("stopped Stack close must keep window");
    };
    assert!(
        !after
            .tabs
            .iter()
            .flat_map(|tab| tab.panes())
            .any(|p| p.id == "p2")
    );
    assert!(after.tabs.iter().any(|tab| tab.id == "t2"));
    assert!(crate::supervisor::tests::lease_untouched(&lease));
    assert_eq!(state.sessions.len(), 1);
}

#[test]
fn stopped_column_scope_reports_removal_of_its_own_session() {
    use crate::checkpoint::RunKind;
    use crate::supervisor::{close_workspace_column, tests::leased_window};
    use eon_workspace_protocol::current::{Action, CloseEnd, Request, Response};

    let root = TempDir::private();
    let runtime = crate::generation::generation_directory(&root, LIFE);
    prepare_runtime(&runtime).unwrap();
    let (mut state, lease, _) = leased_window(&runtime);
    let mut saved = state
        .workspaces
        .as_ref()
        .unwrap()
        .recovery_core(1, &|id| live_run(&state.sessions, id))
        .unwrap();
    let mut stopped = saved.sessions[0].clone();
    stopped.id = "s2".into();
    stopped.persistent_id = None;
    let tab = &mut stopped.tabs[0];
    tab.id = "t2".into();
    tab.columns[0].panes[0].id = "p2".into();
    tab.columns[0].panes[0].run = Run {
        kind: RunKind::Confirmed,
        terminal_id: "terminal-2".into(),
        run_id: "stopped-run".into(),
    };
    tab.columns[0].expanded = "p2".into();
    tab.selected_pane = Some("p2".into());
    stopped.active_tab = Some("t2".into());
    saved.shown_session = Some(stopped.id.clone());
    saved.sessions.push(stopped);
    saved.terminal_id_high_water = 2;
    state.workspaces = Some(
        WorkspaceSet::restore_crashed(
            &saved,
            &state.sessions,
            IdAllocator::new(runtime.clone(), 1).unwrap(),
            None,
            None,
            &root,
            crate::workspace::tests::catalog(),
        )
        .unwrap()
        .0,
    );
    let before = state.workspaces.as_ref().unwrap().snapshot();
    let generation = state.component_generation.clone();
    let mut request = Request {
        id: crate::supervisor::request_id(),
        caller: None,
        action: Action::CloseColumn {
            pane: "p2".into(),
            consent: None,
        },
        consent: None,
    };
    let Response::Confirm(scope) =
        close_workspace_column(&request, None, &mut state, &runtime, &generation).unwrap()
    else {
        panic!("closing a stopped session must ask");
    };
    assert_eq!(scope.end, CloseEnd::Session);
    assert_eq!(scope.stopped, ["terminal-2"]);
    assert!(scope.terminals.is_empty());
    assert_eq!(state.workspaces.as_ref().unwrap().snapshot(), before);
    let consent = scope.consent().unwrap();
    request.id = crate::supervisor::request_id();
    request.action = Action::CloseColumn {
        pane: "p2".into(),
        consent: Some(consent.clone()),
    };
    let Response::Snapshot(after) =
        close_workspace_column(&request, Some(&consent), &mut state, &runtime, &generation)
            .unwrap()
    else {
        panic!("the other session must survive");
    };
    assert_eq!(after.workspace, saved.sessions[0].id);
    assert_eq!(
        state
            .workspaces
            .as_ref()
            .unwrap()
            .recovery_core(1, &|id| live_run(&state.sessions, id))
            .unwrap()
            .sessions
            .len(),
        1
    );
    assert!(crate::supervisor::tests::lease_untouched(&lease));
}

#[test]
fn stopped_column_selects_live_popup_and_toggle_admits_close() {
    use crate::admission::Effect;
    use crate::checkpoint::{Popup, RunKind};
    use crate::supervisor::{close_workspace_column, tests::leased_window};
    use eon_workspace_protocol::current::{Action, CloseEnd, InvokeIntent, Request, Response};

    for busy_survivor in [false, true] {
        let root = TempDir::private();
        let runtime = crate::generation::generation_directory(&root, LIFE);
        prepare_runtime(&runtime).unwrap();
        let (mut state, lease, pane) = leased_window(&runtime);
        let mut saved = state
            .workspaces
            .as_ref()
            .unwrap()
            .recovery_core(1, &|id| live_run(&state.sessions, id))
            .unwrap();
        let tab = &mut saved.sessions[0].tabs[0];
        let live = tab.columns[0].panes[0].run.clone();
        let stopped = |number| Run {
            kind: RunKind::Confirmed,
            terminal_id: format!("terminal-{number}"),
            run_id: format!("stopped-run-{number}"),
        };
        tab.columns[0].panes[0].run = stopped(2);
        for (id, entry, run) in [("u1", "files", stopped(3)), ("u2", "git", live)] {
            tab.popups.push(Popup {
                id: id.into(),
                entry: entry.into(),
                label: entry.into(),
                launch_directory: tab.directory.clone(),
                run,
            });
        }
        let peer = if busy_survivor {
            let (session, peer, _) = sessions::tests::tombstoned_session(
                &runtime,
                4,
                orbit_protocol::management::TerminationReason::NaturalExit,
            );
            state.sessions.push(session);
            tab.popups.push(Popup {
                id: "u3".into(),
                entry: "agent".into(),
                label: "Agent".into(),
                launch_directory: tab.directory.clone(),
                run: live_run(&state.sessions, "terminal-4").unwrap(),
            });
            state.attention = Some(crate::attention::Attention::new(true));
            Some(peer)
        } else {
            None
        };
        saved.terminal_id_high_water = if busy_survivor { 4 } else { 3 };
        let mut catalog = crate::workspace::tests::catalog();
        catalog
            .entries
            .iter_mut()
            .find(|entry| entry.id == "git")
            .unwrap()
            .keep_alive = false;
        state.workspaces = Some(
            WorkspaceSet::restore_crashed(
                &saved,
                &state.sessions,
                IdAllocator::new(runtime.clone(), 1).unwrap(),
                None,
                None,
                &root,
                catalog,
            )
            .unwrap()
            .0,
        );
        let generation = state.component_generation.clone();
        let mut request = Request {
            id: crate::supervisor::request_id(),
            caller: None,
            action: Action::CloseColumn {
                pane: pane.clone(),
                consent: None,
            },
            consent: None,
        };
        let Response::Confirm(scope) =
            close_workspace_column(&request, None, &mut state, &runtime, &generation).unwrap()
        else {
            panic!("closing the stopped column must ask");
        };
        assert_eq!(scope.end, CloseEnd::Column);
        let consent = scope.consent().unwrap();
        request.id = crate::supervisor::request_id();
        request.action = Action::CloseColumn {
            pane,
            consent: Some(consent.clone()),
        };
        let Response::Snapshot(after) =
            close_workspace_column(&request, Some(&consent), &mut state, &runtime, &generation)
                .unwrap()
        else {
            panic!("the live popup must survive");
        };
        assert_eq!(
            after.tabs[0].selected_popup.as_deref(),
            Some(if busy_survivor { "u3" } else { "u2" })
        );
        if let Some(peer) = peer {
            assert!(crate::supervisor::tests::lease_untouched(&peer));
            continue;
        }
        assert!(crate::supervisor::tests::lease_untouched(&lease));
        let toggle = Action::InvokePopup {
            tab: after.tabs[0].id.clone(),
            entry: "git".into(),
            intent: InvokeIntent::Toggle,
            expected_instance: Some("u2".into()),
        };
        assert!(
            crate::workspace::required_effects(
                &toggle,
                Some((state.workspaces.as_ref().unwrap(), None))
            )
            .effects
            .contains(Effect::Close)
        );
    }
}
