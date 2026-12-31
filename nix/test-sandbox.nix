# `eon-test`: runs the Rust test suites so they cannot reach a live Eon
# session, with only the toolchain variables of the calling `nix develop`
# shell, plus test controls and the variables that point Orbit's tests at a server.
#
# On Linux the suites run inside bubblewrap, with private PID, network and
# /dev, and empty /tmp and /run that hide the session's Wayland, D-Bus and Eon
# sockets. Without arguments it runs workspace executable tests, workspace
# doctests, mac-proof's Linux-only list guard over the root and lab workspaces,
# then installer executable tests. Each step finishes its selected tests; a
# failed step prevents later steps.
#
# macOS has no such namespaces, so the suites share the host's processes,
# network and files. There eon-test refuses while this user runs an Eon
# supervisor and gives the suites a fresh private HOME, TMPDIR and runtime
# root. Without arguments it runs the workspace suites and the mac-proof guard;
# the installer is Linux-only.
{ pkgs, rustToolchain, r9BaselineCli, r9CompatFilter }:
let
  testTools = import ./test-tools.nix { inherit pkgs; };
  orbitPrebuild = runner: envPrefix: ''
    # Eon Runtime's lease tests run the Orbit at ORBIT_BIN: this workspace's,
    # unless the caller names another.
    if [ -z "''${ORBIT_BIN:-}" ]; then
      orbit_q=(-q); [ "''${EON_TEST_VERBOSE:-0}" != 1 ] || orbit_q=()
      ${runner} cargo build --locked --offline "''${orbit_q[@]}" --package eon-orbit
      target=''${CARGO_TARGET_DIR:-''${CARGO_BUILD_TARGET_DIR:-target}}
      case $target in /*) ;; *) target=$root/$target ;; esac
      environment+=(${envPrefix}"$target/debug/eon-orbit")
    fi
  '';
  nextestThreads = entry: ''
    if [[ ''${NEXTEST_TEST_THREADS:-} =~ ^(\+?[0-9]*[1-9][0-9]*|num-cpus)$ ]]; then
      environment+=(${entry})
    elif [ -n "''${NEXTEST_TEST_THREADS:-}" ]; then
      (
        export LC_ALL=C
        shown=''${NEXTEST_TEST_THREADS:0:64}
        [ "''${#NEXTEST_TEST_THREADS}" -le 64 ] || shown+=...
        printf 'eon-test: ignoring NEXTEST_TEST_THREADS="%s" (expected a positive integer or num-cpus)\n' "''${shown//[^[:print:]]/?}" >&2
      ) || true
    fi
  '';
  linuxNextestThreads = nextestThreads ''--setenv NEXTEST_TEST_THREADS "$NEXTEST_TEST_THREADS"'';
  macosNextestThreads = nextestThreads ''"NEXTEST_TEST_THREADS=$NEXTEST_TEST_THREADS"'';
  platformNextestThreads = if pkgs.stdenv.isLinux then linuxNextestThreads else macosNextestThreads;
  tests = runner: installer: ''
    cq=(--cargo-quiet); sl=(); doc=(-q)
    if [ "''${EON_TEST_VERBOSE:-0}" = 1 ]; then cq=(); sl=(--status-level pass); doc=(); fi
    # Nextest selects its own pager. Pass the policy through the isolated command.
    pager=(--no-pager)
    for arg in "$@"; do case $arg in
      --) break ;; --no-pager) pager=() ;; --cargo-quiet | --cargo-verbose) cq=() ;;
    esac; done
    case "''${1:-}" in
      r9-compat)
        sha256sum -- "$EON_R9_BASELINE_CLI"
        ${runner} ${testTools.cargoNextest}/bin/cargo-nextest nextest run --locked --offline \
          -p eon-runtime --no-tests=fail --no-capture -E '${r9CompatFilter}'
        ;;
      list)
        shift
        ${runner} ${testTools.cargoNextest}/bin/cargo-nextest nextest list --locked --offline "''${pager[@]}" "''${cq[@]}" "$@"
        ;;
      --doc)
        for arg in "$@"; do
          case $arg in
            --) break ;;
            --quiet | --verbose) doc=() ;;
            -[!-]*)
              f=''${arg#-}; pre=''${f%%[pFjZ]*}
              case $pre in *[vq]*) doc=() ;; esac ;;
          esac
        done
        ${runner} cargo test --locked --offline "''${doc[@]}" "$@"
        ;;
      *)
        progress=(--show-progress=none)
        ${pkgs.lib.optionalString (runner != "sandbox") ''
          # Keep automatic progress on interactive terminals outside bubblewrap.
          if [[ -t 0 && -t 1 && -t 2 && ''${TERM:-dumb} != dumb ]]; then progress=(); fi
        ''}
        no_fail_fast=
        for arg in "$@"; do case $arg in
          --) break ;; --no-fail-fast | --nff | --fail-fast | --ff | --max-fail | --max-fail=*) no_fail_fast=1 ;;
          --no-run) no_fail_fast=1; sl=(); progress=() ;;
          --show-progress | --show-progress=* | --hide-progress-bar) progress=() ;;
          --status-level | --status-level=*) sl=() ;;
        esac; done
        run_flags=("''${pager[@]}" "''${progress[@]}" "''${cq[@]}" "''${sl[@]}")
        if [ "$#" -gt 0 ]; then
          if [ -z "$no_fail_fast" ]; then set -- --no-fail-fast "$@"; fi
          ${runner} ${testTools.cargoNextest}/bin/cargo-nextest nextest run --locked --offline "''${run_flags[@]}" "$@"
        else
          ${runner} ${testTools.cargoNextest}/bin/cargo-nextest nextest run --locked --offline "''${run_flags[@]}" --no-fail-fast --workspace
          ${runner} cargo test --locked --offline "''${doc[@]}" --workspace --doc
          ${runner} ${testTools.cargoNextest}/bin/cargo-nextest nextest run --locked --offline "''${run_flags[@]}" --manifest-path lab/Cargo.toml -p mac-proof -E 'test(=run::macos_tests::tests::linux_only_list_matches_this_workspace)'
          ${pkgs.lib.optionalString installer ''
            ${runner} ${testTools.cargoNextest}/bin/cargo-nextest nextest run --locked --offline "''${run_flags[@]}" --no-fail-fast --manifest-path installer/Cargo.toml
          ''}
        fi
        ;;
    esac
  '';
  macos = ''
    if ! pkg-config --exists libghostty-vt-static 2>/dev/null || [ -z "''${EON_VENUS_FONT_DIRS:-}" ] || ! command -v cargo >/dev/null; then
      echo "eon-test: the dev shell toolchain is missing; run it as nix develop -c eon-test" >&2
      exit 1
    fi
    # A suite that scans or signals processes could reach a live Eon, so
    # refuse while this user runs a supervisor: eon or eonbase, or the
    # executable that makeWrapper names .eon-wrapped. Inside an Eon terminal
    # the supervisor can be an ancestor, which pgrep skips without -a.
    running=0
    /usr/bin/pgrep -a -U "$(id -u)" -x '\.?eon(base)?(-wrapped)?' >/dev/null || running=$?
    case $running in
      0)
        echo "eon-test: an Eon supervisor of this user is running, or one an earlier run left behind; quit it first, since macOS cannot isolate the suites from its processes" >&2
        exit 1
        ;;
      1) ;;
      *)
        echo "eon-test: cannot list this user's processes to check for a running Eon" >&2
        exit 1
        ;;
    esac
    echo "eon-test: macOS has no namespaces; the suites share this machine's processes, network and files, with only HOME, TMPDIR and the runtime root private" >&2

    # macOS socket paths hold 103 bytes, so the suites' runtime roots need a
    # TMPDIR of at most 7 bytes, and a fresh one, so that stale test
    # directories cannot lengthen them.
    private=
    for name in {0..9} {a..z}; do
      if mkdir -m 700 "/tmp/e$name" 2>/dev/null; then
        private=/tmp/e$name
        break
      fi
    done
    if [ -z "$private" ]; then
      echo "eon-test: no free private directory /tmp/e<0-9a-z>; remove stale ones" >&2
      exit 1
    fi
    trap 'rm -rf "$private"' EXIT
    # Venus's tests build their font database without EON_VENUS_FONT_DIRS,
    # and on macOS it reads only the system and user font folders.
    mkdir -p "$private/home/Library/Fonts"
    IFS=: read -ra fonts <<< "$EON_VENUS_FONT_DIRS"
    ln -s "''${fonts[@]}" "$private/home/Library/Fonts/"
    # Without XDG_RUNTIME_DIR, Eon's macOS runtime root is this user's shared
    # /tmp/eon-<uid>.
    mkdir -m 700 "$private/r"

    root=$(git rev-parse --show-toplevel)
    cd "$root"
    export CARGO_HOME="''${CARGO_HOME:-$HOME/.cargo}"
    cargo fetch --locked
    cargo fetch --locked --manifest-path lab/Cargo.toml

    # Inside an Eon terminal, Eon's managed command directory shadows tools
    # such as bash and nu; keep it off the suites' PATH.
    path=
    IFS=: read -ra entries <<< "$PATH"
    for entry in "''${entries[@]}"; do
      case $entry in
        */libexec/eon/bin) ;;
        *) path=''${path:+$path:}$entry ;;
      esac
    done

    environment=(PATH="$path" HOME="$private/home" TMPDIR="$private" XDG_RUNTIME_DIR="$private/r" EON_TEST_SANDBOX=1)
    while read -r -d "" entry; do
      name=''${entry%%=*}
      case $name in
        CARGO_* | RUST* | NIX_* | PKG_CONFIG* | CC | CXX | AR | AS | LD | NM | \
          OBJCOPY | OBJDUMP | RANLIB | READELF | SIZE | STRINGS | STRIP | \
          BEND_* | EON_VENUS_FONT_DIRS | EON_VENUS_UI_FONT_DIR | EON_VENUS_TEST_* | \
          SDKROOT* | DEVELOPER_DIR* | MACOSX_DEPLOYMENT_TARGET* | \
          ORBIT_* | MISMATCHED_WORKER | EON_TEST_QUICK_* | EON_R9_BASELINE_CLI | \
          LANG | LC_ALL | USER | LOGNAME | SOURCE_DATE_EPOCH)
          environment+=("$entry")
          ;;
      esac
    done < <(env -0)
    ${macosNextestThreads}

    isolated() {
      env -i "''${environment[@]}" "$@"
    }

    ${orbitPrebuild "isolated" "ORBIT_BIN="}

    ${tests "isolated" false}
  '';
  eonTestBin = pkgs.writeShellApplication {
    name = "eon-test";
    runtimeInputs = testTools.eonTestOnly ++ testTools.common;
    text = ''
      export EON_R9_BASELINE_CLI=${r9BaselineCli}
    '' + (if pkgs.stdenv.isLinux then ''
    if ! pkg-config --exists libghostty-vt-static 2>/dev/null || [ -z "''${FONTCONFIG_FILE:-}" ] || ! command -v cargo >/dev/null; then
      echo "eon-test: the dev shell toolchain is missing; run it as nix develop -c eon-test" >&2
      exit 1
    fi
    if ! bwrap --unshare-all --ro-bind / / true; then
      echo "eon-test: bubblewrap cannot create a sandbox; unprivileged user namespaces are required" >&2
      exit 1
    fi

    root=$(git rev-parse --show-toplevel)
    cd "$root"
    export CARGO_HOME="''${CARGO_HOME:-$HOME/.cargo}"

    # HOME cannot isolate the EON-C43 policy/queue: production uses the OS account.
    account=$(getent passwd "$(id -u)") || {
      echo "eon-test: cannot resolve the OS account home" >&2
      exit 1
    }
    IFS=: read -r account_name _ account_uid account_gid _ account_home _ <<< "$account"
    # Bench runtime socket paths require a UID of at most four digits.
    sandbox_uid=$account_uid
    if [ "$sandbox_uid" -gt 9999 ]; then
      sandbox_uid=1000
    fi
    case $account_home in
      /*) ;;
      *) echo "eon-test: OS account home must be absolute" >&2; exit 1 ;;
    esac
    protected=()
    hidden=()
    for directory in "$account_home/.config/eon" "$account_home/.local/state/eon"; do
      directory=$(realpath -m -- "$directory")
      protected+=("$directory")
      if [ -d "$directory" ]; then
        hidden+=(--tmpfs "$directory")
      elif [ -e "$directory" ]; then
        echo "eon-test: canonical Eon path is not a directory: $directory" >&2
        exit 1
      fi
    done

    writable_path_allowed() {
      local directory=''${1%/} excluded
      shift
      for excluded in "$@"; do
        excluded=''${excluded%/}
        case $directory/ in "$excluded/"*) return 1 ;; esac
        case $excluded/ in "$directory/"*) return 1 ;; esac
      done
      return 0
    }

    # Pure path checks cover absent policy directories without touching real state.
    probe_protected=(/tmp/eon-test-writable-check/.config/eon /tmp/eon-test-writable-check/.local/state/eon)
    for directory in /tmp/eon-test-writable-check /tmp/eon-test-writable-check/.config \
      "''${probe_protected[@]}" /tmp/eon-test-writable-check/.local/state/eon/target /; do
      if writable_path_allowed "$directory" "''${probe_protected[@]}"; then
        echo "eon-test: writable-parent isolation self-check failed: $directory" >&2
        exit 1
      fi
    done
    writable_path_allowed /tmp/eon-test-writable-check/.config/eon-other "''${probe_protected[@]}" || exit 1

    writable_paths=("$root" "$CARGO_HOME")
    for target in "''${CARGO_TARGET_DIR:-}" "''${CARGO_BUILD_TARGET_DIR:-}"; do
      if [ -n "$target" ]; then
        # Cargo resolves a relative target directory against the repository.
        case $target in
          /*) ;;
          *) target=$root/$target ;;
        esac
        writable_paths+=("$target")
      fi
    done
    writable=()
    normalized_writable=()
    for directory in "''${writable_paths[@]}"; do
      directory=$(realpath -m -- "$directory")
      if ! writable_path_allowed "$directory" "''${protected[@]}"; then
        echo "eon-test: writable path $directory overlaps canonical Eon policy/state" >&2
        exit 1
      fi
      normalized_writable+=("$directory")
    done
    # Validate all paths before creating any of them or fetching crates.
    for directory in "''${normalized_writable[@]}"; do
      mkdir -p "$directory"
      writable+=(--bind "$directory" "$directory")
    done

    sandbox_private=$(mktemp -d)
    trap 'rm -rf "$sandbox_private"' EXIT
    printf '%s:x:%s:%s:Eon isolated test account:/tmp/eon-slot-account:/bin/sh\n' \
      "$account_name" "$sandbox_uid" "$account_gid" > "$sandbox_private/passwd"
    printf 'passwd: files\ngroup: files\n' > "$sandbox_private/nsswitch.conf"

    # The sandbox has no network, so fetch the locked crates first.
    cargo fetch --locked
    cargo fetch --locked --manifest-path installer/Cargo.toml
    cargo fetch --locked --manifest-path lab/Cargo.toml

    # Inside an Eon terminal, Eon's managed command directory shadows tools
    # such as bash and nu; keep it off the sandbox PATH.
    path=
    IFS=: read -ra entries <<< "$PATH"
    for entry in "''${entries[@]}"; do
      case $entry in
        */libexec/eon/bin) ;;
        *) path=''${path:+$path:}$entry ;;
      esac
    done

    environment=(--clearenv --setenv PATH "$path" --setenv LD_LIBRARY_PATH "${pkgs.lib.getLib pkgs.fontconfig}/lib")
    while read -r -d "" entry; do
      name=''${entry%%=*}
      case $name in
        CARGO_* | RUST* | NIX_* | PKG_CONFIG* | CC | CXX | AR | AS | LD | NM | \
          OBJCOPY | OBJDUMP | RANLIB | READELF | SIZE | STRINGS | STRIP | \
          BEND_* | FONTCONFIG_FILE | EON_VENUS_UI_FONT_DIR | EON_VENUS_TEST_* | \
          ORBIT_* | MISMATCHED_WORKER | EON_TEST_QUICK_* | EON_R9_BASELINE_CLI | \
          EON_BENCH_CLOSE_BENCH | EON_BENCH_CLOSE_EON | EON_BENCH_CLOSE_OUT | \
          LANG | LC_ALL | USER | LOGNAME | SOURCE_DATE_EPOCH)
          environment+=(--setenv "$name" "''${entry#*=}")
          ;;
      esac
    done < <(env -0)
    ${linuxNextestThreads}

    probe_mounts=()
    sandbox() {
      # Bind destinations must not traverse host symlinks. NixOS /etc files
      # commonly point through /etc/static into the store. Reconstruct /etc
      # in this mount namespace instead of mounting over those store targets:
      # aliases such as /etc/static/nsswitch.conf must still see the host's
      # files. Refresh each launch: transient entries (for example
      # ldconfig's ld.so.cache~) can disappear while a suite is running.
      local entry target etc_mounts=(--tmpfs /etc)
      shopt -s nullglob dotglob
      for entry in /etc/*; do
        case $entry in /etc/passwd | /etc/nsswitch.conf) continue ;; esac
        if [ -L "$entry" ]; then
          target=$(readlink -- "$entry") || continue
          etc_mounts+=(--symlink "$target" "$entry")
        else
          etc_mounts+=(--ro-bind-try "$entry" "$entry")
        fi
      done
      shopt -u nullglob dotglob
      etc_mounts+=(
        --ro-bind "$sandbox_private/passwd" /etc/passwd
        --ro-bind "$sandbox_private/nsswitch.conf" /etc/nsswitch.conf
        --remount-ro /etc
      )
      bwrap --die-with-parent --new-session --unshare-all \
        --unshare-user --uid "$sandbox_uid" \
        --ro-bind / / --dev /dev --proc /proc --tmpfs /tmp --tmpfs /run \
        "''${writable[@]}" --dir /tmp/home \
        --perms 0700 --dir /tmp/run --perms 0700 --dir /tmp/eon-slot-account \
        "''${etc_mounts[@]}" \
        "''${probe_mounts[@]}" "''${hidden[@]}" \
        "''${environment[@]}" --setenv HOME /tmp/home --setenv XDG_RUNTIME_DIR /tmp/run --setenv EON_TEST_SANDBOX 1 \
        --chdir "$root" -- "$@"
    }

    # Exercise the same mount ordering with synthetic sentinels, never live state.
    for suffix in .config/eon .local/state/eon; do
      mkdir -p "$sandbox_private/probe/$suffix"
      printf 'outside\n' > "$sandbox_private/probe/$suffix/sentinel"
    done
    probe_mounts=(--ro-bind "$sandbox_private/probe" /tmp/eon-test-hidden)
    host_hidden=("''${hidden[@]}")
    hidden+=(--tmpfs /tmp/eon-test-hidden/.config/eon --tmpfs /tmp/eon-test-hidden/.local/state/eon)
    # shellcheck disable=SC2016 # Variables below belong to the isolated child.
    sandbox bash -c '
      test "$(id -u)" -le 9999 || exit 2
      account=$(getent passwd "$(id -u)") || exit 2
      IFS=: read -r _ _ _ _ _ home _ <<< "$account"
      test "$home" = /tmp/eon-slot-account || exit 2
      test ! -L /etc/passwd && test ! -L /etc/nsswitch.conf || exit 2
      for suffix in .config/eon .local/state/eon; do
        path=/tmp/eon-test-hidden/$suffix/sentinel
        test ! -e "$path" || exit 1
        printf "inside\n" > "$path" || exit 1
      done
    ' || {
      case $? in
        2) echo "eon-test: private OS account isolation failed" >&2 ;;
        *) echo "eon-test: canonical-home mount isolation failed" >&2 ;;
      esac
      exit 1
    }
    for suffix in .config/eon .local/state/eon; do
      test "$(cat "$sandbox_private/probe/$suffix/sentinel")" = outside || exit 1
    done
    probe_mounts=()
    hidden=("''${host_hidden[@]}")

    ${orbitPrebuild "sandbox" "--setenv ORBIT_BIN "}

    ${tests "sandbox" true}
  '' else macos);
  };
  stressCheck = pkgs.runCommand "eon-test-stress" {
    nativeBuildInputs = [ testTools.cargoNextest rustToolchain ];
    passthru = { inherit (testTools) cargoNextest; };
  } ''
    set -euo pipefail
    grep -qF "${testTools.cargoNextest}/bin/cargo-nextest nextest run" "${eonTestBin}/bin/eon-test"
    grep -qF "${testTools.cargoNextest}/bin/cargo-nextest nextest list" "${eonTestBin}/bin/eon-test"
    check_wrapper() {
      local name=$1 file=$2 want=$3 after_env
      after_env=$(awk '
        $0 == "done < <(env -0)" { found = 1; next }
        found && ($0 == "sandbox() {" || $0 == "isolated() {") { exit }
        found { print }
      ' "$file")
      case $'\n'$after_env$'\n' in
        *$'\n'"$want"*) ;;
        *) echo "FAIL [wrapper/$name]: missing NEXTEST_TEST_THREADS forwarding after env -0 loop" >&2; exit 1 ;;
      esac
    }
    check_wrapper built "${eonTestBin}/bin/eon-test" ${pkgs.lib.escapeShellArg platformNextestThreads}
    # Linux checks the macOS wrapper's text too, because CI only evaluates this check on macOS.
    check_wrapper macos ${pkgs.writeText "eon-test-macos" macos} ${pkgs.lib.escapeShellArg macosNextestThreads}
    work=$(mktemp -d)
    trap 'rm -rf "$work"' EXIT
    check_threads() (
      local mode=$1 want_shown=$2 got="$work/threads.got" want="$work/threads.want" err="$work/threads.err"
      shift 2
      local -a environment=()
      exec 3>&2 2>"$err"
      if [ "$want_shown" = --closed-stderr ]; then
        exec 2>&-
        trap 'echo "FAIL [threads/$mode/closed-stderr]: failed with closed stderr" >&3' EXIT
      fi
      case $mode in
        linux) ${linuxNextestThreads} ;;
        macos) ${macosNextestThreads} ;;
      esac
      trap - EXIT
      exec 2>&3 3>&-
      [ "''${#environment[@]}" -eq "$#" ] || { echo "FAIL [threads/$mode]: count ''${#environment[@]} != $#" >&2; exit 1; }
      if [ "$#" -gt 0 ]; then
        printf '%s\0' "''${environment[@]}" > "$got"
        printf '%s\0' "$@" > "$want"
        cmp "$want" "$got" || { echo "FAIL [threads/$mode]: argv mismatch" >&2; exit 1; }
      fi
      [ "$want_shown" != --closed-stderr ] || exit 0
      : > "$want"
      [ -z "$want_shown" ] || printf 'eon-test: ignoring NEXTEST_TEST_THREADS="%s" (expected a positive integer or num-cpus)\n' "$want_shown" > "$want"
      cmp "$want" "$err" || { echo "FAIL [threads/$mode]: stderr mismatch" >&2; cat "$err" >&2; exit 1; }
    )
    long_threads=$(printf 'a%.0s' {1..80})
    for mode in linux macos; do
      unset NEXTEST_TEST_THREADS
      check_threads "$mode" ""
      NEXTEST_TEST_THREADS="" check_threads "$mode" ""
      for value in 2 10 01 +2 num-cpus; do
        if [ "$mode" = linux ]; then
          NEXTEST_TEST_THREADS=$value check_threads "$mode" "" --setenv NEXTEST_TEST_THREADS "$value"
        else
          NEXTEST_TEST_THREADS=$value check_threads "$mode" "" "NEXTEST_TEST_THREADS=$value"
        fi
      done
      for value in 0 00 +0 + -2 abc "2 3"; do
        NEXTEST_TEST_THREADS=$value check_threads "$mode" "$value"
      done
      NEXTEST_TEST_THREADS=$'2\n3' check_threads "$mode" "2?3"
      NEXTEST_TEST_THREADS=$'2\n\x1b[31m3' check_threads "$mode" "2??[31m3"
      NEXTEST_TEST_THREADS=$long_threads check_threads "$mode" "''${long_threads:0:64}..."
      NEXTEST_TEST_THREADS=abc check_threads "$mode" --closed-stderr
    done
    export HOME="$work/home" CARGO_TARGET_DIR="$work/target"
    mkdir -p "$HOME" "$work/fixture/src"
    cat > "$work/fixture/Cargo.toml" <<'TOML'
    [package]
    name = "stress-fixture"
    version = "0.1.0"
    edition = "2024"
    TOML
    cat > "$work/fixture/Cargo.lock" <<'LOCK'
    version = 4

    [[package]]
    name = "stress-fixture"
    version = "0.1.0"
    LOCK
    cat > "$work/fixture/src/lib.rs" <<'RS'
    #[cfg(test)]
    mod tests {
        use std::fs;
        fn bump() -> u32 {
            let p = std::env::var("CTR").unwrap();
            let n = fs::read_to_string(&p).ok().and_then(|s| s.trim().parse().ok()).unwrap_or(0);
            fs::write(&p, (n + 1).to_string()).unwrap();
            n
        }
        #[test]
        fn fail_first() { if bump() == 0 { panic!("iter 1 failed"); } }
        #[test]
        fn all_pass() { let _ = bump(); }
    }
    RS
    cd "$work/fixture"
    # Give nextest a terminal without touching the caller's session.
    cat > "$work/pty" <<'SH'
    set -eu
    ${if pkgs.stdenv.isLinux then ''
      printf -v cmd '%q ' "$@"
      SHELL="$BASH" exec ${pkgs.util-linux}/bin/script -qec "$cmd" /dev/null
    '' else ''
      # BSD script lacks --return. Capture the child's status inside the PTY.
      rm -f pty.status
      /usr/bin/script -q /dev/null "$BASH" -c '"$@"; echo "$?" > pty.status' bash "$@"
      exit "$(cat pty.status)"
    ''}
    SH
    cat > "$work/dispatch" <<'SH'
    set -euo pipefail
    ${tests "command" false}
    SH
    unset EON_TEST_VERBOSE
    printf 'touch "%s/paged"\ncat\n' "$work" > "$work/pager"
    printf '[ui]\npager = ["%s", "%s/pager"]\n' "$BASH" "$work" > "$work/ui.toml"
    ui=(--user-config-file "$work/ui.toml" --color never)
    # Prove the sentinel works on an unguarded list before checking the wrapper.
    TERM=dumb timeout 120 "$BASH" "$work/pty" ${testTools.cargoNextest}/bin/cargo-nextest nextest list \
      --locked --offline "''${ui[@]}" </dev/null > "$work/list"
    test -f "$work/paged"
    rm "$work/paged"
    for mode in pipe pty; do
      launch=(timeout 120)
      if [ "$mode" = pty ]; then launch+=("$BASH" "$work/pty"); export TERM=dumb; else export TERM=xterm; fi
      launch+=("$BASH" "$work/dispatch")
      "''${launch[@]}" list "''${ui[@]}" </dev/null > "$work/list"
      test ! -e "$work/paged" || { echo "FAIL [$mode]: list invoked pager" >&2; exit 1; }
      grep -Fq tests::fail_first "$work/list"
      # Help asks for a pager before nextest reads --no-run.
      "''${launch[@]}" --no-run "''${ui[@]}" --help </dev/null > "$work/help"
      test ! -e "$work/paged" || { echo "FAIL [$mode]: help invoked pager" >&2; exit 1; }
      rc=0
      CTR="$work/ctr-$mode" "''${launch[@]}" "''${ui[@]}" -E 'test(=tests::fail_first)' \
        </dev/null > "$work/output" 2>&1 || rc=$?
      if [ "$rc" != 100 ] || [ "$(cat "$work/ctr-$mode")" != 1 ] ||
         ! grep -Eq 'FAIL.*tests::fail_first' "$work/output" || ! grep -Eq 'Summary.*1 failed' "$work/output"; then
        echo "FAIL [$mode]: failure report or status ($rc)" >&2
        cat "$work/output" >&2
        exit 1
      fi
    done
    emit() { printf '%s\0' "$@"; }
    forward() {
      ${tests "emit" false}
    }
    check() {
      local name=$1 flags=$2 got="$work/argv.got" want="$work/argv.want"
      shift 2
      forward "$@" > "$got"
      local -a expected=("${testTools.cargoNextest}/bin/cargo-nextest" nextest run --locked --offline)
      [ "''${1:-}" != --doc ] || expected=(cargo test --locked --offline)
      if [ "''${1:-}" = list ]; then expected[2]=list; shift; fi
      if [ -n "$flags" ]; then read -ra extra <<< "$flags"; expected+=("''${extra[@]}"); fi
      printf '%s\0' "''${expected[@]}" "$@" > "$want"
      cmp "$want" "$got" || { echo "FAIL [$name]: argv mismatch" >&2; exit 1; }
    }
    output="--no-pager --show-progress=none"
    TERM=xterm check default "$output --cargo-quiet --no-fail-fast" -p foo
    for f in --no-fail-fast --fail-fast --ff --nff --max-fail=1; do check "c_$f" "$output --cargo-quiet" "$f" -p foo; done
    check no_run "--no-pager --cargo-quiet" --no-run -p foo
    check max_fail "$output --cargo-quiet" --max-fail 1 -p foo
    check after_dashdash "$output --cargo-quiet --no-fail-fast" -- --fail-fast --show-progress=bar --no-pager
    check progress "--no-pager --cargo-quiet --no-fail-fast" --show-progress bar
    check overrides "--cargo-quiet --no-fail-fast" --no-pager --show-progress=counter
    check hide "--no-pager --cargo-quiet --no-fail-fast" --hide-progress-bar
    check cargo_verbose "$output --no-fail-fast" --cargo-verbose -p foo
    check list_default "--no-pager --cargo-quiet" list -p foo
    check list_quiet "--no-pager" list --cargo-quiet -p foo
    check list_verbose "--no-pager" list --cargo-verbose -p foo
    check list_explicit "" list --cargo-quiet --no-pager
    check list_after_dd "--no-pager --cargo-quiet" list -- --no-pager
    EON_TEST_VERBOSE=1 check verbose "$output --status-level pass --no-fail-fast" -p foo
    EON_TEST_VERBOSE=1 check verbose_sl "$output --no-fail-fast" --status-level fail -p foo
    EON_TEST_VERBOSE=1 check verbose_no_run "--no-pager" --no-run -p foo
    check doc_default "-q" --doc -p foo
    for f in -v -rv -rq; do check "doc_$f" "" --doc "$f" -p foo; done
    check doc_pvenus "-q" --doc -pvenus
    check doc_after_dd "-q" --doc -- -v
    EON_TEST_VERBOSE=1 check doc_verbose "" --doc -p foo
    run_row() {
      local name=$1 want_rc=$2 want_ctr=$3 rc=0
      shift 3
      local ctr="$work/ctr-$name"
      rm -f "$ctr"
      CTR="$ctr" ${testTools.cargoNextest}/bin/cargo-nextest nextest run --locked --offline --no-fail-fast "$@" >"$work/out" 2>"$work/err" || rc=$?
      [ "$rc" -eq "$want_rc" ] || { echo "FAIL [$name]: want rc=$want_rc got $rc" >&2; cat "$work/err" >&2; exit 1; }
      local got; got=$(cat "$ctr" 2>/dev/null || echo 0)
      [ "$got" -eq "$want_ctr" ] || { echo "FAIL [$name]: want $want_ctr iters, got $got" >&2; exit 1; }
    }
    run_row fail_mid 100 3 --stress-count 3 -E 'test(=tests::fail_first)'
    run_row all_pass 0 3 --stress-count 3 -E 'test(=tests::all_pass)'
    # The pinned nextest reads the variable: it accepts these forms and refuses a malformed one.
    for value in 01 +2 num-cpus; do
      NEXTEST_TEST_THREADS=$value run_row "threads_$value" 0 1 -E 'test(=tests::all_pass)'
    done
    NEXTEST_TEST_THREADS=abc run_row threads_abc 2 0 -E 'test(=tests::all_pass)'
    grep -F "'abc'" "$work/err" | grep -F -- --test-threads || { echo "FAIL [threads_abc]: no usage error for the value" >&2; cat "$work/err" >&2; exit 1; }
    touch "$out"
  '';
in
eonTestBin.overrideAttrs (old: {
  passthru = (old.passthru or { }) // {
    inherit stressCheck;
    inherit (testTools) cargoNextest;
  };
})
