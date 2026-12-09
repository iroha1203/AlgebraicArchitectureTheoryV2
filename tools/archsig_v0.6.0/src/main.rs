//! `archsig` CLI エントリポイント（統一 `archsig-cli` 実行・終了コード `ExitCode` 配送）。

use archsig::platform::{self, PlatformError, ProcessSignals};
use archsig_ir::{
    IssueItem, RESPONSE_FORMAT, RESPONSE_SEMANTICS, ResponseEnvelope, Verdict, WireJsonExt,
    resolve_exit_code,
};
use std::ffi::OsString;
use std::path::PathBuf;
use std::process::ExitCode;

fn build_error_envelope(
    verdict: Verdict,
    code: &str,
    message: impl Into<String>,
) -> ResponseEnvelope {
    let message = message.into();
    let exit_code = resolve_exit_code(verdict, None).unwrap_or(70);
    ResponseEnvelope {
        format: RESPONSE_FORMAT.to_owned(),
        semantics: RESPONSE_SEMANTICS.to_owned(),
        command: "cli".to_owned(),
        verdict,
        exit_code,
        interrupt_kind: None,
        handle: None,
        summary: message.clone(),
        findings: Vec::new(),
        candidates: Vec::new(),
        missing_slots: Vec::new(),
        next_actions: Vec::new(),
        proof_scope: None,
        evidence_ref: None,
        issues: vec![IssueItem {
            code: code.to_owned(),
            message,
            path: None,
            line: None,
            col: None,
        }],
    }
}

fn deliver_envelope_stdout_or_stderr_fallback(env: &ResponseEnvelope) -> u8 {
    let line = format!("{}\n", env.to_wire_json().to_canonical_json_line());
    match platform::write_stdout_bytes(line.as_bytes()) {
        Ok(()) => env.exit_code,
        Err(err) if err.kind() == std::io::ErrorKind::BrokenPipe => 141,
        Err(err) => {
            let fallback = build_error_envelope(
                Verdict::Error,
                "cli.stdout_write_failed",
                format!("cannot write stdout: {err}"),
            );
            let fallback_line = format!("{}\n", fallback.to_wire_json().to_canonical_json_line());
            match platform::write_stderr_bytes(fallback_line.as_bytes()) {
                Ok(()) => fallback.exit_code,
                Err(serr) if serr.kind() == std::io::ErrorKind::BrokenPipe => 141,
                Err(_) => fallback.exit_code,
            }
        }
    }
}

fn deliver_stderr_failure_after_stdout_error(code: &str, err: &std::io::Error) -> u8 {
    let env = build_error_envelope(Verdict::Error, code, format!("cannot write stdout: {err}"));
    let line = format!("{}\n", env.to_wire_json().to_canonical_json_line());
    match platform::write_stderr_bytes(line.as_bytes()) {
        Ok(()) => env.exit_code,
        Err(serr) if serr.kind() == std::io::ErrorKind::BrokenPipe => 141,
        Err(_) => env.exit_code,
    }
}

fn signal_init_failure_envelope(err: &PlatformError) -> ResponseEnvelope {
    build_error_envelope(
        Verdict::Error,
        err.operation,
        format!("{}: {}", err.operation, err.message),
    )
}

fn collect_utf8_args<I>(iter: I) -> Result<Vec<String>, Box<ResponseEnvelope>>
where
    I: IntoIterator<Item = OsString>,
{
    let mut args = Vec::new();
    for raw in iter {
        match raw.into_string() {
            Ok(s) => args.push(s),
            Err(bad) => {
                return Err(Box::new(build_error_envelope(
                    Verdict::Usage,
                    "cli.invalid_utf8_arg",
                    format!("argument is not valid UTF-8: `{}`", bad.to_string_lossy()),
                )));
            }
        }
    }
    Ok(args)
}

fn run_with_signals<I>(
    signals: &ProcessSignals,
    args_iter: I,
    cwd_res: std::io::Result<PathBuf>,
) -> u8
where
    I: IntoIterator<Item = OsString>,
{
    let args = match collect_utf8_args(args_iter) {
        Ok(a) => a,
        Err(env) => return deliver_envelope_stdout_or_stderr_fallback(&env),
    };

    let cwd = match cwd_res {
        Ok(dir) => dir,
        Err(err) => {
            let env = build_error_envelope(
                Verdict::Error,
                "cli.cwd_unavailable",
                format!("cannot determine current directory: {err}"),
            );
            return deliver_envelope_stdout_or_stderr_fallback(&env);
        }
    };

    let out = archsig_cli::run_cli_with_control(&args, &cwd, signals.control());

    if !out.stderr.is_empty()
        && let Err(err) = platform::write_stderr_bytes(out.stderr.as_bytes())
    {
        if err.kind() == std::io::ErrorKind::BrokenPipe {
            return 141;
        }
        let env = build_error_envelope(
            Verdict::Error,
            "cli.stderr_write_failed",
            format!("cannot write stderr: {err}"),
        );
        return deliver_envelope_stdout_or_stderr_fallback(&env);
    }

    if !out.stdout.is_empty()
        && let Err(err) = platform::write_stdout_bytes(out.stdout.as_bytes())
    {
        if err.kind() == std::io::ErrorKind::BrokenPipe {
            return 141;
        }
        return deliver_stderr_failure_after_stdout_error("cli.stdout_write_failed", &err);
    }

    if let Err(err) = ProcessSignals::begin_delivery(out.exit_code) {
        let env = signal_init_failure_envelope(&err);
        let line = format!("{}\n", env.to_wire_json().to_canonical_json_line());
        let _ = platform::write_stderr_bytes(line.as_bytes());
        return env.exit_code;
    }

    out.exit_code
}

fn run_process<I>(args_iter: I, cwd_res: std::io::Result<PathBuf>) -> u8
where
    I: IntoIterator<Item = OsString>,
{
    let signals = match ProcessSignals::install() {
        Ok(s) => s,
        Err(err) => {
            let env = signal_init_failure_envelope(&err);
            return deliver_envelope_stdout_or_stderr_fallback(&env);
        }
    };
    run_with_signals(&signals, args_iter, cwd_res)
}

fn main() -> ExitCode {
    let code = run_process(std::env::args_os().skip(1), std::env::current_dir());
    ExitCode::from(code)
}

#[cfg(test)]
mod tests {
    use super::*;

    type TRes<T = ()> = Result<T, Box<dyn std::error::Error>>;

    #[test]
    fn signal_init_failure_envelope_has_exit_70_and_wire_contract() {
        let err = PlatformError {
            operation: "signal_init",
            message: "injected failure".to_owned(),
        };
        let env = signal_init_failure_envelope(&err);
        assert_eq!(env.exit_code, 70);
        assert_eq!(env.verdict, Verdict::Error);
        assert!(env.validate(false).is_ok());
    }

    #[test]
    #[cfg(unix)]
    fn non_utf8_arg_produces_usage_exit_64_envelope() {
        use std::os::unix::ffi::OsStringExt;
        let bad = OsString::from_vec(vec![b'a', 0xff, b'b']);
        let err = collect_utf8_args([bad]).err();
        assert!(err.is_some());
        if let Some(env) = err {
            assert_eq!(env.exit_code, 64);
            assert_eq!(env.verdict, Verdict::Usage);
            assert_eq!(env.issues[0].code, "cli.invalid_utf8_arg");
            assert!(env.validate(false).is_ok());
        }
    }

    #[test]
    fn version_runs_through_cli_entrypoint() -> TRes {
        let cwd = std::env::current_dir()?;
        let out = archsig_cli::run_cli(&["version".to_owned()], &cwd);
        assert_eq!(out.exit_code, 0);
        let env = ResponseEnvelope::from_json_bytes(out.stdout.trim().as_bytes())?;
        assert_eq!(env.verdict, Verdict::Established);
        Ok(())
    }

    #[cfg(unix)]
    #[test]
    fn real_os_sigint_and_sigterm_cancel_cleanly_without_artifacts() -> TRes {
        use archsig_common::control::Signal;
        use std::io::{BufRead, BufReader, Read, Write};
        use std::process::{Child, Command, Stdio};

        if std::env::var("ARCHSIG_TEST_SIGNAL_CHILD").as_deref() == Ok("1") {
            let signals = ProcessSignals::install()?;
            println!("\nARCHSIG_READY");
            std::io::stdout().flush()?;
            let mut ack = [0u8; 1];
            std::io::stdin().read_exact(&mut ack)?;
            let deadline = std::time::Instant::now() + std::time::Duration::from_secs(10);
            while signals.control().stop_reason().is_none() {
                if std::time::Instant::now() >= deadline {
                    return Err("timed out waiting for OS signal in child".into());
                }
                std::thread::yield_now();
            }
            let code = run_with_signals(
                &signals,
                [
                    OsString::from("verify"),
                    OsString::from("--out"),
                    OsString::from("out_bundle"),
                ],
                std::env::current_dir(),
            );
            std::process::exit(i32::from(code));
        }

        struct ChildGuard(Child);
        impl Drop for ChildGuard {
            fn drop(&mut self) {
                let _ = self.0.kill();
                let _ = self.0.wait();
            }
        }

        for (sig, exp_code, exp_kind) in
            [(Signal::Int, 130, "SIGINT"), (Signal::Term, 143, "SIGTERM")]
        {
            let dir = std::env::temp_dir().join(format!(
                "archsig_main_sig_{}_{exp_kind}",
                std::process::id()
            ));
            let _ = std::fs::remove_dir_all(&dir);
            std::fs::create_dir_all(&dir)?;
            std::fs::write(
                dir.join("archsig.workspace"),
                "workspace W {\n  root \".\";\n  schemas [\"s.atoms\"];\n  laws [\"l.law\"];\n  maps [\"m.archmap\"];\n}\n",
            )?;
            std::fs::write(
                dir.join("s.atoms"),
                "schema S version 1 {\n  entity A \"a\" { x: Q \"x\"; }\n}\n",
            )?;
            std::fs::write(
                dir.join("l.law"),
                "law L using S {\n  invariant required p(a: A) { a.x >= 0 }\n}\n",
            )?;
            std::fs::write(
                dir.join("m.archmap"),
                "archmap M using S {\n  origin o specification via human_adopted note \"s\";\n  snapshot v0 by o { subject a1: A { x = 1; } }\n}\n",
            )?;

            let exe = std::env::current_exe()?;
            let mut guard = ChildGuard(
                Command::new(exe)
                    .current_dir(&dir)
                    .args([
                        "--exact",
                        "tests::real_os_sigint_and_sigterm_cancel_cleanly_without_artifacts",
                        "--test-threads=1",
                        "--nocapture",
                    ])
                    .env("ARCHSIG_TEST_SIGNAL_CHILD", "1")
                    .stdin(Stdio::piped())
                    .stdout(Stdio::piped())
                    .stderr(Stdio::piped())
                    .spawn()?,
            );

            let child_pid = guard.0.id();
            let stdout_pipe = guard.0.stdout.take().ok_or("missing stdout pipe")?;
            let mut stdin_pipe = guard.0.stdin.take().ok_or("missing stdin pipe")?;
            let mut reader = BufReader::new(stdout_pipe);
            let mut ready = false;
            for _ in 0..100 {
                let mut line = String::new();
                let n = reader.read_line(&mut line)?;
                if n == 0 {
                    break;
                }
                if line.trim() == "ARCHSIG_READY" {
                    ready = true;
                    break;
                }
            }
            assert!(ready, "signal child did not become ready");
            platform::send_signal(child_pid, sig)?;
            stdin_pipe.write_all(b"x")?;
            stdin_pipe.flush()?;
            drop(stdin_pipe);

            let mut rest_stdout = String::new();
            reader.read_to_string(&mut rest_stdout)?;
            let status = guard.0.wait()?;
            assert_eq!(status.code(), Some(exp_code), "stdout={rest_stdout}");
            let env = ResponseEnvelope::from_json_bytes(rest_stdout.trim().as_bytes())?;
            assert_eq!(env.verdict, Verdict::Interrupted);
            assert_eq!(env.exit_code, u8::try_from(exp_code)?);
            assert_eq!(
                env.interrupt_kind.map(|k| k.as_str().to_owned()),
                Some(exp_kind.to_owned())
            );
            assert!(!dir.join("out_bundle").exists());
            for entry in std::fs::read_dir(&dir)? {
                let name = entry?.file_name().to_string_lossy().to_string();
                assert!(!name.starts_with(".archsig"), "leftover temp `{name}`");
            }
            let _ = std::fs::remove_dir_all(&dir);
        }
        Ok(())
    }

    #[cfg(unix)]
    #[test]
    fn install_unblocks_inherited_sigint_and_sigterm() -> TRes {
        use archsig_common::control::Signal;
        use nix::sys::signal::{SigSet, SigmaskHow, Signal as OsSignal, sigprocmask};
        use std::io::{BufRead, BufReader, Read, Write};
        use std::os::unix::process::CommandExt;
        use std::process::{Child, Command, Stdio};

        if std::env::var("ARCHSIG_TEST_BLOCKED_MASK_CHILD").as_deref() == Ok("1") {
            let signals = ProcessSignals::install()?;
            println!("\nARCHSIG_UNBLOCKED_READY");
            std::io::stdout().flush()?;
            let mut ack = [0u8; 1];
            std::io::stdin().read_exact(&mut ack)?;
            let deadline = std::time::Instant::now() + std::time::Duration::from_secs(5);
            while signals.control().stop_reason().is_none() {
                if std::time::Instant::now() >= deadline {
                    return Err("signal stayed blocked after ProcessSignals::install()".into());
                }
                std::thread::yield_now();
            }
            let code = run_with_signals(
                &signals,
                [OsString::from("verify")],
                std::env::current_dir(),
            );
            std::process::exit(i32::from(code));
        }

        struct ChildGuard(Child);
        impl Drop for ChildGuard {
            fn drop(&mut self) {
                let _ = self.0.kill();
                let _ = self.0.wait();
            }
        }

        let dir = std::env::temp_dir().join(format!("archsig_blocked_sig_{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir)?;
        std::fs::write(
            dir.join("archsig.workspace"),
            "workspace W {\n  root \".\";\n  schemas [\"s.atoms\"];\n  laws [\"l.law\"];\n  maps [\"m.archmap\"];\n}\n",
        )?;
        std::fs::write(
            dir.join("s.atoms"),
            "schema S version 1 {\n  entity A \"a\" { x: Q \"x\"; }\n}\n",
        )?;
        std::fs::write(
            dir.join("l.law"),
            "law L using S {\n  invariant required p(a: A) { a.x >= 0 }\n}\n",
        )?;
        std::fs::write(
            dir.join("m.archmap"),
            "archmap M using S {\n  origin o specification via human_adopted note \"s\";\n  snapshot v0 by o { subject a1: A { x = 1; } }\n}\n",
        )?;

        let exe = std::env::current_exe()?;
        let mut cmd = Command::new(exe);
        cmd.current_dir(&dir)
            .args([
                "--exact",
                "tests::install_unblocks_inherited_sigint_and_sigterm",
                "--test-threads=1",
                "--nocapture",
            ])
            .env("ARCHSIG_TEST_BLOCKED_MASK_CHILD", "1")
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped());
        // SAFETY: async-signal-safe な sigprocmask のみ pre_exec で呼び出す。
        unsafe {
            cmd.pre_exec(|| {
                let mut mask = SigSet::empty();
                mask.add(OsSignal::SIGINT);
                mask.add(OsSignal::SIGTERM);
                sigprocmask(SigmaskHow::SIG_BLOCK, Some(&mask), None).map_err(std::io::Error::other)
            });
        }
        let mut guard = ChildGuard(cmd.spawn()?);
        let child_pid = guard.0.id();
        let stdout_pipe = guard.0.stdout.take().ok_or("missing stdout")?;
        let mut stdin_pipe = guard.0.stdin.take().ok_or("missing stdin")?;
        let mut reader = BufReader::new(stdout_pipe);
        let mut ready = false;
        for _ in 0..100 {
            let mut line = String::new();
            if reader.read_line(&mut line)? == 0 {
                break;
            }
            if line.trim() == "ARCHSIG_UNBLOCKED_READY" {
                ready = true;
                break;
            }
        }
        assert!(ready, "child did not reach ARCHSIG_UNBLOCKED_READY");
        platform::send_signal(child_pid, Signal::Int)?;
        stdin_pipe.write_all(b"\n")?;
        drop(stdin_pipe);

        let mut out_str = String::new();
        reader.read_to_string(&mut out_str)?;
        let status = guard.0.wait()?;
        let _ = std::fs::remove_dir_all(&dir);
        assert_eq!(status.code(), Some(130), "out={out_str}");
        let json_line = out_str
            .lines()
            .rfind(|l| l.trim_start().starts_with('{'))
            .ok_or("missing json line")?;
        let env = ResponseEnvelope::from_json_bytes(json_line.as_bytes())?;
        assert_eq!(env.verdict, Verdict::Interrupted);
        Ok(())
    }

    #[cfg(unix)]
    #[test]
    fn large_stdout_over_64kib_is_not_truncated_when_signal_arrives_during_flush() -> TRes {
        use archsig_common::control::Signal;
        use std::io::{BufRead, BufReader, Read, Write};
        use std::process::{Child, Command, Stdio};

        if std::env::var("ARCHSIG_TEST_LARGE_STDOUT_CHILD").as_deref() == Ok("1") {
            let signals = ProcessSignals::install()?;
            println!("\nARCHSIG_LARGE_READY");
            std::io::stdout().flush()?;
            let mut ack = [0u8; 1];
            std::io::stdin().read_exact(&mut ack)?;
            let code = run_with_signals(
                &signals,
                [
                    OsString::from("verify"),
                    OsString::from("--all-violations"),
                    OsString::from("--full-evidence"),
                ],
                std::env::current_dir(),
            );
            std::process::exit(i32::from(code));
        }

        struct ChildGuard(Child);
        impl Drop for ChildGuard {
            fn drop(&mut self) {
                let _ = self.0.kill();
                let _ = self.0.wait();
            }
        }

        let dir = std::env::temp_dir().join(format!("archsig_large_stdout_{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir)?;
        std::fs::write(
            dir.join("archsig.workspace"),
            "workspace W {\n  root \".\";\n  schemas [\"s.atoms\"];\n  laws [\"l.law\"];\n  maps [\"m.archmap\"];\n}\n",
        )?;
        std::fs::write(
            dir.join("s.atoms"),
            "schema S version 1 {\n  entity A \"a\" { x: Z \"x\"; }\n}\n",
        )?;
        // 64 KiB 超の出力を確実に生成する 400 個の違反不変条件を登録
        let mut law = String::from("law L using S {\n");
        for i in 0..400 {
            use std::fmt::Write as _;
            let _ = writeln!(law, "  invariant required p_{i:03}(a: A) {{ a.x >= 0 }}");
        }
        law.push_str("}\n");
        std::fs::write(dir.join("l.law"), law)?;
        let map = "archmap M using S {\n  origin o specification via human_adopted note \"s\";\n  snapshot v0 by o {\n    subject a1: A { x = -1; }\n  }\n}\n";
        std::fs::write(dir.join("m.archmap"), map)?;

        let exe = std::env::current_exe()?;
        let mut guard = ChildGuard(
            Command::new(exe)
                .current_dir(&dir)
                .args([
                    "--exact",
                    "tests::large_stdout_over_64kib_is_not_truncated_when_signal_arrives_during_flush",
                    "--test-threads=1",
                    "--nocapture",
                ])
                .env("ARCHSIG_TEST_LARGE_STDOUT_CHILD", "1")
                .stdin(Stdio::piped())
                .stdout(Stdio::piped())
                .stderr(Stdio::piped())
                .spawn()?,
        );
        let child_pid = guard.0.id();
        let stdout_pipe = guard.0.stdout.take().ok_or("missing stdout")?;
        let mut stdin_pipe = guard.0.stdin.take().ok_or("missing stdin")?;
        let mut reader = BufReader::new(stdout_pipe);
        let mut ready = false;
        for _ in 0..100 {
            let mut line = String::new();
            if reader.read_line(&mut line)? == 0 {
                break;
            }
            if line.trim() == "ARCHSIG_LARGE_READY" {
                ready = true;
                break;
            }
        }
        assert!(ready, "child did not reach ARCHSIG_LARGE_READY");
        stdin_pipe.write_all(b"\n")?;
        drop(stdin_pipe);
        // write_stdout_bytes 開始直後の先頭バイト到着を確認した瞬間に SIGTERM を送っても
        // 完了前に _exit せず、64 KiB 超の全 JSON を書き切ることを確認する。
        let mut head = [0u8; 1];
        reader.read_exact(&mut head)?;
        let _ = platform::send_signal(child_pid, Signal::Term);

        let mut rest = String::new();
        reader.read_to_string(&mut rest)?;
        let mut out_str = String::from_utf8(head.to_vec())?;
        out_str.push_str(&rest);
        let _status = guard.0.wait()?;
        let _ = std::fs::remove_dir_all(&dir);
        let json_line = out_str
            .lines()
            .rfind(|l| l.trim_start().starts_with('{'))
            .ok_or("missing json line")?;
        assert!(
            json_line.len() > 64 * 1024,
            "expected >64 KiB JSON payload, got {} bytes",
            json_line.len()
        );
        let env = ResponseEnvelope::from_json_bytes(json_line.as_bytes())
            .map_err(|e| format!("truncated or invalid JSON ({} bytes): {e}", json_line.len()))?;
        assert!(matches!(env.verdict, Verdict::Refuted | Verdict::Interrupted));
        Ok(())
    }
}
