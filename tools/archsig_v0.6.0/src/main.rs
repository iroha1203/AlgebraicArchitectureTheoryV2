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

    if let Err(err) = ProcessSignals::begin_delivery(out.exit_code) {
        let env = signal_init_failure_envelope(&err);
        return deliver_envelope_stdout_or_stderr_fallback(&env);
    }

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
}
