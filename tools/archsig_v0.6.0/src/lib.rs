//! `archsig` CLI バイナリの補助境界（プラットフォーム制御・シグナル駆動プロセス実行）。
pub mod platform;

use archsig_ir::{
    IssueItem, RESPONSE_FORMAT, RESPONSE_SEMANTICS, ResponseEnvelope, Verdict, WireJsonExt,
    resolve_exit_code,
};
use platform::{PlatformError, ProcessSignals};
use std::ffi::OsString;
use std::path::PathBuf;

pub fn build_error_envelope(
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

pub fn signal_init_failure_envelope(err: &PlatformError) -> ResponseEnvelope {
    build_error_envelope(
        Verdict::Error,
        err.operation,
        format!("{}: {}", err.operation, err.message),
    )
}

pub fn collect_utf8_args<I>(iter: I) -> Result<Vec<String>, Box<ResponseEnvelope>>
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

pub fn run_with_signals<I>(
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

pub fn run_process<I>(args_iter: I, cwd_res: std::io::Result<PathBuf>) -> u8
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
