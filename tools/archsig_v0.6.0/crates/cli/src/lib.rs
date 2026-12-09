//! `archsig-cli`: ArchSig v0.6.0 統一 CLI ライブラリ（全 16 コマンド・出力封筒・排他制御・並列実行・協調中断）。

pub mod args;
mod args_sub;
mod cmd_compute;
mod cmd_compute_extra;
mod cmd_explain;
mod cmd_maint;
mod cmd_record;
mod cmd_record_batch;
mod cmd_record_batch_parse;
mod help;
mod human;
mod loader;
mod output;

use archsig_common::control::{Control, Signal};
use archsig_ir::{
    InterruptKind, IrError, RESPONSE_FORMAT, RESPONSE_SEMANTICS, ResponseEnvelope, Verdict,
    resolve_exit_code,
};
use archsig_lang::error::LangExitKind;
use std::path::Path;

/// CLI 実行結果（終了コード + stdout + stderr）。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CliOutput {
    pub exit_code: u8,
    pub stdout: String,
    pub stderr: String,
}

/// 協調中断を監視しない既定エントリ（引数で `--timeout` が渡された場合は内部で期限を設定）。
pub fn run_cli(args: &[String], cwd: &Path) -> CliOutput {
    run_cli_with_control(args, cwd, Control::unlimited())
}

/// 外部 `Control`（`SIGINT` / `SIGTERM` / `--timeout`）を受け取るエントリ。
pub fn run_cli_with_control(args: &[String], cwd: &Path, mut control: Control) -> CliOutput {
    let mut stderr_buf = String::new();
    let parsed = match args::parse_cli_args(args) {
        Ok(p) => p,
        Err(err) => {
            let env = error_envelope("cli", &err);
            return output::render_standalone_error(
                &env,
                args::sniff_output_format(args),
                &stderr_buf,
            );
        }
    };

    if let Some(dur) = parsed.global.timeout {
        control = control.with_timeout(dur);
    }

    if let Err(sig) = control.checkpoint(archsig_common::control::Checkpoint::Work) {
        let env = interrupted_envelope(parsed.cmd.name(), sig);
        return output::render_standalone_error(&env, parsed.global.format, &stderr_buf);
    }

    let is_compute = parsed.cmd.is_compute();
    let cmd_name = parsed.cmd.name();
    let global = &parsed.global;

    if let Some(out_dir) = &global.out_dir {
        let resolved_out = loader::resolve_cli_path(cwd, out_dir);
        if let Err(err) = archsig_common::fs::reject_symlink_if_exists(&resolved_out)
            .and_then(|()| {
                archsig_common::fs::validate_output_dir(
                    &resolved_out,
                    archsig_common::fs::OutDirOptions {
                        create_parents: global.create_parents,
                        overwrite: global.overwrite,
                        no_fsync: global.no_fsync,
                    },
                )
            })
            .map_err(archsig_ir::error::fs_err_to_ir)
        {
            let env = error_envelope(cmd_name, &err);
            return output::render_standalone_error(&env, global.format, &stderr_buf);
        }
    }

    let res = match &parsed.cmd {
        args::Command::Version => cmd_maint::run_version(global, &mut stderr_buf),
        args::Command::Help(opts) => help::run_help(opts, global, &mut stderr_buf),
        args::Command::Init(opts) => cmd_maint::run_init(opts, global, cwd, &mut stderr_buf),
        args::Command::Fmt(opts) => {
            cmd_maint::run_fmt(opts, global, cwd, &control, &mut stderr_buf)
        }
        args::Command::Lock(opts) => {
            cmd_maint::run_lock(opts, global, cwd, &control, &mut stderr_buf)
        }
        args::Command::Status(opts) => {
            cmd_maint::run_status(opts, global, cwd, &control, &mut stderr_buf)
        }
        args::Command::Show(opts) => cmd_maint::run_show(opts, global, cwd, &mut stderr_buf),
        args::Command::Explain(opts) => {
            cmd_explain::run_explain(opts, global, cwd, &mut stderr_buf)
        }
        args::Command::Record(opts) => {
            cmd_record::run_record(opts, global, cwd, &control, &mut stderr_buf)
        }
        args::Command::Verify(opts) => {
            cmd_compute::run_verify(opts, global, cwd, &control, &mut stderr_buf)
        }
        args::Command::Solve(opts) => {
            cmd_compute::run_solve(opts, global, cwd, &control, &mut stderr_buf)
        }
        args::Command::Triage(opts) => {
            cmd_compute::run_triage(opts, global, cwd, &control, &mut stderr_buf)
        }
        args::Command::PlanObs(opts) => {
            cmd_compute::run_plan_obs(opts, global, cwd, &control, &mut stderr_buf)
        }
        args::Command::Diff(opts) => {
            cmd_compute::run_diff(opts, global, cwd, &control, &mut stderr_buf)
        }
        args::Command::Compose(opts) => {
            cmd_compute_extra::run_compose(opts, global, cwd, &control, &mut stderr_buf)
        }
        args::Command::TlaExport(opts) => {
            cmd_compute_extra::run_tla_export_cmd(opts, global, cwd, &control, &mut stderr_buf)
        }
        args::Command::TlaIngest(opts) => {
            cmd_compute_extra::run_tla_ingest_cmd(opts, global, cwd, &control, &mut stderr_buf)
        }
    };

    let (envelope, evidence, publish_out) = match res {
        Ok(ok) => ok,
        Err(err) => {
            let env = error_envelope(cmd_name, &err);
            return output::render_standalone_error(&env, global.format, &stderr_buf);
        }
    };

    if is_compute && global.verbose {
        let backends = envelope
            .proof_scope
            .as_ref()
            .map_or_else(String::new, |ps| {
                ps.backends_used
                    .iter()
                    .map(|b| b.as_str())
                    .collect::<Vec<_>>()
                    .join(",")
            });
        stderr_buf.push_str(&format!(
            "[archsig] {cmd_name} verdict={} backends=[{backends}]\n",
            envelope.verdict.as_str()
        ));
    }

    output::emit_result(
        &envelope,
        evidence.as_ref(),
        is_compute,
        publish_out,
        global,
        cwd,
        &stderr_buf,
    )
}

pub(crate) fn error_envelope(command: &str, err: &IrError) -> ResponseEnvelope {
    let verdict = match err.exit {
        LangExitKind::Refuted => Verdict::Refuted,
        LangExitKind::Usage => Verdict::Usage,
        LangExitKind::Invalid => Verdict::Invalid,
        LangExitKind::Unsupported => Verdict::Unsupported,
        LangExitKind::Error => Verdict::Error,
    };
    let exit_code = resolve_exit_code(verdict, None).unwrap_or(70);
    let mut issue = archsig_ir::IssueItem {
        code: err.code.clone(),
        message: err.message.clone(),
        path: err.path.clone(),
        line: err.line,
        col: err.col,
    };
    if issue.path.is_none()
        && let Some(p) = extract_backtick_path(&err.message)
    {
        issue.path = Some(p);
    }
    ResponseEnvelope {
        format: RESPONSE_FORMAT.to_owned(),
        semantics: RESPONSE_SEMANTICS.to_owned(),
        command: command.to_owned(),
        verdict,
        exit_code,
        interrupt_kind: None,
        handle: None,
        summary: err.message.clone(),
        findings: Vec::new(),
        candidates: Vec::new(),
        missing_slots: Vec::new(),
        next_actions: Vec::new(),
        proof_scope: None,
        evidence_ref: None,
        issues: vec![issue],
    }
}

pub(crate) fn interrupted_envelope(command: &str, sig: Signal) -> ResponseEnvelope {
    let ik = match sig {
        Signal::Int => InterruptKind::Sigint,
        Signal::Term => InterruptKind::Sigterm,
        Signal::Timeout => InterruptKind::Timeout,
    };
    let exit_code = resolve_exit_code(Verdict::Interrupted, Some(ik)).unwrap_or(130);
    ResponseEnvelope {
        format: RESPONSE_FORMAT.to_owned(),
        semantics: RESPONSE_SEMANTICS.to_owned(),
        command: command.to_owned(),
        verdict: Verdict::Interrupted,
        exit_code,
        interrupt_kind: Some(ik),
        handle: None,
        summary: format!("{command} interrupted ({})", ik.as_str()),
        findings: Vec::new(),
        candidates: Vec::new(),
        missing_slots: Vec::new(),
        next_actions: Vec::new(),
        proof_scope: None,
        evidence_ref: None,
        issues: Vec::new(),
    }
}

fn extract_backtick_path(msg: &str) -> Option<String> {
    let mut rest = msg;
    while let Some(start) = rest.find('`') {
        let after = &rest[start + 1..];
        let end = after.find('`')?;
        let cand = &after[..end];
        if cand.contains('/')
            || [
                ".atoms",
                ".law",
                ".archmap",
                ".workspace",
                ".lock",
                ".json",
                ".tla",
                ".cfg",
                ".log",
                ".rs",
            ]
            .iter()
            .any(|ext| cand.ends_with(ext))
        {
            return Some(cand.to_owned());
        }
        rest = &after[end + 1..];
    }
    None
}
