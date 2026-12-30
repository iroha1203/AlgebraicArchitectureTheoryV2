//! `archsig-cli`: ArchSig v0.6.1 統一 CLI ライブラリ（全 16 コマンド・出力封筒・排他制御・並列実行・協調中断）。

pub mod args;
mod cmd_compute;
mod cmd_explain;
mod cmd_maint;
mod cmd_record;
mod help;
mod human;
mod loader;
mod output;
mod spec;
mod unified_diff;

use archsig_common::control::{Control, Signal};
use archsig_ir::{InterruptKind, IrError, ResponseEnvelope, Verdict};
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

    let lang_max_bigint_bits = global
        .limits
        .get("max_bigint_bits")
        .copied()
        .unwrap_or(archsig_common::limits::DEFAULT_MAX_BIGINT_BITS);
    let res =
        archsig_common::control::with_active_lang_context(&control, lang_max_bigint_bits, || {
            match &parsed.cmd {
                args::Command::Version => cmd_maint::run_version(global, &mut stderr_buf),
                args::Command::Help(opts) => help::run_help(opts, global, &mut stderr_buf),
                args::Command::Init(opts) => {
                    cmd_maint::run_init(opts, global, cwd, &mut stderr_buf)
                }
                args::Command::Fmt(opts) => {
                    cmd_maint::run_fmt(opts, global, cwd, &control, &mut stderr_buf)
                }
                args::Command::Lock(opts) => {
                    cmd_maint::run_lock(opts, global, cwd, &control, &mut stderr_buf)
                }
                args::Command::Status(opts) => {
                    cmd_maint::run_status(opts, global, cwd, &control, &mut stderr_buf)
                }
                args::Command::Show(opts) => {
                    cmd_maint::run_show(opts, global, cwd, &mut stderr_buf)
                }
                args::Command::Explain(opts) => {
                    cmd_explain::run_explain(opts, global, cwd, &control, &mut stderr_buf)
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
                    cmd_compute::run_compose(opts, global, cwd, &control, &mut stderr_buf)
                }
                args::Command::TlaExport(opts) => {
                    cmd_compute::run_tla_export_cmd(opts, global, cwd, &control, &mut stderr_buf)
                }
                args::Command::TlaIngest(opts) => {
                    cmd_compute::run_tla_ingest_cmd(opts, global, cwd, &control, &mut stderr_buf)
                }
            }
        });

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
    if let Some(sig) = err.interrupted_signal() {
        return interrupted_envelope(command, sig);
    }
    if let Some(info) = err.resource_limit_info() {
        let finding = archsig_ir::Finding {
            id: "f_limit".to_owned(),
            kind: archsig_ir::FindingKind::UndeterminedReason,
            severity: archsig_ir::Severity::Blocking,
            code: archsig_ir::FindingCode::Undetermined(
                archsig_ir::UndeterminedCode::ResourceLimitExceeded,
            ),
            title: "resource_limit_exceeded".to_owned(),
            detail: archsig_ir::finding_detail::undetermined_detail_with_extras(
                archsig_ir::UndeterminedCode::ResourceLimitExceeded,
                err.message.clone(),
                &[
                    (
                        "limit_name",
                        archsig_ir::WireJson::Str(info.limit_name.clone()),
                    ),
                    ("limit", archsig_ir::WireJson::Nat(info.limit)),
                    ("observed", archsig_ir::WireJson::Nat(info.observed)),
                ],
            ),
            locations: Vec::new(),
        };
        let next_action =
            if archsig_common::limits::SHIGURE_LIMIT_KEYS.contains(&info.limit_name.as_str()) {
                let suggested = info.observed.max(info.limit.saturating_mul(2)).max(1);
                archsig_ir::NextAction::AdjustLimit {
                    limit_name: info.limit_name.clone(),
                    current: info.limit,
                    observed: info.observed,
                    command: format!("--limit {}={suggested}", info.limit_name),
                }
            } else {
                archsig_ir::NextAction::AskHuman {
                    gate: archsig_ir::HumanGate::ReviewConstraintsOrScope,
                    options: vec![
                        "reduce_overlapping_patches".to_owned(),
                        "simplify_scope".to_owned(),
                    ],
                    reason: format!(
                        "fixed IR guard `{}` ({}) exceeded (observed {}): {}",
                        info.limit_name, info.limit, info.observed, err.message
                    ),
                }
            };
        return ResponseEnvelope::noncompute(
            command,
            Verdict::Undetermined,
            err.message.clone(),
            vec![finding],
            Vec::new(),
            vec![next_action],
        );
    }
    let verdict = match err.exit {
        LangExitKind::Refuted => Verdict::Refuted,
        LangExitKind::Usage => Verdict::Usage,
        LangExitKind::Invalid => Verdict::Invalid,
        LangExitKind::Unsupported => Verdict::Unsupported,
        LangExitKind::Error => Verdict::Error,
    };
    let extra_issues = err.extra_issues();
    let mut issues = Vec::with_capacity(1 + extra_issues.len());
    issues.push(archsig_ir::IssueItem {
        code: err.code.clone(),
        message: err.message.clone(),
        path: err.path.clone(),
        line: err.line,
        col: err.col,
    });
    for extra in extra_issues {
        issues.push(archsig_ir::IssueItem {
            code: extra.code.clone(),
            message: extra.message.clone(),
            path: extra.path.clone(),
            line: extra.line,
            col: extra.col,
        });
    }
    let summary = if issues.len() > 1 {
        format!("{} ({} issues total)", err.message, issues.len())
    } else {
        err.message.clone()
    };
    ResponseEnvelope::error(command, verdict, summary, issues)
}

pub(crate) fn interrupted_envelope(command: &str, sig: Signal) -> ResponseEnvelope {
    let ik = InterruptKind::from(sig);
    ResponseEnvelope::interrupted(
        command,
        ik,
        format!("{command} interrupted ({})", ik.as_str()),
    )
}
