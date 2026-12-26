//! 統一出力封筒（JSON / Pretty / Human）・`--full-evidence`・`--out DIR` 原子的公開。

use crate::CliOutput;
use crate::args::{GlobalOpts, OutputFormat};
use crate::human::render_human;
use archsig_common::fs::{OutDirOptions, publish_output_dir, reject_symlink_if_exists};
use archsig_ir::error::fs_err_to_ir;
use archsig_ir::{EvidenceDoc, IrError, IrResult, ResponseEnvelope, WireJson, WireJsonExt};
use std::path::Path;

pub(crate) fn render_standalone_error(
    env: &ResponseEnvelope,
    format: OutputFormat,
    stderr: &str,
) -> CliOutput {
    let stdout = match format {
        OutputFormat::Human => format!("{}\n", render_human(env, None)),
        OutputFormat::Pretty => env.to_wire_json().to_pretty_json(),
        OutputFormat::Json => format!("{}\n", env.to_wire_json().to_canonical_json_line()),
    };
    CliOutput {
        exit_code: env.exit_code,
        stdout,
        stderr: stderr.to_owned(),
    }
}

pub(crate) fn emit_result(
    env: &ResponseEnvelope,
    evidence: Option<&EvidenceDoc>,
    is_compute: bool,
    publish_out_bundle: bool,
    global: &GlobalOpts,
    cwd: &Path,
    stderr_buf: &str,
) -> CliOutput {
    let env_owned;
    let env = if global.workspace.is_some() || global.root.is_some() {
        env_owned = propagate_workspace_root_next_actions(env, global);
        &env_owned
    } else {
        env
    };

    let validate_compute =
        is_compute && !(env.verdict == archsig_ir::Verdict::Interrupted && env.handle.is_none());
    if let Err(err) = env.validate(validate_compute) {
        let fallback = crate::error_envelope(&env.command, &err);
        return render_standalone_error(&fallback, global.format, stderr_buf);
    }

    if publish_out_bundle
        && env.verdict != archsig_ir::Verdict::Interrupted
        && let Some(out_dir) = &global.out_dir
        && let Err(err) = publish_response_bundle(cwd, out_dir, env, evidence, global)
    {
        let fallback = crate::error_envelope(&env.command, &err);
        return render_standalone_error(&fallback, global.format, stderr_buf);
    }

    let stdout = match format_envelope_stdout(env, evidence, global) {
        Ok(s) => s,
        Err(err) => {
            let fallback = crate::error_envelope(&env.command, &err);
            return render_standalone_error(&fallback, global.format, stderr_buf);
        }
    };

    CliOutput {
        exit_code: env.exit_code,
        stdout,
        stderr: stderr_buf.to_owned(),
    }
}

fn propagate_workspace_root_next_actions(
    env: &ResponseEnvelope,
    global: &GlobalOpts,
) -> ResponseEnvelope {
    let mut cloned = env.clone();
    let mut extra_flags: Vec<(&str, String)> = Vec::new();
    if let Some(ws) = &global.workspace {
        extra_flags.push(("--workspace", quote_shell_arg(&ws.display().to_string())));
    }
    if let Some(root) = &global.root {
        extra_flags.push(("--root", quote_shell_arg(&root.display().to_string())));
    }
    if extra_flags.is_empty() {
        return cloned;
    }
    for action in &mut cloned.next_actions {
        match action {
            archsig_ir::NextAction::RunCommand { command, .. }
            | archsig_ir::NextAction::RunTla { command, .. } => {
                *command = inject_archsig_flags(command, &extra_flags);
            }
            _ => {}
        }
    }
    cloned
}

fn quote_shell_arg(raw: &str) -> String {
    let is_safe_bare = !raw.is_empty()
        && raw.chars().all(|c| {
            c.is_ascii_alphanumeric()
                || matches!(c, '_' | '.' | '/' | ':' | '@' | '%' | '+' | '=' | ',' | '-')
        });
    if is_safe_bare {
        raw.to_owned()
    } else {
        format!("'{}'", raw.replace('\'', "'\\''"))
    }
}

fn segment_has_flag(seg: &str, flag: &str) -> bool {
    seg.split_whitespace()
        .any(|tok| tok == flag || tok.starts_with(&format!("{flag}=")))
}

fn inject_archsig_segment(seg: &str, extra_flags: &[(&str, String)]) -> String {
    let trimmed = seg.trim();
    if !trimmed.starts_with("archsig ")
        || trimmed.starts_with("archsig version")
        || trimmed.starts_with("archsig help")
    {
        return seg.to_owned();
    }
    let mut suffix = String::new();
    for (flag, val) in extra_flags {
        if !segment_has_flag(trimmed, flag) {
            suffix.push(' ');
            suffix.push_str(flag);
            suffix.push(' ');
            suffix.push_str(val);
        }
    }
    if suffix.is_empty() {
        seg.to_owned()
    } else {
        let lead_len = seg.len() - seg.trim_start().len();
        let trail_len = seg.len() - seg.trim_end().len();
        let lead = &seg[..lead_len];
        let trail = &seg[seg.len() - trail_len..];
        format!("{lead}{trimmed}{suffix}{trail}")
    }
}

fn inject_archsig_flags(cmd: &str, extra_flags: &[(&str, String)]) -> String {
    if !cmd.contains(" && ") {
        return inject_archsig_segment(cmd, extra_flags);
    }
    cmd.split(" && ")
        .map(|seg| inject_archsig_segment(seg, extra_flags))
        .collect::<Vec<_>>()
        .join(" && ")
}

fn format_envelope_stdout(
    env: &ResponseEnvelope,
    evidence: Option<&EvidenceDoc>,
    global: &GlobalOpts,
) -> IrResult<String> {
    if global.format == OutputFormat::Human {
        let ev_opt = if global.full_evidence { evidence } else { None };
        return Ok(format!("{}\n", render_human(env, ev_opt)));
    }
    let mut wire = env.to_wire_json();
    if global.full_evidence
        && let Some(ev) = evidence
    {
        let WireJson::Obj(map) = &mut wire else {
            return Err(IrError::invalid_envelope(
                "envelope must serialize as JSON object",
            ));
        };
        map.insert("evidence".to_owned(), ev.to_wire_json());
    }
    let stdout = match global.format {
        OutputFormat::Json => format!("{}\n", wire.try_to_canonical_json_line()?),
        OutputFormat::Pretty => wire.try_to_pretty_json()?,
        OutputFormat::Human => format!("{}\n", render_human(env, None)),
    };
    Ok(stdout)
}

fn publish_response_bundle(
    cwd: &Path,
    out_dir: &Path,
    env: &ResponseEnvelope,
    evidence: Option<&EvidenceDoc>,
    global: &GlobalOpts,
) -> IrResult<()> {
    let resolved_out = crate::loader::resolve_cli_path(cwd, out_dir);
    reject_symlink_if_exists(&resolved_out).map_err(fs_err_to_ir)?;
    let resp_json = env.to_wire_json().try_to_pretty_json()?;
    let opts = OutDirOptions {
        create_parents: global.create_parents,
        overwrite: global.overwrite,
        no_fsync: global.no_fsync,
    };
    if let Some(ev) = evidence {
        let ev_json = ev.try_to_pretty_json()?;
        publish_output_dir(
            &resolved_out,
            &[
                ("response.json", resp_json.as_bytes()),
                ("evidence.json", ev_json.as_bytes()),
            ],
            opts,
        )
        .map_err(fs_err_to_ir)
    } else {
        publish_output_dir(
            &resolved_out,
            &[("response.json", resp_json.as_bytes())],
            opts,
        )
        .map_err(fs_err_to_ir)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn pretty_format_emits_single_trailing_newline() {
        let env = crate::error_envelope("cli", &IrError::usage("bad_flag", "bad flag"));
        let standalone = render_standalone_error(&env, OutputFormat::Pretty, "");
        assert!(standalone.stdout.ends_with("}\n"));
        assert!(!standalone.stdout.ends_with("\n\n"));

        let globals = GlobalOpts {
            format: OutputFormat::Pretty,
            ..GlobalOpts::default()
        };
        let formatted = format_envelope_stdout(&env, None, &globals).unwrap();
        assert!(formatted.ends_with("}\n"));
        assert!(!formatted.ends_with("\n\n"));
        assert_eq!(standalone.stdout, formatted);
    }
}
