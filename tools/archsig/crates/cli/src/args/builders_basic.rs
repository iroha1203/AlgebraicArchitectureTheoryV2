//! ワークスペース・参照・記録・差分・TLA コマンドのオプション構築。

use super::spec_tokens::{parse_bound_kv, parse_with_spec, push_csv, unknown_flag_or_pos};
use super::types::*;
use archsig_ir::{IrError, IrResult};
use std::path::PathBuf;

pub(super) fn build_init_opts(args: &[String]) -> IrResult<InitOpts> {
    let parsed = parse_with_spec(args, "init")?;
    let mut out = InitOpts::default();
    for (k, v) in parsed.flags {
        match k {
            "--name" => out.name = Some(v.into_string()),
            "--dir" => out.dir = Some(PathBuf::from(v.into_string())),
            _ => unreachable!(),
        }
    }
    Ok(out)
}

pub(super) fn build_fmt_opts(args: &[String]) -> IrResult<FmtOpts> {
    let parsed = parse_with_spec(args, "fmt")?;
    let mut out = FmtOpts::default();
    for (k, _) in parsed.flags {
        if k == "--check" {
            out.check = true;
        }
    }
    out.paths = parsed.positionals.into_iter().map(PathBuf::from).collect();
    Ok(out)
}

pub(super) fn build_lock_opts(args: &[String]) -> IrResult<LockOpts> {
    let parsed = parse_with_spec(args, "lock")?;
    let mut out = LockOpts::default();
    let mut mode_set = false;
    let mut set_mode = |m: LockMode| -> IrResult<()> {
        if mode_set {
            return Err(IrError::usage(
                "conflicting_flags",
                "`archsig lock` accepts at most one of --check, --relocate, --rehash",
            ));
        }
        mode_set = true;
        out.mode = m;
        Ok(())
    };
    for (k, v) in parsed.flags {
        match k {
            "--check" => set_mode(LockMode::Check)?,
            "--relocate" => set_mode(LockMode::Relocate)?,
            "--rehash" => set_mode(LockMode::Rehash)?,
            "--anchor" => out.anchor = Some(v.into_string()),
            _ => unreachable!(),
        }
    }
    if out.anchor.is_some() && out.mode != LockMode::Rehash {
        return Err(IrError::usage(
            "conflicting_flags",
            "`--anchor` can only be used with `archsig lock --rehash`",
        ));
    }
    Ok(out)
}

pub(super) fn build_status_opts(args: &[String], global: &GlobalOpts) -> IrResult<StatusOpts> {
    let parsed = parse_with_spec(args, "status")?;
    let mut out = StatusOpts::default();
    for (k, _) in parsed.flags {
        if k == "--freshness" {
            out.freshness = true;
        }
    }
    if out.freshness && global.no_root {
        return Err(IrError::usage(
            "conflicting_flags",
            "`archsig status --freshness` cannot be combined with `--no-root`",
        ));
    }
    Ok(out)
}

pub(super) fn build_show_opts(args: &[String]) -> IrResult<ShowOpts> {
    build_handle_inspect_opts(args, "show")
}

pub(super) fn build_explain_opts(args: &[String]) -> IrResult<ExplainOpts> {
    let parsed = build_handle_inspect_opts(args, "explain")?;
    Ok(ExplainOpts {
        handle: parsed.handle,
        candidate: parsed.candidate,
    })
}

fn build_handle_inspect_opts(args: &[String], cmd_name: &str) -> IrResult<ShowOpts> {
    let parsed = parse_with_spec(args, cmd_name)?;
    let mut out = ShowOpts::default();
    let mut hash_candidate: Option<usize> = None;
    let mut flag_candidate: Option<usize> = None;

    if let Some(first_pos) = parsed.positionals.first() {
        let href = archsig_ir::store::HandleRef::parse(first_pos)?;
        out.handle = href.handle;
        hash_candidate = href.candidate_index;
    }
    if parsed.positionals.len() > 1 {
        return Err(unknown_flag_or_pos(&parsed.positionals[1], cmd_name));
    }
    for (k, v) in parsed.flags {
        match k {
            "--evidence" => out.evidence = true,
            "--candidate" => {
                if flag_candidate.is_some() || hash_candidate.is_some() {
                    return Err(IrError::usage(
                        "conflicting_flags",
                        "`--candidate` cannot be repeated or combined with `<handle>#<idx>`",
                    ));
                }
                let raw = v.as_str();
                if (raw.len() > 1 && raw.starts_with('0')) || raw.starts_with('+') {
                    return Err(IrError::usage(
                        "invalid_candidate",
                        format!("non-canonical candidate index `{raw}`"),
                    ));
                }
                let idx = raw.parse::<usize>().map_err(|_| {
                    IrError::usage("invalid_candidate", format!("invalid index `{raw}`"))
                })?;
                flag_candidate = Some(idx);
            }
            _ => unreachable!(),
        }
    }
    if out.handle.is_empty() {
        return Err(IrError::usage(
            "missing_handle",
            format!("`archsig {cmd_name} <handle>` requires a handle id"),
        ));
    }
    out.candidate = hash_candidate.or(flag_candidate);
    Ok(out)
}

pub(super) fn build_record_opts(args: &[String]) -> IrResult<RecordOpts> {
    let parsed = parse_with_spec(args, "record")?;
    let mut out = RecordOpts::default();
    for (k, v) in parsed.flags {
        match k {
            "--batch" => out.batch = Some(v.into_string()),
            "--snapshot" => out.snapshot = Some(v.into_string()),
            "--extends" => out.extends = Some(v.into_string()),
            "--origin" => out.origin = Some(v.into_string()),
            "--mode" => out.mode = Some(v.into_string()),
            "--via" => out.via = Some(v.into_string()),
            "--at" => out.at = Some(v.into_string()),
            "--note" => out.note = Some(v.into_string()),
            "--subject" => out.subject = Some(v.into_string()),
            "--owned-by" => out.owned_by = Some(v.into_string()),
            "--set" => out.sets.push(v.into_string()),
            "--candidate" => out.candidate = true,
            "--alias" => out.aliases.push(v.into_string()),
            "--complete" => out.completes.push(v.into_string()),
            "--remove" => out.removes.push(v.into_string()),
            "--interpretation" => out.interpretation = Some(v.into_string()),
            "--on" => out.on = Some(v.into_string()),
            "--adopt" => out.adopt = Some(v.into_string()),
            "--branch" => out.branch = Some(v.into_string()),
            "--where" => out.where_expr = Some(v.into_string()),
            "--param" => out.branch_params.push(v.into_string()),
            "--trace" => out.trace = Some(v.into_string()),
            "--observing" => out.observing = Some(v.into_string()),
            "--entry" => out.entries.push(v.into_string()),
            _ => unreachable!(),
        }
    }
    Ok(out)
}

pub(super) fn build_diff_opts(args: &[String]) -> IrResult<DiffOpts> {
    let parsed = parse_with_spec(args, "diff")?;
    let mut out = DiffOpts::default();
    for (k, v) in parsed.flags {
        match k {
            "--impact" => out.impact = true,
            "--changed" => push_csv(&mut out.changed, v.as_str()),
            "--changed-diff" => out.changed_diff.push(v.into_string()),
            "--on" => out.on_handle = Some(v.into_string()),
            "--target" => push_csv(&mut out.targets, v.as_str()),
            "--snf-reuse" => out.snf_reuse = true,
            _ => unreachable!(),
        }
    }
    out.snapshots = parsed.positionals;
    if (!out.changed.is_empty() || !out.changed_diff.is_empty()) && !out.impact {
        return Err(IrError::usage(
            "conflicting_flags",
            "`--changed` and `--changed-diff` on `archsig diff` require `--impact`",
        ));
    }
    let stdin_count = out.changed.iter().filter(|s| s.as_str() == "-").count()
        + out
            .changed_diff
            .iter()
            .filter(|s| s.as_str() == "-")
            .count();
    if stdin_count > 1 {
        return Err(IrError::usage(
            "duplicate_stdin",
            "`--changed -` / `--changed-diff -` may read stdin at most once",
        ));
    }
    if out.impact && (out.snf_reuse || !out.snapshots.is_empty() || out.on_handle.is_some()) {
        return Err(IrError::usage(
            "conflicting_flags",
            "`archsig diff --impact` cannot be combined with `--snf-reuse`, `--on`, or snapshot arguments",
        ));
    }
    Ok(out)
}

pub(super) fn build_tla_export_opts(
    args: &[String],
    global: &GlobalOpts,
) -> IrResult<TlaExportOpts> {
    let parsed = parse_with_spec(args, "tla export")?;
    let mut out = TlaExportOpts::default();
    let mut check_deadlock_set = false;
    let mut no_check_deadlock_set = false;
    for (k, v) in parsed.flags {
        match k {
            "--law-module" => out.law_module = Some(v.into_string()),
            "--snapshot" => out.snapshot = Some(v.into_string()),
            "--subject" => out.subjects.push(v.into_string()),
            "--on" => out.on_handle = Some(v.into_string()),
            "--from-mapping" => out.from_mapping = Some(PathBuf::from(v.into_string())),
            "--module" => out.module = Some(v.into_string()),
            "--bound" => out.bounds.push(parse_bound_kv(v.as_str(), "--bound")?),
            "--param" => out
                .param_bounds
                .push(parse_bound_kv(v.as_str(), "--param")?),
            "--op" => out.ops.push(v.into_string()),
            "--state-constraint" => out.state_constraints.push(v.into_string()),
            "--eventually" => out.eventually.push(v.into_string()),
            "--fairness" => out.fairness = Some(v.into_string()),
            "--check-deadlock" => {
                check_deadlock_set = true;
                out.check_deadlock_explicit = true;
                out.check_deadlock = v.as_bool();
            }
            "--no-check-deadlock" => {
                no_check_deadlock_set = true;
                out.check_deadlock_explicit = true;
                out.check_deadlock = false;
            }
            _ => unreachable!(),
        }
    }
    if check_deadlock_set && no_check_deadlock_set {
        return Err(IrError::usage(
            "conflicting_flags",
            "`--check-deadlock` and `--no-check-deadlock` cannot both be specified",
        ));
    }
    if out.law_module.is_none() && out.on_handle.is_none() && out.from_mapping.is_none() {
        return Err(IrError::usage(
            "missing_law_module",
            "`archsig tla export` requires `--law-module <Module>` (or `--from-mapping <PATH>`)",
        ));
    }
    if global.out_dir.is_none() {
        return Err(IrError::usage(
            "missing_out_dir",
            "`archsig tla export` requires `--out <DIR>`",
        ));
    }
    Ok(out)
}

pub(super) fn build_tla_ingest_opts(args: &[String]) -> IrResult<TlaIngestOpts> {
    let parsed = parse_with_spec(args, "tla ingest")?;
    let mut out = TlaIngestOpts::default();
    for (k, v) in parsed.flags {
        match k {
            "--mapping" => out.mapping = Some(PathBuf::from(v.into_string())),
            "--tlc-log" => out.tlc_log = Some(PathBuf::from(v.into_string())),
            "--snapshot" => out.snapshot = Some(v.into_string()),
            "--record-entity" => out.record_entity = Some(v.into_string()),
            "--record-subject" => out.record_subject = Some(v.into_string()),
            _ => unreachable!(),
        }
    }
    if out.mapping.is_none() || out.tlc_log.is_none() {
        return Err(IrError::usage(
            "missing_tla_inputs",
            "`archsig tla ingest` requires `--mapping <PATH>` and `--tlc-log <PATH>`",
        ));
    }
    Ok(out)
}
