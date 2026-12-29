//! `archsig record --batch <FILE|->` 一括記録コマンド実装。

use super::batch_parse::{
    has_non_null_field, opt_bool, opt_str, opt_str_list, parse_batch_branch_sets,
    parse_batch_completes, parse_batch_items, parse_batch_removes, parse_batch_sets,
    validate_batch_item_keys_and_modes,
};
use super::{
    InterpBranchSpec, RecordItemSpec, TraceActionSpec, append_record_actions, append_trace_actions,
    build_origin_decl, commit_record_batch, finish_record_commit,
    lower_interpretation_branch_action, parse_aliases, parse_source_anchor_cli,
    resolve_record_workspace, split_subject_type,
};
use crate::args::{GlobalOpts, RecordOpts};
use crate::cmd_maint::CmdResult;
use crate::loader::{read_bounded_utf8, resolve_cli_path};
use archsig_common::control::{Checkpoint, Control};
use archsig_ir::{IrError, IrResult, WireJsonObject};
use archsig_lang::ast::types::Param;
use archsig_lang::parser::{parse_expr_str, parse_param_str};
use archsig_lang::record::RecordAction;
use archsig_lang::span::Span;
use std::io::Read;
use std::path::Path;

pub(super) fn run_record_batch(
    opts: &RecordOpts,
    global: &GlobalOpts,
    cwd: &Path,
    control: &Control,
    stderr: &mut String,
) -> CmdResult {
    let has_single_conflict = opts.subject.is_some()
        || !opts.sets.is_empty()
        || opts.candidate
        || !opts.aliases.is_empty()
        || !opts.completes.is_empty()
        || !opts.removes.is_empty()
        || opts.interpretation.is_some()
        || opts.trace.is_some()
        || opts.at.is_some()
        || opts.note.is_some()
        || !opts.entries.is_empty()
        || opts.owned_by.is_some()
        || opts.on.is_some()
        || opts.branch.is_some()
        || opts.where_expr.is_some()
        || !opts.branch_params.is_empty()
        || opts.observing.is_some();
    if has_single_conflict {
        return Err(IrError::usage(
            "conflicting_flags",
            "`--batch` cannot be combined with single-item flags (`--subject`, `--set`, `--candidate`, `--alias`, `--remove`, `--at`, `--interpretation`, `--trace`, etc.)",
        ));
    }
    if let Err(sig) = control.checkpoint(Checkpoint::Work) {
        return Ok((crate::interrupted_envelope("record", sig), None, true));
    }

    let batch_src = opts
        .batch
        .as_deref()
        .ok_or_else(|| IrError::usage("missing_batch", "`--batch` requires a path or `-`"))?;
    let (ws_path, _ws_dir, map_rel_path, root_ov) = resolve_record_workspace(global, cwd)?;

    let raw_text = read_batch_text(batch_src, cwd, global.max_file_bytes)?;
    let items = parse_batch_items(&raw_text)?;
    if items.is_empty() {
        return Err(IrError::invalid(
            "empty_batch",
            "`archsig record --batch` input contains zero items",
        ));
    }

    let mut actions = Vec::new();
    for (idx, item) in items.iter().enumerate() {
        lower_batch_item(idx + 1, item, opts, &mut actions)?;
    }

    let commit_res = commit_record_batch(
        &ws_path,
        &map_rel_path,
        None,
        actions,
        global,
        root_ov.as_deref(),
    );
    finish_record_commit(
        commit_res,
        opts,
        &map_rel_path,
        Some(items.len()),
        global,
        stderr,
    )
}

fn read_batch_text(src: &str, cwd: &Path, max_file_bytes: u64) -> IrResult<String> {
    if src == "-" {
        let mut buf = Vec::new();
        let limit = max_file_bytes.saturating_add(1);
        std::io::stdin()
            .take(limit)
            .read_to_end(&mut buf)
            .map_err(|e| IrError::io_error(format!("failed to read stdin: {e}")))?;
        if (buf.len() as u64) > max_file_bytes {
            return Err(IrError::invalid(
                "input_too_large",
                format!("stdin batch exceeds `--max-file-bytes` ({max_file_bytes} bytes)"),
            ));
        }
        String::from_utf8(buf).map_err(|e| {
            IrError::invalid("invalid_utf8", format!("stdin batch must be UTF-8: {e}"))
        })
    } else {
        let path = resolve_cli_path(cwd, Path::new(src));
        read_bounded_utf8(&path, max_file_bytes)
    }
}

fn lower_batch_item(
    item_no: usize,
    item: &WireJsonObject,
    opts: &RecordOpts,
    actions: &mut Vec<RecordAction>,
) -> IrResult<()> {
    validate_batch_item_keys_and_modes(item, item_no)?;
    let sp = Span::new(0, 0, 0);
    let snap_opt = opt_str(item, "snapshot", item_no)?.or(opts.snapshot.as_deref());
    let extends_opt = opt_str(item, "extends", item_no)?.or(opts.extends.as_deref());
    let origin_opt = opt_str(item, "origin", item_no)?.or(opts.origin.as_deref());
    let mode_opt = opt_str(item, "mode", item_no)?.or(opts.mode.as_deref());
    let via_opt = opt_str(item, "via", item_no)?.or(opts.via.as_deref());
    let at_anchor = opt_str(item, "at", item_no)?
        .map(parse_source_anchor_cli)
        .transpose()?;
    let note_opt = opt_str(item, "note", item_no)?.map(str::to_owned);

    let interp_opt = opt_str(item, "interpretation", item_no)?;
    let trace_opt = opt_str(item, "trace", item_no)?;
    let subject_opt = opt_str(item, "subject", item_no)?;
    let owned_by_opt = opt_str(item, "owned_by", item_no)?;
    let is_cand = opt_bool(item, "candidate", item_no)?;
    let aliases = opt_str_list(item, "alias", "aliases", item_no)?;
    let has_complete =
        has_non_null_field(item, "complete") || has_non_null_field(item, "completes");
    let is_pure_remove_ctx = extends_opt.is_none()
        && !is_cand
        && subject_opt.is_none()
        && owned_by_opt.is_none()
        && !has_non_null_field(item, "set")
        && aliases.is_empty()
        && !has_complete
        && interp_opt.is_none()
        && trace_opt.is_none()
        && snap_opt.is_some()
        && opt_str(item, "mode", item_no)?.is_none()
        && opt_str(item, "via", item_no)?.is_none()
        && at_anchor.is_none()
        && note_opt.is_none();
    let removes = parse_batch_removes(
        item,
        item_no,
        if is_pure_remove_ctx { origin_opt } else { None },
    )?;
    let is_pure_remove = is_pure_remove_ctx && !removes.is_empty();

    if is_pure_remove {
        let snap_id = snap_opt
            .ok_or_else(|| {
                IrError::usage(
                    "missing_snapshot",
                    format!("batch item #{item_no}: requires `snapshot` (or CLI `--snapshot`)"),
                )
            })?
            .to_owned();
        for rem in removes {
            actions.push(RecordAction::RemoveItem {
                snapshot_id: snap_id.clone(),
                remove: rem,
            });
        }
        return Ok(());
    }

    let origin_id = origin_opt.ok_or_else(|| {
        IrError::usage(
            "missing_origin",
            format!("batch item #{item_no}: requires `origin` (or CLI `--origin`)"),
        )
    })?;
    if let Some(orig_decl) = build_origin_decl(origin_id, mode_opt, via_opt, None, note_opt)? {
        actions.push(RecordAction::AddOrigin(orig_decl));
    }

    if let Some(interp_id) = interp_opt {
        let on_snap = opt_str(item, "on", item_no)?
            .ok_or_else(|| {
                IrError::usage(
                    "missing_on_snapshot",
                    format!("batch item #{item_no}: `interpretation` requires `on`"),
                )
            })?
            .to_owned();
        let branch_id = opt_str(item, "branch", item_no)?
            .ok_or_else(|| {
                IrError::usage(
                    "missing_branch",
                    format!("batch item #{item_no}: `interpretation` requires `branch`"),
                )
            })?
            .to_owned();
        let params: Vec<Param> = opt_str_list(item, "param", "params", item_no)?
            .iter()
            .map(|r| parse_param_str(r).map_err(IrError::from))
            .collect::<IrResult<_>>()?;
        let where_expr = opt_str(item, "where", item_no)?
            .map(|w| parse_expr_str(w).map_err(IrError::from))
            .transpose()?;
        let branch_sets = parse_batch_branch_sets(item, item_no)?;
        actions.push(lower_interpretation_branch_action(InterpBranchSpec {
            interp_id,
            on_snapshot: on_snap,
            branch_id,
            params,
            where_expr,
            sets: branch_sets,
            origin_id,
            anchor: at_anchor,
            span: sp,
        }));
        return Ok(());
    }

    if let Some(trace_id) = trace_opt {
        let raw_on = opt_str(item, "on", item_no)?.ok_or_else(|| {
            IrError::usage(
                "missing_on",
                format!("batch item #{item_no}: `trace` requires `on`"),
            )
        })?;
        let obs_raw = opt_str(item, "observing", item_no)?.ok_or_else(|| {
            IrError::usage(
                "missing_observing",
                format!("batch item #{item_no}: `trace` requires `observing`"),
            )
        })?;
        let entries = opt_str_list(item, "entry", "entries", item_no)?;
        if entries.is_empty() {
            return Err(IrError::usage(
                "missing_entry",
                format!("batch item #{item_no}: `trace` requires at least one entry"),
            ));
        }
        return append_trace_actions(
            TraceActionSpec {
                trace_id,
                raw_on,
                obs_raw,
                entries: &entries,
                origin_id,
                anchor: &at_anchor,
                batch_item_no: Some(item_no),
            },
            actions,
        );
    }

    let parsed_aliases = parse_aliases(&aliases, is_cand, Some(item_no))?;
    let snap_id = snap_opt
        .ok_or_else(|| {
            IrError::usage(
                "missing_snapshot",
                format!("batch item #{item_no}: requires `snapshot` (or CLI `--snapshot`)"),
            )
        })?
        .to_owned();

    let has_sets = has_non_null_field(item, "set");
    let (subject, sets) = if is_cand {
        let sets = parse_batch_sets(item, item_no, subject_opt.is_some())?;
        let subj = match subject_opt {
            Some(subj_arg) if subj_arg.contains(':') => {
                Some((split_subject_type(subj_arg)?.0, None))
            }
            Some(subj_arg) => {
                let trimmed = subj_arg.trim();
                if trimmed.is_empty() {
                    return Err(IrError::usage(
                        "invalid_subject_arg",
                        format!("batch item #{item_no}: `subject` cannot be empty"),
                    ));
                }
                Some((trimmed.to_owned(), None))
            }
            None => None,
        };
        (subj, sets)
    } else if let Some(subj_arg) = subject_opt {
        let (sid, ty) = split_subject_type(subj_arg)?;
        let sets = parse_batch_sets(item, item_no, true)?;
        (Some((sid, Some(ty))), sets)
    } else if has_sets {
        (None, parse_batch_sets(item, item_no, false)?)
    } else {
        (None, Vec::new())
    };
    let completes = parse_batch_completes(item, item_no, origin_id, &at_anchor, sp)?;
    append_record_actions(
        RecordItemSpec {
            snapshot_id: &snap_id,
            extends: extends_opt.map(str::to_owned),
            origin_id,
            at_anchor: &at_anchor,
            is_candidate: is_cand,
            subject,
            owned_by: owned_by_opt.map(str::to_owned),
            sets,
            has_sets,
            aliases: parsed_aliases,
            completes,
            removes,
            span: sp,
            batch_item_no: Some(item_no),
        },
        actions,
    )
}
