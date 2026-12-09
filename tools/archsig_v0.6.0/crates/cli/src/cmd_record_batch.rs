//! `archsig record --batch <FILE|->` 一括記録コマンド実装。

use crate::args::{GlobalOpts, RecordOpts};
use crate::cmd_maint::CmdResult;
use crate::cmd_record::{
    build_origin_decl, finish_record_outcome, parse_expr_str, parse_param_str,
    parse_source_anchor_cli, parse_trace_entry_cli, parse_type_expr_str, parse_type_ref_str,
    parse_value_expr_str, resolve_target_map_rel, split_subject_type,
};
use crate::cmd_record_batch_parse::{
    has_non_null_field, opt_bool, opt_str, opt_str_list, parse_batch_completes, parse_batch_items,
    parse_batch_removes, parse_batch_sets, validate_batch_item_keys_and_modes,
};
use crate::loader::{read_bounded_utf8, resolve_cli_path};
use archsig_common::control::{Checkpoint, Control};
use archsig_ir::{IrError, IrResult, WireJsonObject};
use archsig_lang::ast::archmap::{
    BranchAssign, BranchDecl, BranchVal, CandidateDecl, FieldAssign, SubjectDecl, UpdateDecl,
};
use archsig_lang::ast::types::Param;
use archsig_lang::parser::workspace::parse_workspace_file;
use archsig_lang::record::{RecordAction, RecordBatchRequest, record_batch_opts};
use archsig_lang::span::{SourceFile, Span};
use std::collections::BTreeMap;
use std::io::Read;
use std::path::Path;

pub(crate) fn run_record_batch(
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

    let ws_path = global
        .workspace
        .as_ref()
        .map(|p| resolve_cli_path(cwd, p))
        .unwrap_or_else(|| cwd.join("archsig.workspace"));
    if !ws_path.exists() {
        return Err(IrError::invalid(
            "missing_workspace",
            format!(
                "`{}` not found (pass --workspace or run `archsig init`)",
                ws_path.display()
            ),
        ));
    }
    let ws_dir = ws_path
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or_else(|| Path::new("."));
    let ws_src = SourceFile::new(
        0,
        ws_path.display().to_string(),
        read_bounded_utf8(&ws_path, global.max_file_bytes)?,
    );
    let ws_ast = parse_workspace_file(&ws_src)?;
    let map_rel_path = resolve_target_map_rel(&ws_ast, ws_dir, cwd, global, opts)?;
    let root_ov = global.root.as_ref().map(|r| resolve_cli_path(cwd, r));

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

    let outcome = record_batch_opts(
        &ws_path,
        &map_rel_path,
        RecordBatchRequest {
            module_name: None,
            new_origin: None,
            reuse_origin_if_identical: true,
            actions,
            max_file_bytes: Some(global.max_file_bytes),
        },
        root_ov.as_deref(),
        global.no_fsync,
    )?;

    finish_record_outcome(outcome, Some(items.len()), global, stderr)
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
                "file_too_large",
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
            .map(|r| parse_param_str(r))
            .collect::<IrResult<_>>()?;
        let where_expr = opt_str(item, "where", item_no)?
            .map(parse_expr_str)
            .transpose()?;
        let sets = parse_batch_sets(item, item_no, false, true)?;
        let mut assigns = Vec::with_capacity(sets.len());
        for s in sets {
            let (subj, field) = s.field.split_once('.').ok_or_else(|| {
                IrError::usage(
                    "invalid_set",
                    format!(
                        "batch item #{item_no}: interpretation set key must be `subject.field`"
                    ),
                )
            })?;
            let bval = match parse_value_expr_str(&s.value_raw) {
                Ok(v) => BranchVal::Value(v),
                Err(_) => BranchVal::Expr(parse_expr_str(&s.value_raw)?),
            };
            assigns.push(BranchAssign {
                subject: subj.to_owned(),
                field: field.to_owned(),
                value: bval,
                anchor: s.anchor,
                span: sp,
            });
        }
        actions.push(RecordAction::AddInterpretationBranch {
            interp_id: interp_id.to_owned(),
            on_snapshot: on_snap,
            branch: BranchDecl {
                id: branch_id,
                params,
                where_expr,
                by_origin: origin_id.to_owned(),
                anchor: at_anchor,
                assigns,
                span: sp,
            },
        });
        return Ok(());
    }

    if let Some(trace_id) = trace_opt {
        let raw_on = opt_str(item, "on", item_no)?.ok_or_else(|| {
            IrError::usage(
                "missing_on",
                format!("batch item #{item_no}: `trace` requires `on`"),
            )
        })?;
        let mut on_types = Vec::new();
        let mut trace_subj = None;
        for part in raw_on.split(',') {
            let t = part.trim();
            if t.is_empty() {
                continue;
            }
            if t.starts_with('@') {
                trace_subj = Some(t.trim_start_matches('@').to_owned());
            } else {
                on_types.push(parse_type_ref_str(t)?);
            }
        }
        if on_types.is_empty() {
            return Err(IrError::usage(
                "missing_on",
                format!("batch item #{item_no}: `trace` `--on` requires at least one TypeRef"),
            ));
        }
        let obs_raw = opt_str(item, "observing", item_no)?.ok_or_else(|| {
            IrError::usage(
                "missing_observing",
                format!("batch item #{item_no}: `trace` requires `observing`"),
            )
        })?;
        let observing = parse_type_expr_str(obs_raw)?;
        let entries = opt_str_list(item, "entry", "entries", item_no)?;
        if entries.is_empty() {
            return Err(IrError::usage(
                "missing_entry",
                format!("batch item #{item_no}: `trace` requires at least one entry"),
            ));
        }
        for e in entries {
            actions.push(RecordAction::AddTraceEntry {
                trace_id: trace_id.to_owned(),
                on_types: on_types.clone(),
                subject: trace_subj.clone(),
                observing: observing.clone(),
                by_origin: origin_id.to_owned(),
                anchor: at_anchor.clone(),
                entry: parse_trace_entry_cli(&e)?,
            });
        }
        return Ok(());
    }

    if !is_cand && !aliases.is_empty() {
        return Err(IrError::usage(
            "alias_requires_candidate",
            format!("batch item #{item_no}: `alias` requires `candidate: true`"),
        ));
    }

    let snap_id = snap_opt
        .ok_or_else(|| {
            IrError::usage(
                "missing_snapshot",
                format!("batch item #{item_no}: requires `snapshot` (or CLI `--snapshot`)"),
            )
        })?
        .to_owned();
    actions.push(RecordAction::EnsureSnapshot {
        snapshot_id: snap_id.clone(),
        extends: extends_opt.map(str::to_owned),
        by_origin: origin_id.to_owned(),
    });

    if is_cand {
        let sets = parse_batch_sets(item, item_no, subject_opt.is_some(), false)?;
        if let Some(subj_arg) = subject_opt {
            let sid = if subj_arg.contains(':') {
                split_subject_type(subj_arg)?.0
            } else {
                let trimmed = subj_arg.trim();
                if trimmed.is_empty() {
                    return Err(IrError::usage(
                        "invalid_subject_arg",
                        format!("batch item #{item_no}: `subject` cannot be empty"),
                    ));
                }
                trimmed.to_owned()
            };
            for s in sets {
                let c_orig = s.by_origin.unwrap_or_else(|| origin_id.to_owned());
                actions.push(RecordAction::AddCandidate {
                    snapshot_id: snap_id.clone(),
                    candidate: CandidateDecl::Field {
                        subject: sid.clone(),
                        field: s.field,
                        value: Box::new(s.value),
                        by_origin: c_orig,
                        anchor: s.anchor.or_else(|| at_anchor.clone()),
                        span: sp,
                    },
                });
            }
        } else {
            for s in sets {
                let (sid, field) = s.field.split_once('.').ok_or_else(|| {
                    IrError::usage(
                        "invalid_set",
                        format!("batch item #{item_no}: candidate set requires `subject.field`"),
                    )
                })?;
                let c_orig = s.by_origin.unwrap_or_else(|| origin_id.to_owned());
                actions.push(RecordAction::AddCandidate {
                    snapshot_id: snap_id.clone(),
                    candidate: CandidateDecl::Field {
                        subject: sid.to_owned(),
                        field: field.to_owned(),
                        value: Box::new(s.value),
                        by_origin: c_orig,
                        anchor: s.anchor.or_else(|| at_anchor.clone()),
                        span: sp,
                    },
                });
            }
        }
        for al in aliases {
            let (lhs, rhs) = al.split_once("==").ok_or_else(|| {
                IrError::usage(
                    "invalid_alias",
                    format!("batch item #{item_no}: `alias` expects S1==S2, got `{al}`"),
                )
            })?;
            actions.push(RecordAction::AddCandidate {
                snapshot_id: snap_id.clone(),
                candidate: CandidateDecl::Alias {
                    lhs: lhs.trim().to_owned(),
                    rhs: rhs.trim().to_owned(),
                    by_origin: origin_id.to_owned(),
                    anchor: at_anchor.clone(),
                    span: sp,
                },
            });
        }
    } else if let Some(subj_arg) = subject_opt {
        let (sid, ty) = split_subject_type(subj_arg)?;
        let sets = parse_batch_sets(item, item_no, true, false)?;
        let assigns = sets
            .into_iter()
            .map(|s| FieldAssign {
                field: s.field,
                value: s.value,
                by_origin: s.by_origin,
                anchor: s.anchor,
                span: sp,
            })
            .collect();
        actions.push(RecordAction::UpsertSubject {
            snapshot_id: snap_id.clone(),
            subject: SubjectDecl {
                id: sid,
                ty,
                owned_by: owned_by_opt.map(str::to_owned),
                by_origin: Some(origin_id.to_owned()),
                anchor: at_anchor.clone(),
                assigns,
                span: sp,
            },
        });
    } else if has_non_null_field(item, "set") {
        let sets = parse_batch_sets(item, item_no, false, false)?;
        let mut per_subj: BTreeMap<String, Vec<FieldAssign>> = BTreeMap::new();
        for s in sets {
            let (sid, field) = s.field.split_once('.').ok_or_else(|| {
                IrError::usage(
                    "invalid_set",
                    format!(
                        "batch item #{item_no}: update without `subject` requires `subject.field`"
                    ),
                )
            })?;
            per_subj
                .entry(sid.to_owned())
                .or_default()
                .push(FieldAssign {
                    field: field.to_owned(),
                    value: s.value,
                    by_origin: s.by_origin,
                    anchor: s.anchor,
                    span: sp,
                });
        }
        for (sid, assigns) in per_subj {
            actions.push(RecordAction::UpdateSubject {
                snapshot_id: snap_id.clone(),
                update: UpdateDecl {
                    subject: sid,
                    by_origin: Some(origin_id.to_owned()),
                    anchor: at_anchor.clone(),
                    assigns,
                    span: sp,
                },
            });
        }
    }

    for comp in parse_batch_completes(item, item_no, origin_id, &at_anchor, sp)? {
        actions.push(RecordAction::AddComplete {
            snapshot_id: snap_id.clone(),
            complete: comp,
        });
    }

    for rem in removes {
        actions.push(RecordAction::RemoveItem {
            snapshot_id: snap_id.clone(),
            remove: rem,
        });
    }
    Ok(())
}
