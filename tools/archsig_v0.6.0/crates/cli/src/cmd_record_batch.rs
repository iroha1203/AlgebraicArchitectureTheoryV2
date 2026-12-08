//! `archsig record --batch <FILE|->` 一括記録コマンド実装。

use crate::args::{GlobalOpts, RecordOpts};
use crate::cmd_maint::CmdResult;
use crate::cmd_record::{
    build_origin_decl, finish_record_outcome, parse_complete_where_cli, parse_expr_str,
    parse_param_str, parse_remove_cli, parse_set_field_value, parse_source_anchor_cli,
    parse_trace_entry_cli, parse_type_expr_str, parse_type_ref_str, parse_value_expr_str,
    resolve_target_map_rel, split_complete_where_target, split_subject_type,
};
use crate::loader::{read_bounded_utf8, resolve_cli_path};
use archsig_common::control::{Checkpoint, Control};
use archsig_ir::json_wire::parse_wire_json;
use archsig_ir::{IrError, IrResult, WireJson, WireJsonExt, WireJsonObject};
use archsig_lang::ast::archmap::{
    BranchAssign, BranchDecl, BranchVal, CandidateDecl, CompleteDecl, FieldAssign, RemoveDecl,
    SourceAnchor, SubjectDecl, UpdateDecl, ValueExpr,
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
        archsig_lang::lock::read_no_symlink(&ws_path)?,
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

fn parse_batch_items(raw: &str) -> IrResult<Vec<WireJsonObject>> {
    let trimmed = raw.trim();
    if trimmed.is_empty() {
        return Ok(Vec::new());
    }
    if let Ok(mut wire) = parse_wire_json(trimmed.as_bytes()) {
        return match &mut wire {
            WireJson::Arr(arr) => std::mem::take(arr)
                .into_iter()
                .enumerate()
                .map(|(i, v)| {
                    v.as_obj(&format!("batch item #{}", i + 1))
                        .cloned()
                        .map_err(|_| {
                            IrError::invalid(
                                "invalid_batch_item",
                                format!("batch item #{} must be a JSON object", i + 1),
                            )
                        })
                })
                .collect(),
            WireJson::Obj(map) => {
                let mut map = std::mem::take(map);
                if let Some(arr_v) = map.remove("items").or_else(|| map.remove("records")) {
                    let arr = arr_v.as_arr("batch items").map_err(|_| {
                        IrError::invalid(
                            "invalid_batch",
                            "batch `items`/`records` field must be a JSON array",
                        )
                    })?;
                    return arr
                        .iter()
                        .enumerate()
                        .map(|(i, v)| {
                            v.as_obj(&format!("batch item #{}", i + 1))
                                .cloned()
                                .map_err(|_| {
                                    IrError::invalid(
                                        "invalid_batch_item",
                                        format!("batch item #{} must be a JSON object", i + 1),
                                    )
                                })
                        })
                        .collect();
                }
                Ok(vec![map])
            }
            _ => Err(IrError::invalid(
                "invalid_batch",
                "batch input must be a JSON object, array, or JSONL stream of objects",
            )),
        };
    }

    let mut out = Vec::new();
    for (line_no, line) in raw.lines().enumerate() {
        let lt = line.trim();
        if lt.is_empty() {
            continue;
        }
        let wire = parse_wire_json(lt.as_bytes()).map_err(|e| {
            IrError::invalid(
                "invalid_batch_item",
                format!("batch line {}: {}", line_no + 1, e.message),
            )
        })?;
        let Ok(m) = wire.as_obj("batch line") else {
            return Err(IrError::invalid(
                "invalid_batch_item",
                format!("batch line {} must be a JSON object", line_no + 1),
            ));
        };
        out.push(m.clone());
    }
    Ok(out)
}

fn opt_str<'a>(m: &'a WireJsonObject, key: &str, item_no: usize) -> IrResult<Option<&'a str>> {
    match m.get(key) {
        None | Some(WireJson::Null) => Ok(None),
        Some(WireJson::Str(s)) => Ok(Some(s.as_str())),
        _ => Err(IrError::invalid(
            "invalid_batch_item",
            format!("batch item #{item_no}: field `{key}` must be a string"),
        )),
    }
}

fn opt_bool(m: &WireJsonObject, key: &str, item_no: usize) -> IrResult<bool> {
    match m.get(key) {
        None | Some(WireJson::Null) => Ok(false),
        Some(WireJson::Bool(b)) => Ok(*b),
        _ => Err(IrError::invalid(
            "invalid_batch_item",
            format!("batch item #{item_no}: field `{key}` must be a boolean"),
        )),
    }
}

fn opt_str_list(
    m: &WireJsonObject,
    singular: &str,
    plural: &str,
    item_no: usize,
) -> IrResult<Vec<String>> {
    let mut out = Vec::new();
    for key in [singular, plural] {
        match m.get(key) {
            None | Some(WireJson::Null) => {}
            Some(WireJson::Str(s)) => out.push(s.clone()),
            Some(WireJson::Arr(arr)) => {
                for v in arr {
                    let WireJson::Str(s) = v else {
                        return Err(IrError::invalid(
                            "invalid_batch_item",
                            format!("batch item #{item_no}: `{key}` elements must be strings"),
                        ));
                    };
                    out.push(s.clone());
                }
            }
            _ => {
                return Err(IrError::invalid(
                    "invalid_batch_item",
                    format!("batch item #{item_no}: `{key}` must be string or array"),
                ));
            }
        }
    }
    Ok(out)
}

struct ParsedSetEntry {
    field: String,
    value_raw: String,
    value: ValueExpr,
    by_origin: Option<String>,
    anchor: Option<SourceAnchor>,
}

fn parse_batch_value_or_expr(raw: &str, allow_expr: bool) -> IrResult<ValueExpr> {
    match parse_value_expr_str(raw) {
        Ok(v) => Ok(v),
        Err(_) if allow_expr => {
            let _ = parse_expr_str(raw)?;
            Ok(ValueExpr {
                kind: archsig_lang::ast::archmap::ValueExprKind::Missing,
                span: Span::new(0, 0, 0),
            })
        }
        Err(err) => Err(err),
    }
}

fn parse_batch_sets(
    m: &WireJsonObject,
    item_no: usize,
    has_subject: bool,
    allow_expr: bool,
) -> IrResult<Vec<ParsedSetEntry>> {
    let Some(raw_set) = m.get("set") else {
        return Ok(Vec::new());
    };
    match raw_set {
        WireJson::Null => Ok(Vec::new()),
        WireJson::Arr(arr) => {
            let mut out = Vec::with_capacity(arr.len());
            for v in arr {
                let WireJson::Str(s) = v else {
                    return Err(IrError::invalid(
                        "invalid_batch_item",
                        format!("batch item #{item_no}: `set` array elements must be strings"),
                    ));
                };
                if has_subject {
                    let (field, val) = parse_set_field_value(s)?;
                    let (_, vraw) = s.split_once('=').unwrap_or(("", ""));
                    out.push(ParsedSetEntry {
                        field,
                        value_raw: vraw.trim().to_owned(),
                        value: val,
                        by_origin: None,
                        anchor: None,
                    });
                } else {
                    let (lhs, rhs) = s.split_once('=').ok_or_else(|| {
                        IrError::usage(
                            "invalid_set",
                            format!("batch item #{item_no}: expected `s.f=VAL`, got `{s}`"),
                        )
                    })?;
                    let rhs_trimmed = rhs.trim();
                    out.push(ParsedSetEntry {
                        field: lhs.trim().to_owned(),
                        value_raw: rhs_trimmed.to_owned(),
                        value: parse_batch_value_or_expr(rhs_trimmed, allow_expr)?,
                        by_origin: None,
                        anchor: None,
                    });
                }
            }
            Ok(out)
        }
        WireJson::Obj(obj) => {
            let mut out = Vec::with_capacity(obj.len());
            for (k, v) in obj {
                match v {
                    WireJson::Str(vraw) => {
                        let value = parse_batch_value_or_expr(vraw, allow_expr)?;
                        out.push(ParsedSetEntry {
                            field: k.clone(),
                            value_raw: vraw.clone(),
                            value,
                            by_origin: None,
                            anchor: None,
                        });
                    }
                    WireJson::Obj(fobj) => {
                        let vraw = opt_str(fobj, "value", item_no)?.ok_or_else(|| {
                            IrError::invalid(
                                "invalid_batch_item",
                                format!("batch item #{item_no}: `set.{k}` object requires string `value`"),
                            )
                        })?;
                        let at = opt_str(fobj, "at", item_no)?
                            .map(parse_source_anchor_cli)
                            .transpose()?;
                        let by_o = opt_str(fobj, "origin", item_no)?.map(str::to_owned);
                        let value = parse_batch_value_or_expr(vraw, allow_expr)?;
                        out.push(ParsedSetEntry {
                            field: k.clone(),
                            value_raw: vraw.to_owned(),
                            value,
                            by_origin: by_o,
                            anchor: at,
                        });
                    }
                    other => {
                        let vraw = other.to_canonical_json_line();
                        let value = parse_value_expr_str(&vraw)?;
                        out.push(ParsedSetEntry {
                            field: k.clone(),
                            value_raw: vraw,
                            value,
                            by_origin: None,
                            anchor: None,
                        });
                    }
                }
            }
            Ok(out)
        }
        _ => Err(IrError::invalid(
            "invalid_batch_item",
            format!("batch item #{item_no}: `set` must be an object or array"),
        )),
    }
}

fn lower_batch_item(
    item_no: usize,
    item: &WireJsonObject,
    opts: &RecordOpts,
    actions: &mut Vec<RecordAction>,
) -> IrResult<()> {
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
    let has_complete = !matches!(item.get("complete"), None | Some(WireJson::Null))
        || !matches!(item.get("completes"), None | Some(WireJson::Null));
    let is_pure_remove_ctx = extends_opt.is_none()
        && !is_cand
        && subject_opt.is_none()
        && matches!(item.get("set"), None | Some(WireJson::Null))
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
        let snap_id = snap_opt.unwrap().to_owned();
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
            let sid = subj_arg
                .split_once(':')
                .map_or(subj_arg.trim(), |(s, _)| s.trim());
            for s in sets {
                let c_orig = s.by_origin.unwrap_or_else(|| origin_id.to_owned());
                actions.push(RecordAction::AddCandidate {
                    snapshot_id: snap_id.clone(),
                    candidate: CandidateDecl::Field {
                        subject: sid.to_owned(),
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
    } else if !matches!(item.get("set"), None | Some(WireJson::Null)) {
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

fn parse_batch_completes(
    m: &WireJsonObject,
    item_no: usize,
    default_origin: &str,
    default_anchor: &Option<SourceAnchor>,
    sp: Span,
) -> IrResult<Vec<CompleteDecl>> {
    let mut out = Vec::new();
    for key in ["complete", "completes"] {
        match m.get(key) {
            None | Some(WireJson::Null) => {}
            Some(WireJson::Str(s)) => {
                out.push(parse_batch_complete_str(
                    s,
                    default_origin,
                    default_anchor.clone(),
                    sp,
                )?);
            }
            Some(WireJson::Obj(obj)) => {
                out.push(parse_batch_complete_obj(
                    obj,
                    item_no,
                    default_origin,
                    default_anchor.clone(),
                    sp,
                )?);
            }
            Some(WireJson::Arr(arr)) => {
                for v in arr {
                    match v {
                        WireJson::Str(s) => out.push(parse_batch_complete_str(
                            s,
                            default_origin,
                            default_anchor.clone(),
                            sp,
                        )?),
                        WireJson::Obj(obj) => out.push(parse_batch_complete_obj(
                            obj,
                            item_no,
                            default_origin,
                            default_anchor.clone(),
                            sp,
                        )?),
                        _ => {
                            return Err(IrError::invalid(
                                "invalid_batch_item",
                                format!(
                                    "batch item #{item_no}: `complete` entries must be string or object"
                                ),
                            ));
                        }
                    }
                }
            }
            _ => {
                return Err(IrError::invalid(
                    "invalid_batch_item",
                    format!("batch item #{item_no}: `{key}` must be string, object, or array"),
                ));
            }
        }
    }
    Ok(out)
}

fn parse_batch_complete_str(
    raw: &str,
    origin: &str,
    anchor: Option<SourceAnchor>,
    span: Span,
) -> IrResult<CompleteDecl> {
    let trimmed = raw.trim();
    let (ty_raw, filter_field, filter_subject) =
        if let Some((lhs, rhs)) = split_complete_where_target(trimmed) {
            let (f, s) = parse_complete_where_cli(rhs)?;
            (lhs, Some(f), Some(s))
        } else {
            (trimmed, None, None)
        };
    Ok(CompleteDecl {
        ty: parse_type_ref_str(ty_raw)?,
        filter_field,
        filter_subject,
        by_origin: origin.to_owned(),
        anchor,
        span,
    })
}

fn parse_batch_complete_obj(
    obj: &WireJsonObject,
    item_no: usize,
    default_origin: &str,
    default_anchor: Option<SourceAnchor>,
    span: Span,
) -> IrResult<CompleteDecl> {
    let ty_raw = opt_str(obj, "type", item_no)?.ok_or_else(|| {
        IrError::invalid(
            "invalid_batch_item",
            format!("batch item #{item_no}: complete object requires `type`"),
        )
    })?;
    let (filter_field, filter_subject) = match opt_str(obj, "where", item_no)? {
        Some(w) => {
            let (f, s) = parse_complete_where_cli(w)?;
            (Some(f), Some(s))
        }
        None => (None, None),
    };
    let by_origin = opt_str(obj, "origin", item_no)?
        .unwrap_or(default_origin)
        .to_owned();
    let anchor = opt_str(obj, "at", item_no)?
        .map(parse_source_anchor_cli)
        .transpose()?
        .or(default_anchor);
    Ok(CompleteDecl {
        ty: parse_type_ref_str(ty_raw)?,
        filter_field,
        filter_subject,
        by_origin,
        anchor,
        span,
    })
}

fn parse_batch_removes(
    m: &WireJsonObject,
    item_no: usize,
    origin_opt: Option<&str>,
) -> IrResult<Vec<RemoveDecl>> {
    let mut out = Vec::new();
    for key in ["remove", "removes"] {
        match m.get(key) {
            None | Some(WireJson::Null) => {}
            Some(WireJson::Str(s)) => out.push(parse_remove_cli(s, origin_opt)?),
            Some(WireJson::Obj(obj)) => out.push(parse_remove_obj(obj, item_no, origin_opt)?),
            Some(WireJson::Arr(arr)) => {
                for v in arr {
                    match v {
                        WireJson::Str(s) => out.push(parse_remove_cli(s, origin_opt)?),
                        WireJson::Obj(obj) => out.push(parse_remove_obj(obj, item_no, origin_opt)?),
                        _ => {
                            return Err(IrError::invalid(
                                "invalid_batch_item",
                                format!(
                                    "batch item #{item_no}: `remove` entries must be string or object"
                                ),
                            ));
                        }
                    }
                }
            }
            _ => {
                return Err(IrError::invalid(
                    "invalid_batch_item",
                    format!("batch item #{item_no}: `{key}` must be string, object, or array"),
                ));
            }
        }
    }
    Ok(out)
}

fn parse_remove_obj(
    obj: &WireJsonObject,
    item_no: usize,
    origin_opt: Option<&str>,
) -> IrResult<RemoveDecl> {
    let kind = opt_str(obj, "kind", item_no)?.ok_or_else(|| {
        IrError::invalid(
            "invalid_batch_item",
            format!("batch item #{item_no}: remove object requires `kind`"),
        )
    })?;
    let target = opt_str(obj, "target", item_no)?.ok_or_else(|| {
        IrError::invalid(
            "invalid_batch_item",
            format!("batch item #{item_no}: remove object requires `target`"),
        )
    })?;
    let by_o = opt_str(obj, "origin", item_no)?.or(origin_opt);
    parse_remove_cli(&format!("{kind} {target}"), by_o)
}
