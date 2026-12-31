//! `archsig record` コマンド実装（単発／一括トランザクション共通の型安全 `.archmap` 記録アダプタ）。

mod batch;
mod batch_parse;
mod from_handle;

use self::batch_parse::ParsedSetEntry;
use crate::args::{GlobalOpts, RecordOpts};
use crate::cmd_maint::CmdResult;
use crate::loader::{read_bounded_utf8, resolve_cli_path};
use archsig_common::control::{Checkpoint, Control};
use archsig_ir::{
    Finding, FindingKind, IrError, IrResult, NextAction, ResponseEnvelope, Severity, Verdict,
};
use archsig_lang::ast::archmap::{
    ArchMapItem, BranchAssign, BranchDecl, BranchVal, CandidateDecl, CompleteDecl, FieldAssign,
    OriginDecl, OriginKind, OriginMode, RemoveDecl, SourceAnchor, SubjectDecl, UpdateDecl,
    ValueExpr,
};
use archsig_lang::ast::types::{Param, TypeRef};
use archsig_lang::check::resolve_rel_path;
use archsig_lang::parser::archmap::parse_archmap_file;
use archsig_lang::parser::workspace::parse_workspace_file;
use archsig_lang::parser::{
    parse_complete_where_str, parse_expr_str, parse_param_str, parse_source_anchor_fragment,
    parse_trace_entry_str, parse_type_expr_str, parse_type_ref_str, parse_value_expr_str,
    parse_value_or_expr_str,
};
use archsig_lang::record::{RecordAction, RecordBatchRequest, RecordOutcome, record_batch_opts};
use archsig_lang::span::{SourceFile, Span};
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

struct ParsedBranchSetEntry {
    subject: String,
    field: String,
    value: BranchVal,
    anchor: Option<SourceAnchor>,
}

struct RecordItemSpec<'a> {
    snapshot_id: &'a str,
    extends: Option<String>,
    origin_id: &'a str,
    at_anchor: &'a Option<SourceAnchor>,
    is_candidate: bool,
    subject: Option<(String, Option<TypeRef>)>,
    owned_by: Option<String>,
    sets: Vec<ParsedSetEntry>,
    has_sets: bool,
    aliases: Vec<(String, String)>,
    completes: Vec<CompleteDecl>,
    removes: Vec<RemoveDecl>,
    span: Span,
    batch_item_no: Option<usize>,
}

pub(crate) fn run_record(
    opts: &RecordOpts,
    global: &GlobalOpts,
    cwd: &Path,
    control: &Control,
    stderr: &mut String,
) -> CmdResult {
    if global.locked {
        return Err(IrError::invalid(
            "lock_stale",
            "`--locked` forbids mutating `.archmap` and `archsig.lock` via `archsig record`",
        ));
    }
    if let Err(sig) = control.checkpoint(Checkpoint::Work) {
        return Ok((crate::interrupted_envelope("record", sig), None, true));
    }

    if opts.batch.is_some() {
        if opts.adopt.is_some() {
            return Err(IrError::usage(
                "conflicting_flags",
                "`--adopt` on `archsig record` cannot be combined with `--batch`",
            ));
        }
        return batch::run_record_batch(opts, global, cwd, control, stderr);
    }
    if opts.adopt.is_some() {
        return from_handle::run_record_adopt(opts, global, cwd, control, stderr);
    }
    if opts.on.is_some() && opts.interpretation.is_none() && opts.trace.is_none() {
        return from_handle::run_record_from_handle(opts, global, cwd, control, stderr);
    }

    let (ws_path, ws_dir, map_rel_path, root_ov) = resolve_record_workspace(global, cwd)?;

    let record_mode_count = [
        opts.interpretation.is_some(),
        opts.trace.is_some(),
        opts.snapshot.is_some() || opts.extends.is_some(),
    ]
    .into_iter()
    .filter(|b| *b)
    .count();
    if record_mode_count > 1 {
        return Err(IrError::usage(
            "conflicting_flags",
            "`archsig record` accepts only one of snapshot (`--snapshot`/`--extends`), `--interpretation`, or `--trace`",
        ));
    }
    if !opts.completes.is_empty() && (opts.interpretation.is_some() || opts.trace.is_some()) {
        return Err(IrError::usage(
            "conflicting_flags",
            "`--complete` on `archsig record` cannot be combined with `--interpretation` or `--trace`",
        ));
    }
    if opts.where_expr.is_some() && opts.interpretation.is_none() && opts.completes.is_empty() {
        return Err(IrError::usage(
            "conflicting_flags",
            "`--where` on `archsig record` requires `--interpretation` or `--complete`",
        ));
    }

    let is_pure_remove = opts.extends.is_none()
        && !opts.candidate
        && opts.subject.is_none()
        && opts.sets.is_empty()
        && opts.aliases.is_empty()
        && opts.completes.is_empty()
        && opts.interpretation.is_none()
        && opts.trace.is_none()
        && opts.snapshot.is_some()
        && !opts.removes.is_empty()
        && opts.mode.is_none()
        && opts.via.is_none()
        && opts.at.is_none()
        && opts.note.is_none();

    let mut actions = Vec::new();
    let sp = Span::new(0, 0, 0);

    if is_pure_remove {
        let snap_id = opts.snapshot.clone().ok_or_else(|| {
            IrError::usage(
                "missing_snapshot",
                "`archsig record` requires `--snapshot <ID>`",
            )
        })?;
        for rem_raw in &opts.removes {
            actions.push(RecordAction::RemoveItem {
                snapshot_id: snap_id.clone(),
                remove: parse_remove_cli(rem_raw, opts.origin.as_deref())?,
            });
        }
        let outcome = commit_record_batch(
            &ws_path,
            &map_rel_path,
            None,
            actions,
            global,
            root_ov.as_deref(),
        )?;
        return finish_record_outcome(outcome, None, global, stderr);
    }

    let origin_id = opts.origin.as_deref().ok_or_else(|| {
        IrError::usage(
            "missing_origin",
            "`archsig record` requires `--origin <ID>`",
        )
    })?;
    let at_anchor = opts
        .at
        .as_deref()
        .map(parse_source_anchor_cli)
        .transpose()?;
    let has_fact_target = opts.interpretation.is_some()
        || opts.trace.is_some()
        || opts.candidate
        || opts.subject.is_some()
        || !opts.sets.is_empty()
        || !opts.aliases.is_empty()
        || !opts.completes.is_empty();
    let origin_already_exists = if opts.mode.is_none() && opts.via.is_none() && opts.note.is_none()
    {
        origin_exists_in_target_map(&ws_dir, &map_rel_path, origin_id, global.max_file_bytes)?
    } else {
        false
    };
    let new_origin = if origin_already_exists {
        None
    } else {
        build_origin_decl(
            origin_id,
            opts.mode.as_deref(),
            opts.via.as_deref(),
            if has_fact_target {
                None
            } else {
                at_anchor.clone()
            },
            opts.note.clone(),
        )?
    };

    if let Some(interp_id) = &opts.interpretation {
        let on_snap = opts.on.clone().ok_or_else(|| {
            IrError::usage(
                "missing_on_snapshot",
                "`--interpretation` requires `--on <SNAPSHOT>`",
            )
        })?;
        let branch_id = opts.branch.clone().ok_or_else(|| {
            IrError::usage(
                "missing_branch",
                "`--interpretation` requires `--branch <ID>`",
            )
        })?;
        let params: Vec<Param> = opts
            .branch_params
            .iter()
            .map(|raw| parse_param_str(raw).map_err(IrError::from))
            .collect::<IrResult<_>>()?;
        let where_expr = opts
            .where_expr
            .as_deref()
            .map(|raw| parse_expr_str(raw).map_err(IrError::from))
            .transpose()?;
        let mut branch_sets = Vec::with_capacity(opts.sets.len());
        for s in &opts.sets {
            let (lhs, val_raw) = s.split_once('=').ok_or_else(|| {
                IrError::usage(
                    "invalid_set",
                    format!("`--set` expects FIELD=VAL, got `{s}`"),
                )
            })?;
            let (subj, field) = lhs.split_once('.').ok_or_else(|| {
                IrError::usage(
                    "invalid_set",
                    format!("`--interpretation --set` requires `subject.field=VAL`, got `{lhs}`"),
                )
            })?;
            let value = parse_value_or_expr_str(val_raw.trim())?;
            branch_sets.push(ParsedBranchSetEntry {
                subject: subj.trim().to_owned(),
                field: field.trim().to_owned(),
                value,
                anchor: None,
            });
        }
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
    } else if let Some(trace_id) = &opts.trace {
        let raw_on = opts.on.as_deref().ok_or_else(|| {
            IrError::usage("missing_on", "`--trace` requires `--on <TypeRef[,...]>`")
        })?;
        let obs_raw = opts.observing.as_deref().ok_or_else(|| {
            IrError::usage(
                "missing_observing",
                "`--trace` requires `--observing <TypeExpr>`",
            )
        })?;
        if opts.entries.is_empty() {
            return Err(IrError::usage(
                "missing_entry",
                "`--trace` requires at least one `--entry`",
            ));
        }
        append_trace_actions(
            TraceActionSpec {
                trace_id,
                raw_on,
                obs_raw,
                entries: &opts.entries,
                origin_id,
                anchor: &at_anchor,
                batch_item_no: None,
            },
            &mut actions,
        )?;
    } else {
        let snap_id = opts.snapshot.clone().ok_or_else(|| {
            IrError::usage(
                "missing_snapshot",
                "`archsig record` requires `--snapshot <ID>`",
            )
        })?;
        let subject = opts
            .subject
            .as_deref()
            .map(split_subject_type)
            .transpose()?;
        let mut sets = Vec::with_capacity(opts.sets.len());
        if subject.is_some() {
            for s in &opts.sets {
                let (field, value) = parse_set_field_value(s)?;
                sets.push(ParsedSetEntry {
                    field,
                    value,
                    by_origin: None,
                    anchor: None,
                });
            }
        } else {
            for s in &opts.sets {
                let (lhs, val_raw) = s.split_once('=').ok_or_else(|| {
                    IrError::usage("invalid_set", format!("`--set` expects s.f=VAL, got `{s}`"))
                })?;
                let value = parse_value_expr_str(val_raw.trim())?;
                sets.push(ParsedSetEntry {
                    field: lhs.trim().to_owned(),
                    value,
                    by_origin: None,
                    anchor: None,
                });
            }
        }
        let aliases = parse_aliases(&opts.aliases, opts.candidate, None)?;
        let mut completes = Vec::with_capacity(opts.completes.len());
        if !opts.completes.is_empty() {
            let (filter_field, filter_subject) = match opts.where_expr.as_deref() {
                Some(raw_w) => {
                    if opts.completes.len() > 1 {
                        return Err(IrError::usage(
                            "conflicting_flags",
                            "`--where` cannot be combined with multiple `--complete` flags",
                        ));
                    }
                    let (f, s) = parse_complete_where_str(raw_w)?;
                    (Some(f), Some(s))
                }
                None => (None, None),
            };
            for raw_ty in &opts.completes {
                completes.push(CompleteDecl {
                    ty: parse_type_ref_str(raw_ty)?,
                    filter_field: filter_field.clone(),
                    filter_subject: filter_subject.clone(),
                    by_origin: origin_id.to_owned(),
                    anchor: at_anchor.clone(),
                    span: sp,
                });
            }
        }
        let removes = opts
            .removes
            .iter()
            .map(|rem_raw| parse_remove_cli(rem_raw, None))
            .collect::<IrResult<Vec<_>>>()?;
        append_record_actions(
            RecordItemSpec {
                snapshot_id: &snap_id,
                extends: opts.extends.clone(),
                origin_id,
                at_anchor: &at_anchor,
                is_candidate: opts.candidate,
                subject: subject.map(|(sid, ty)| (sid, Some(ty))),
                owned_by: opts.owned_by.clone(),
                sets,
                has_sets: !opts.sets.is_empty(),
                aliases,
                completes,
                removes,
                span: sp,
                batch_item_no: None,
            },
            &mut actions,
        )?;
    }

    let commit_res = commit_record_batch(
        &ws_path,
        &map_rel_path,
        new_origin,
        actions,
        global,
        root_ov.as_deref(),
    );
    finish_record_commit(commit_res, opts, &map_rel_path, None, global, stderr)
}

fn resolve_record_workspace(
    global: &GlobalOpts,
    cwd: &Path,
) -> IrResult<(PathBuf, PathBuf, String, Option<PathBuf>)> {
    let ws_path = global
        .workspace
        .as_ref()
        .map(|p| resolve_cli_path(cwd, p))
        .unwrap_or_else(|| cwd.join("archsig.workspace"));
    archsig_common::fs::reject_symlink_if_exists(&ws_path)
        .map_err(archsig_ir::error::fs_err_to_ir)?;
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
        .unwrap_or_else(|| Path::new("."))
        .to_path_buf();
    let ws_src = SourceFile::new(
        0,
        ws_path.display().to_string(),
        read_bounded_utf8(&ws_path, global.max_file_bytes)?,
    );
    let ws_ast = parse_workspace_file(&ws_src)?;
    let explicit: Option<&PathBuf> = match global.maps.as_slice() {
        [] => None,
        [single] => Some(single),
        _ => {
            return Err(IrError::usage(
                "ambiguous_map",
                "`archsig record` accepts at most one `--map` path",
            ));
        }
    };
    let map_rel_path = if let Some(p) = explicit {
        let abs = resolve_cli_path(cwd, p);
        let rel = abs.strip_prefix(&ws_dir).unwrap_or(p.as_path());
        rel.to_string_lossy().replace('\\', "/")
    } else if ws_ast.maps.len() == 1 {
        ws_ast.maps[0].clone()
    } else {
        return Err(IrError::usage(
            "missing_map",
            "`archsig record` requires `--map <PATH>` when workspace lists multiple maps",
        ));
    };
    let root_ov = global.root.as_ref().map(|r| resolve_cli_path(cwd, r));
    Ok((ws_path, ws_dir, map_rel_path, root_ov))
}

fn commit_record_batch(
    ws_path: &Path,
    map_rel_path: &str,
    new_origin: Option<OriginDecl>,
    actions: Vec<RecordAction>,
    global: &GlobalOpts,
    root_ov: Option<&Path>,
) -> IrResult<RecordOutcome> {
    record_batch_opts(
        ws_path,
        map_rel_path,
        RecordBatchRequest {
            module_name: None,
            new_origin,
            reuse_origin_if_identical: true,
            actions,
            max_file_bytes: Some(global.max_file_bytes),
        },
        root_ov,
        global.no_fsync,
    )
    .map_err(IrError::from)
}

struct InterpBranchSpec<'a> {
    interp_id: &'a str,
    on_snapshot: String,
    branch_id: String,
    params: Vec<Param>,
    where_expr: Option<archsig_lang::ast::expr::Expr>,
    sets: Vec<ParsedBranchSetEntry>,
    origin_id: &'a str,
    anchor: Option<SourceAnchor>,
    span: Span,
}

fn lower_interpretation_branch_action(spec: InterpBranchSpec<'_>) -> RecordAction {
    let assigns = spec
        .sets
        .into_iter()
        .map(|s| BranchAssign {
            subject: s.subject,
            field: s.field,
            value: s.value,
            anchor: s.anchor,
            span: spec.span,
        })
        .collect();
    RecordAction::AddInterpretationBranch {
        interp_id: spec.interp_id.to_owned(),
        on_snapshot: spec.on_snapshot,
        branch: BranchDecl {
            id: spec.branch_id,
            params: spec.params,
            where_expr: spec.where_expr,
            by_origin: spec.origin_id.to_owned(),
            anchor: spec.anchor,
            assigns,
            span: spec.span,
        },
    }
}

struct TraceActionSpec<'a> {
    trace_id: &'a str,
    raw_on: &'a str,
    obs_raw: &'a str,
    entries: &'a [String],
    origin_id: &'a str,
    anchor: &'a Option<SourceAnchor>,
    batch_item_no: Option<usize>,
}

fn append_trace_actions(
    spec: TraceActionSpec<'_>,
    actions: &mut Vec<RecordAction>,
) -> IrResult<()> {
    let prefix = spec
        .batch_item_no
        .map_or_else(String::new, |n| format!("batch item #{n}: "));
    let mut on_types = Vec::new();
    let mut trace_subj = None;
    for part in spec.raw_on.split(',') {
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
            format!("{prefix}`--trace --on` requires at least one TypeRef"),
        ));
    }
    let observing = parse_type_expr_str(spec.obs_raw)?;
    for raw_e in spec.entries {
        let entry = parse_trace_entry_str(raw_e)?;
        actions.push(RecordAction::AddTraceEntry {
            trace_id: spec.trace_id.to_owned(),
            on_types: on_types.clone(),
            subject: trace_subj.clone(),
            observing: observing.clone(),
            by_origin: spec.origin_id.to_owned(),
            anchor: spec.anchor.clone(),
            entry,
        });
    }
    Ok(())
}

fn parse_aliases(
    raw_aliases: &[String],
    is_candidate: bool,
    batch_item_no: Option<usize>,
) -> IrResult<Vec<(String, String)>> {
    if !is_candidate && !raw_aliases.is_empty() {
        return Err(IrError::usage(
            "alias_requires_candidate",
            match batch_item_no {
                Some(n) => format!("batch item #{n}: `alias` requires `candidate: true`"),
                None => "`--alias` requires `--candidate`".to_owned(),
            },
        ));
    }
    raw_aliases
        .iter()
        .map(|al| {
            let (lhs, rhs) = al.split_once("==").ok_or_else(|| {
                let msg = match batch_item_no {
                    Some(n) => format!("batch item #{n}: `alias` expects S1==S2, got `{al}`"),
                    None => format!("`--alias` expects S1==S2, got `{al}`"),
                };
                IrError::usage("invalid_alias", msg)
            })?;
            Ok((lhs.trim().to_owned(), rhs.trim().to_owned()))
        })
        .collect()
}

fn append_record_actions(
    spec: RecordItemSpec<'_>,
    actions: &mut Vec<RecordAction>,
) -> IrResult<()> {
    let snap_id = spec.snapshot_id;
    let origin_id = spec.origin_id;
    let at_anchor = spec.at_anchor;
    let sp = spec.span;

    actions.push(RecordAction::EnsureSnapshot {
        snapshot_id: snap_id.to_owned(),
        extends: spec.extends,
        by_origin: origin_id.to_owned(),
    });

    if spec.is_candidate {
        if let Some((sid, _)) = spec.subject {
            for s in spec.sets {
                let c_orig = s.by_origin.unwrap_or_else(|| origin_id.to_owned());
                actions.push(RecordAction::AddCandidate {
                    snapshot_id: snap_id.to_owned(),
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
            for s in spec.sets {
                let (sid, field) = s.field.split_once('.').ok_or_else(|| {
                    let msg = match spec.batch_item_no {
                        Some(n) => format!("batch item #{n}: candidate set requires `subject.field`"),
                        None => format!(
                            "`--candidate --set` requires `subject.field=VAL` or `--subject`, got `{}`",
                            s.field
                        ),
                    };
                    IrError::usage("invalid_set", msg)
                })?;
                let c_orig = s.by_origin.unwrap_or_else(|| origin_id.to_owned());
                actions.push(RecordAction::AddCandidate {
                    snapshot_id: snap_id.to_owned(),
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
        for (lhs, rhs) in spec.aliases {
            actions.push(RecordAction::AddCandidate {
                snapshot_id: snap_id.to_owned(),
                candidate: CandidateDecl::Alias {
                    lhs,
                    rhs,
                    by_origin: origin_id.to_owned(),
                    anchor: at_anchor.clone(),
                    span: sp,
                },
            });
        }
    } else if let Some((sid, ty_opt)) = spec.subject {
        let ty = ty_opt.ok_or_else(|| {
            IrError::usage(
                "invalid_subject",
                "non-candidate subject requires type annotation",
            )
        })?;
        let assigns = spec
            .sets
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
            snapshot_id: snap_id.to_owned(),
            subject: SubjectDecl {
                doc_comments: Vec::new(),
                id: sid,
                ty,
                owned_by: spec.owned_by,
                by_origin: Some(origin_id.to_owned()),
                anchor: at_anchor.clone(),
                assigns,
                span: sp,
            },
        });
    } else if spec.has_sets {
        let mut per_subj: BTreeMap<String, Vec<FieldAssign>> = BTreeMap::new();
        for s in spec.sets {
            let (sid, field) = s.field.split_once('.').ok_or_else(|| {
                let msg = match spec.batch_item_no {
                    Some(n) => format!(
                        "batch item #{n}: update without `subject` requires `subject.field`"
                    ),
                    None => format!(
                        "without `--subject`, `--set` expects `subject.field=VAL`, got `{}`",
                        s.field
                    ),
                };
                IrError::usage("invalid_set", msg)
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
                snapshot_id: snap_id.to_owned(),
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

    for complete in spec.completes {
        actions.push(RecordAction::AddComplete {
            snapshot_id: snap_id.to_owned(),
            complete,
        });
    }

    for remove in spec.removes {
        actions.push(RecordAction::RemoveItem {
            snapshot_id: snap_id.to_owned(),
            remove,
        });
    }
    Ok(())
}

fn finish_record_outcome(
    outcome: RecordOutcome,
    batch_items: Option<usize>,
    global: &GlobalOpts,
    stderr: &mut String,
) -> CmdResult {
    let mut findings: Vec<Finding> = outcome
        .warnings
        .iter()
        .enumerate()
        .map(|(i, w)| Finding {
            id: format!("record.warn.{i}"),
            kind: FindingKind::Violation,
            severity: Severity::Warning,
            code: archsig_ir::FindingCode::Domain(
                archsig_ir::DomainFindingCode::ExistingAnchorDriftPreserved,
            ),
            title: w.message.clone(),
            detail: archsig_ir::finding_detail::anchor_drift_detail(&w.path, &w.range_label, None),
            locations: Vec::new(),
        })
        .collect();
    for (i, schema_name) in outcome.schema_mismatches.iter().enumerate() {
        findings.push(Finding {
            id: format!("record.schema.{i}"),
            kind: FindingKind::Violation,
            severity: Severity::Warning,
            code: archsig_ir::FindingCode::Domain(
                archsig_ir::DomainFindingCode::SchemaDigestMismatch,
            ),
            title: format!(
                "schema digest changed for `{schema_name}` in `archsig.lock`; review schema impact and run `archsig lock --rehash` once confirmed"
            ),
            detail: archsig_ir::WireJson::obj([(
                "schema",
                archsig_ir::WireJson::Str(schema_name.clone()),
            )]),
            locations: Vec::new(),
        });
    }
    if global.verbose {
        stderr.push_str(&format!(
            "[archsig] recorded into `{}` ({} warning(s))\n",
            outcome.map_path.display(),
            findings.len()
        ));
    }
    let mut next_actions = Vec::new();
    if !outcome.warnings.is_empty() {
        next_actions.push(NextAction::RunCommand {
            command: "archsig lock --relocate".to_owned(),
            reason:
                "existing locked anchors drifted and were preserved; inspect before updating lock"
                    .to_owned(),
        });
    }
    if !outcome.schema_mismatches.is_empty() {
        let reason = if !outcome.has_source_drift {
            format!(
                "schema digest changed for {} (0 drifted source anchors); after reviewing schema impact, run `archsig lock --rehash`",
                outcome.schema_mismatches.join(", ")
            )
        } else {
            format!(
                "schema digest changed for {}; review schema impact and drifted source anchors before running `archsig lock --rehash`",
                outcome.schema_mismatches.join(", ")
            )
        };
        next_actions.push(NextAction::AskHuman {
            gate: archsig_ir::HumanGate::ConfirmObservation,
            options: vec!["review_schema_change_and_rehash".to_owned()],
            reason,
        });
    }
    let summary = match batch_items {
        Some(n) => format!(
            "recorded {n} batch item(s) atomically to `{}` ({} warning(s))",
            outcome.map_path.display(),
            findings.len()
        ),
        None => format!(
            "recorded facts atomically to `{}` ({} warning(s))",
            outcome.map_path.display(),
            findings.len()
        ),
    };
    let _ = archsig_ir::resolve_exit_code(Verdict::Established, None)?;
    Ok((
        ResponseEnvelope::noncompute(
            "record",
            Verdict::Established,
            summary,
            findings,
            Vec::new(),
            next_actions,
        ),
        None,
        true,
    ))
}

fn finish_record_commit(
    commit_res: IrResult<RecordOutcome>,
    opts: &RecordOpts,
    map_rel_path: &str,
    batch_count: Option<usize>,
    global: &GlobalOpts,
    stderr: &mut String,
) -> CmdResult {
    match commit_res {
        Ok(outcome) => finish_record_outcome(outcome, batch_count, global, stderr),
        Err(err)
            if matches!(
                err.code.as_str(),
                "cross_origin_overwrite_blocked" | "observed_snapshot_mode_violation"
            ) =>
        {
            let mut env = crate::error_envelope("record", &err);
            let mut next_actions = Vec::new();
            if batch_count.is_some() {
                let mut cmd = format!("archsig record --map {map_rel_path} --candidate");
                if let Some(snap) = &opts.snapshot {
                    cmd.push_str(&format!(" --snapshot {snap}"));
                }
                if let Some(orig) = &opts.origin {
                    cmd.push_str(&format!(" --origin {orig}"));
                }
                next_actions.push(NextAction::RunCommand {
                    command: cmd,
                    reason: "set `\"candidate\": true` on conflicting batch items (or pass `--candidate`) to coexist with existing definite facts instead of overwriting".to_owned(),
                });
            } else {
                let mut cmd = format!("archsig record --map {map_rel_path} --candidate");
                if let Some(snap) = &opts.snapshot {
                    cmd.push_str(&format!(" --snapshot {snap}"));
                }
                if let Some(ext) = &opts.extends {
                    cmd.push_str(&format!(" --extends {ext}"));
                }
                if let Some(orig) = &opts.origin {
                    cmd.push_str(&format!(" --origin {orig}"));
                }
                if let Some(mode) = &opts.mode {
                    cmd.push_str(&format!(" --mode {mode}"));
                }
                if let Some(via) = &opts.via {
                    cmd.push_str(&format!(" --via {via}"));
                }
                if let Some(at) = &opts.at {
                    cmd.push_str(&format!(" --at {at}"));
                }
                if let Some(subj) = &opts.subject {
                    cmd.push_str(&format!(" --subject {subj}"));
                }
                for s in &opts.sets {
                    cmd.push_str(&format!(" --set {s}"));
                }
                next_actions.push(NextAction::RunCommand {
                    command: cmd,
                    reason: "record the conflicting observation as a coexisting candidate instead of overwriting existing definite facts".to_owned(),
                });
            }
            let triage_cmd = match &opts.snapshot {
                Some(snap) => format!("archsig triage --snapshot {snap}"),
                None => "archsig triage".to_owned(),
            };
            next_actions.push(NextAction::RunCommand {
                command: triage_cmd,
                reason: "prioritize and resolve multi-source conflicts after recording candidate"
                    .to_owned(),
            });
            env.next_actions = next_actions;
            Ok((env, None, false))
        }
        Err(err) => Err(err),
    }
}

fn origin_exists_in_target_map(
    ws_dir: &Path,
    map_rel_path: &str,
    origin_id: &str,
    max_file_bytes: u64,
) -> IrResult<bool> {
    let p = resolve_rel_path(ws_dir, map_rel_path)?;
    let text = read_bounded_utf8(&p, max_file_bytes)?;
    let src = SourceFile::new(0, p.display().to_string(), text);
    let af = parse_archmap_file(&src)?;
    Ok(af.modules.iter().any(|m| {
        m.items
            .iter()
            .any(|it| matches!(it, ArchMapItem::Origin(o) if o.id == origin_id))
    }))
}

fn parse_source_anchor_cli(raw: &str) -> IrResult<SourceAnchor> {
    parse_source_anchor_fragment(raw).map_err(IrError::from)
}

fn build_origin_decl(
    id: &str,
    mode_arg: Option<&str>,
    via_arg: Option<&str>,
    anchor: Option<SourceAnchor>,
    note: Option<String>,
) -> IrResult<Option<OriginDecl>> {
    let any_attr = mode_arg.is_some() || via_arg.is_some() || anchor.is_some() || note.is_some();
    if !any_attr {
        return Ok(None);
    }
    let via_str = via_arg.ok_or_else(|| {
        IrError::usage(
            "missing_origin_via",
            "`archsig record` requires `--via <static_analysis|runtime_observation|llm_candidate|human_adopted>` when declaring origin attributes",
        )
    })?;
    let kind = OriginKind::parse(via_str).ok_or_else(|| {
        IrError::usage("invalid_origin_kind", format!("unknown --via `{via_str}`"))
    })?;
    let mode = match mode_arg {
        Some(m) => OriginMode::parse(m).ok_or_else(|| {
            IrError::usage(
                "invalid_origin_mode",
                format!("unknown --mode `{m}` (expected observed|proposed|specification)"),
            )
        })?,
        None if kind == OriginKind::StaticAnalysis => OriginMode::Observed,
        None => {
            return Err(IrError::usage(
                "missing_origin_mode",
                format!(
                    "`archsig record` requires explicit `--mode <observed|proposed|specification>` when `--via {via_str}` is specified"
                ),
            ));
        }
    };
    Ok(Some(OriginDecl {
        doc_comments: Vec::new(),
        id: id.to_owned(),
        mode,
        kind,
        anchor,
        note,
        span: Span::new(0, 0, 0),
    }))
}

fn split_subject_type(raw: &str) -> IrResult<(String, TypeRef)> {
    let (id, ty_raw) = raw.split_once(':').ok_or_else(|| {
        IrError::usage(
            "invalid_subject_arg",
            format!("`--subject` expects ID:TypeRef, got `{raw}`"),
        )
    })?;
    let id = id.trim();
    if id.is_empty() {
        return Err(IrError::usage(
            "invalid_subject_arg",
            format!("`--subject` requires a non-empty subject ID before `:`, got `{raw}`"),
        ));
    }
    Ok((id.to_owned(), parse_type_ref_str(ty_raw.trim())?))
}

fn parse_set_field_value(raw: &str) -> IrResult<(String, ValueExpr)> {
    let (f, v) = raw.split_once('=').ok_or_else(|| {
        IrError::usage("invalid_set", format!("`--set` expects F=VAL, got `{raw}`"))
    })?;
    Ok((f.trim().to_owned(), parse_value_expr_str(v.trim())?))
}

fn parse_remove_cli(raw: &str, default_origin: Option<&str>) -> IrResult<RemoveDecl> {
    let sp = Span::new(0, 0, 0);
    let (kind, target) = raw.split_once(' ').ok_or_else(|| {
        IrError::usage(
            "invalid_remove",
            format!("`--remove` expects KIND TARGET, got `{raw}`"),
        )
    })?;
    match kind.trim() {
        "subject" => Ok(RemoveDecl::Subject {
            subject: target.trim().to_owned(),
            span: sp,
        }),
        "field" => {
            let (s, f) = target.trim().split_once('.').ok_or_else(|| {
                IrError::usage("invalid_remove", "`--remove field` expects SUBJECT.FIELD")
            })?;
            Ok(RemoveDecl::Field {
                subject: s.to_owned(),
                field: f.to_owned(),
                span: sp,
            })
        }
        "candidate" => {
            let (t, by_orig) = match target.trim().rsplit_once('@') {
                Some((base, orig)) => {
                    let o = orig.trim();
                    if o.is_empty() {
                        return Err(IrError::usage(
                            "invalid_remove",
                            "`--remove candidate` origin after `@` must not be empty",
                        ));
                    }
                    (base.trim(), Some(o.to_owned()))
                }
                None => (target.trim(), default_origin.map(str::to_owned)),
            };
            if let Some((lhs, rhs)) = t.split_once("==") {
                Ok(RemoveDecl::CandidateAlias {
                    lhs: lhs.trim().to_owned(),
                    rhs: rhs.trim().to_owned(),
                    by_origin: by_orig,
                    span: sp,
                })
            } else {
                let (s, f) = t.split_once('.').ok_or_else(|| {
                    IrError::usage(
                        "invalid_remove",
                        "`--remove candidate` expects SUBJECT.FIELD[@ORIGIN] or S1==S2[@ORIGIN]",
                    )
                })?;
                Ok(RemoveDecl::CandidateField {
                    subject: s.to_owned(),
                    field: f.to_owned(),
                    by_origin: by_orig,
                    span: sp,
                })
            }
        }
        "complete" => {
            let rest = target.trim();
            if rest.is_empty() {
                return Err(IrError::usage(
                    "invalid_remove",
                    "`--remove complete` expects TypeRef or `TypeRef where field==subj`",
                ));
            }
            let (ty_raw, filter_field, filter_subject) =
                if let Some((lhs, rhs)) = split_complete_where_target(rest) {
                    let (f, s) = parse_complete_where_str(rhs)?;
                    (lhs, Some(f), Some(s))
                } else {
                    (rest, None, None)
                };
            Ok(RemoveDecl::Complete {
                ty: parse_type_ref_str(ty_raw)?,
                filter_field,
                filter_subject,
                span: sp,
            })
        }
        other => Err(IrError::usage(
            "invalid_remove",
            format!("unknown --remove kind `{other}` (expected subject|field|complete|candidate)"),
        )),
    }
}

fn split_complete_where_target(raw: &str) -> Option<(&str, &str)> {
    let bytes = raw.as_bytes();
    let needle = b"where";
    if bytes.len() <= needle.len() + 2 {
        return None;
    }
    for i in 1..bytes.len().saturating_sub(needle.len()) {
        if bytes[i - 1].is_ascii_whitespace()
            && bytes[i..i + needle.len()].eq_ignore_ascii_case(needle)
            && bytes
                .get(i + needle.len())
                .is_some_and(|b| b.is_ascii_whitespace())
        {
            return Some((raw[..i].trim(), raw[i + needle.len()..].trim()));
        }
    }
    None
}
