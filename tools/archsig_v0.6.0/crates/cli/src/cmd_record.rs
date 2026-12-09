//! `archsig record` コマンド実装（`execution.md §3.1`・`inputs.md §4.3`）。

use crate::args::{GlobalOpts, RecordOpts};
use crate::cmd_maint::CmdResult;
use crate::cmd_record_batch_parse::ParsedSetEntry;
use crate::loader::{read_bounded_utf8, resolve_cli_path};
use archsig_common::control::{Checkpoint, Control};
use archsig_ir::{
    Finding, FindingKind, IrError, IrResult, NextAction, RESPONSE_FORMAT, RESPONSE_SEMANTICS,
    ResponseEnvelope, Severity, Verdict,
};
use archsig_lang::ast::archmap::{
    ArchMapItem, BranchAssign, BranchDecl, BranchVal, CandidateDecl, CompleteDecl, FieldAssign,
    OriginDecl, OriginKind, OriginMode, RemoveDecl, SourceAnchor, SubjectDecl, TraceEntry,
    UpdateDecl, ValueExpr,
};
use archsig_lang::ast::types::{Param, TypeExpr, TypeRef};
use archsig_lang::check::resolve_rel_path;
use archsig_lang::lexer::lex_source;
use archsig_lang::parser::Parser;
use archsig_lang::parser::archmap::{
    parse_archmap_file, parse_source_anchor_str, parse_trace_entry, parse_value_expr,
};
use archsig_lang::parser::expr::parse_expr;
use archsig_lang::parser::types::{parse_param, parse_type_expr, parse_type_ref};
use archsig_lang::parser::workspace::parse_workspace_file;
use archsig_lang::record::{RecordAction, RecordBatchRequest, RecordOutcome, record_batch_opts};
use archsig_lang::span::{SourceFile, Span};
use std::path::{Path, PathBuf};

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
        return crate::cmd_record_batch::run_record_batch(opts, global, cwd, control, stderr);
    }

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
        origin_exists_in_target_map(ws_dir, &map_rel_path, origin_id, global.max_file_bytes)?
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

    // 解釈分岐記録 (`--interpretation ID --on SNAP --branch ID ...`)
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
            .map(|raw| parse_param_str(raw))
            .collect::<IrResult<_>>()?;
        let where_expr = opts.where_expr.as_deref().map(parse_expr_str).transpose()?;
        let mut assigns = Vec::with_capacity(opts.sets.len());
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
            let bval = match parse_value_expr_str(val_raw) {
                Ok(v) => BranchVal::Value(v),
                Err(_) => BranchVal::Expr(parse_expr_str(val_raw)?),
            };
            assigns.push(BranchAssign {
                subject: subj.to_owned(),
                field: field.to_owned(),
                value: bval,
                anchor: None,
                span: sp,
            });
        }
        actions.push(RecordAction::AddInterpretationBranch {
            interp_id: interp_id.clone(),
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
    } else if let Some(trace_id) = &opts.trace {
        // 操作トレース記録 (`--trace ID --on TypeRef[,...] --observing TypeExpr --entry ...`)
        let raw_on = opts.on.as_deref().ok_or_else(|| {
            IrError::usage("missing_on", "`--trace` requires `--on <TypeRef[,...]>`")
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
                "`--trace --on` requires at least one TypeRef",
            ));
        }
        let obs_raw = opts.observing.as_deref().ok_or_else(|| {
            IrError::usage(
                "missing_observing",
                "`--trace` requires `--observing <TypeExpr>`",
            )
        })?;
        let observing = parse_type_expr_str(obs_raw)?;
        if opts.entries.is_empty() {
            return Err(IrError::usage(
                "missing_entry",
                "`--trace` requires at least one `--entry`",
            ));
        }
        for raw_e in &opts.entries {
            let entry = parse_trace_entry_cli(raw_e)?;
            actions.push(RecordAction::AddTraceEntry {
                trace_id: trace_id.clone(),
                on_types: on_types.clone(),
                subject: trace_subj.clone(),
                observing: observing.clone(),
                by_origin: origin_id.to_owned(),
                anchor: at_anchor.clone(),
                entry,
            });
        }
    } else {
        // スナップショット確定／候補／削除／別名記録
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
        if opts.candidate && subject.is_some() {
            for s in &opts.sets {
                let (field, value) = parse_set_field_value(s)?;
                sets.push(ParsedSetEntry {
                    field,
                    value_raw: String::new(),
                    value,
                    by_origin: None,
                    anchor: None,
                });
            }
        } else if opts.candidate || subject.is_none() {
            for s in &opts.sets {
                let (lhs, val_raw) = s.split_once('=').ok_or_else(|| {
                    IrError::usage("invalid_set", format!("`--set` expects s.f=VAL, got `{s}`"))
                })?;
                let value = parse_value_expr_str(val_raw)?;
                sets.push(ParsedSetEntry {
                    field: lhs.to_owned(),
                    value_raw: String::new(),
                    value,
                    by_origin: None,
                    anchor: None,
                });
            }
        } else {
            for s in &opts.sets {
                let (field, value) = parse_set_field_value(s)?;
                sets.push(ParsedSetEntry {
                    field,
                    value_raw: String::new(),
                    value,
                    by_origin: None,
                    anchor: None,
                });
            }
        }
        let aliases = if opts.candidate {
            opts.aliases
                .iter()
                .map(|al| {
                    let (lhs, rhs) = al.split_once("==").ok_or_else(|| {
                        IrError::usage(
                            "invalid_alias",
                            format!("`--alias` expects S1==S2, got `{al}`"),
                        )
                    })?;
                    Ok((lhs.trim().to_owned(), rhs.trim().to_owned()))
                })
                .collect::<IrResult<Vec<_>>>()?
        } else if !opts.aliases.is_empty() {
            return Err(IrError::usage(
                "alias_requires_candidate",
                "`--alias` requires `--candidate`",
            ));
        } else {
            Vec::new()
        };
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
                    let (f, s) = parse_complete_where_cli(raw_w)?;
                    (Some(f), Some(s))
                }
                None => (None, None),
            };
            for raw_ty in &opts.completes {
                let ty = parse_type_ref_str(raw_ty)?;
                completes.push(CompleteDecl {
                    ty,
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
            RecordActionSpec {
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

    let outcome = record_batch_opts(
        &ws_path,
        &map_rel_path,
        RecordBatchRequest {
            module_name: None,
            new_origin,
            reuse_origin_if_identical: true,
            actions,
            max_file_bytes: Some(global.max_file_bytes),
        },
        root_ov.as_deref(),
        global.no_fsync,
    )?;

    finish_record_outcome(outcome, None, global, stderr)
}

pub(crate) struct RecordActionSpec<'a> {
    pub(crate) snapshot_id: &'a str,
    pub(crate) extends: Option<String>,
    pub(crate) origin_id: &'a str,
    pub(crate) at_anchor: &'a Option<SourceAnchor>,
    pub(crate) is_candidate: bool,
    pub(crate) subject: Option<(String, Option<TypeRef>)>,
    pub(crate) owned_by: Option<String>,
    pub(crate) sets: Vec<ParsedSetEntry>,
    pub(crate) has_sets: bool,
    pub(crate) aliases: Vec<(String, String)>,
    pub(crate) completes: Vec<CompleteDecl>,
    pub(crate) removes: Vec<RemoveDecl>,
    pub(crate) span: Span,
    pub(crate) batch_item_no: Option<usize>,
}

/// 単発 CLI・バッチ入力で共通の `RecordAction` 列（スナップショット／候補／主題／更新／完了／削除）を組み立てる。
pub(crate) fn append_record_actions(
    spec: RecordActionSpec<'_>,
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
        let mut per_subj: std::collections::BTreeMap<String, Vec<FieldAssign>> =
            std::collections::BTreeMap::new();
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

pub(crate) fn finish_record_outcome(
    outcome: RecordOutcome,
    batch_items: Option<usize>,
    global: &GlobalOpts,
    stderr: &mut String,
) -> CmdResult {
    if global.verbose {
        stderr.push_str(&format!(
            "[archsig] recorded into `{}` ({} warning(s))\n",
            outcome.map_path.display(),
            outcome.warnings.len()
        ));
    }

    let findings: Vec<Finding> = outcome
        .warnings
        .iter()
        .enumerate()
        .map(|(i, w)| Finding {
            id: format!("record.warn.{i}"),
            kind: FindingKind::Violation,
            severity: Severity::Warning,
            code: "existing_anchor_drift_preserved".to_owned(),
            title: w.message.clone(),
            detail: archsig_ir::finding_detail::anchor_drift_detail(&w.path, &w.range_label, None),
            locations: Vec::new(),
        })
        .collect();
    let next_actions = if findings.is_empty() {
        Vec::new()
    } else {
        vec![NextAction::RunCommand {
            command: "archsig lock --relocate".to_owned(),
            reason:
                "existing locked anchors drifted and were preserved; inspect before updating lock"
                    .to_owned(),
        }]
    };
    let summary = match batch_items {
        Some(n) => format!(
            "recorded {n} batch item(s) atomically to `{}` ({} anchor drift warning(s))",
            outcome.map_path.display(),
            findings.len()
        ),
        None => format!(
            "recorded facts atomically to `{}` ({} anchor drift warning(s))",
            outcome.map_path.display(),
            findings.len()
        ),
    };
    let exit_code = archsig_ir::resolve_exit_code(Verdict::Established, None)?;
    Ok((
        ResponseEnvelope {
            format: RESPONSE_FORMAT.to_owned(),
            semantics: RESPONSE_SEMANTICS.to_owned(),
            command: "record".to_owned(),
            verdict: Verdict::Established,
            exit_code,
            interrupt_kind: None,
            handle: None,
            summary,
            findings,
            candidates: Vec::new(),
            missing_slots: Vec::new(),
            next_actions,
            proof_scope: None,
            evidence_ref: None,
            issues: Vec::new(),
        },
        None,
        true,
    ))
}

pub(crate) fn resolve_target_map_rel(
    ws_ast: &archsig_lang::ast::workspace::WorkspaceFile,
    ws_dir: &Path,
    cwd: &Path,
    global: &GlobalOpts,
    _opts: &RecordOpts,
) -> IrResult<String> {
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
    if let Some(p) = explicit {
        let abs = resolve_cli_path(cwd, p);
        let rel = abs.strip_prefix(ws_dir).unwrap_or(p.as_path());
        return Ok(rel.to_string_lossy().replace('\\', "/"));
    }
    if ws_ast.maps.len() == 1 {
        return Ok(ws_ast.maps[0].clone());
    }
    Err(IrError::usage(
        "missing_map",
        "`archsig record` requires `--map <PATH>` when workspace lists multiple maps",
    ))
}

pub(crate) fn origin_exists_in_target_map(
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

pub(crate) fn parse_source_anchor_cli(raw: &str) -> IrResult<SourceAnchor> {
    let sp = Span::new(0, 0, 0);
    let src = SourceFile::new(0, "<cli:--at>".to_owned(), String::new());
    let lex = lex_source(&src)?;
    let p = Parser::new(&src, &lex.tokens, &lex.doc_comments);
    parse_source_anchor_str(&p, raw, sp).map_err(IrError::from)
}

pub(crate) fn build_origin_decl(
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
    let kind = match via_str {
        "static_analysis" => OriginKind::StaticAnalysis,
        "runtime_observation" => OriginKind::RuntimeObservation,
        "llm_candidate" => OriginKind::LlmCandidate,
        "human_adopted" => OriginKind::HumanAdopted,
        other => {
            return Err(IrError::usage(
                "invalid_origin_kind",
                format!("unknown --via `{other}`"),
            ));
        }
    };
    let mode = match mode_arg {
        Some("observed") => OriginMode::Observed,
        Some("proposed") => OriginMode::Proposed,
        Some("specification") => OriginMode::Specification,
        None if kind == OriginKind::StaticAnalysis => OriginMode::Observed,
        None => {
            return Err(IrError::usage(
                "missing_origin_mode",
                format!(
                    "`archsig record` requires explicit `--mode <observed|proposed|specification>` when `--via {via_str}` is specified"
                ),
            ));
        }
        Some(other) => {
            return Err(IrError::usage(
                "invalid_origin_mode",
                format!("unknown --mode `{other}` (expected observed|proposed|specification)"),
            ));
        }
    };
    let sp = Span::new(0, 0, 0);

    Ok(Some(OriginDecl {
        doc_comments: Vec::new(),
        id: id.to_owned(),
        mode,
        kind,
        anchor,
        note,
        span: sp,
    }))
}

pub(crate) fn split_subject_type(raw: &str) -> IrResult<(String, TypeRef)> {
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

pub(crate) fn parse_set_field_value(raw: &str) -> IrResult<(String, ValueExpr)> {
    let (f, v) = raw.split_once('=').ok_or_else(|| {
        IrError::usage("invalid_set", format!("`--set` expects F=VAL, got `{raw}`"))
    })?;
    Ok((f.trim().to_owned(), parse_value_expr_str(v.trim())?))
}

fn parse_with<T>(
    label: &str,
    src_text: &str,
    f: impl FnOnce(&mut Parser<'_>) -> archsig_lang::error::LangResult<T>,
) -> IrResult<T> {
    let src = SourceFile::new(0, label.to_owned(), src_text.to_owned());
    let lex = lex_source(&src)?;
    let mut p = Parser::new(&src, &lex.tokens, &lex.doc_comments);
    let val = f(&mut p)?;
    p.expect_eof()?;
    Ok(val)
}

pub(crate) fn parse_value_expr_str(raw: &str) -> IrResult<ValueExpr> {
    parse_with("<cli:--set>", raw, parse_value_expr)
}

pub(crate) fn parse_type_ref_str(raw: &str) -> IrResult<TypeRef> {
    parse_with("<cli:TypeRef>", raw, parse_type_ref)
}

pub(crate) fn parse_type_expr_str(raw: &str) -> IrResult<TypeExpr> {
    parse_with("<cli:TypeExpr>", raw, parse_type_expr)
}

pub(crate) fn parse_param_str(raw: &str) -> IrResult<Param> {
    parse_with("<cli:--param>", raw, parse_param)
}

pub(crate) fn parse_expr_str(raw: &str) -> IrResult<archsig_lang::ast::expr::Expr> {
    parse_with("<cli:--where>", raw, parse_expr)
}

pub(crate) fn parse_complete_where_cli(raw: &str) -> IrResult<(String, String)> {
    parse_with("<cli:--where>", raw, |p| {
        let (field, _) = archsig_lang::parser::types::parse_field_key(p)?;
        p.expect(&archsig_lang::lexer::TokenKind::EqEq)?;
        let (subj, _) = p.expect_lower()?;
        Ok((field, subj))
    })
}

pub(crate) fn parse_trace_entry_cli(raw: &str) -> IrResult<TraceEntry> {
    let t = raw.trim();
    let normalized = if t.ends_with(';') {
        t.to_owned()
    } else if let Some((lhs, rhs)) = split_top_level_eq(t) {
        format!("{lhs} => {rhs};")
    } else {
        format!("{t};")
    };
    parse_with("<cli:--entry>", &normalized, parse_trace_entry)
}

fn split_top_level_eq(s: &str) -> Option<(&str, &str)> {
    let mut depth = 0i32;
    let mut in_str = false;
    let bytes = s.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        let b = bytes[i];
        if b == b'"' && (i == 0 || bytes[i - 1] != b'\\') {
            in_str = !in_str;
        } else if !in_str {
            match b {
                b'[' | b'(' | b'{' => depth += 1,
                b']' | b')' | b'}' => depth -= 1,
                b'=' if depth == 0 => {
                    if i + 1 < bytes.len() && bytes[i + 1] == b'>' {
                        return None;
                    }
                    if i + 1 < bytes.len() && bytes[i + 1] == b'=' {
                        i += 2;
                        continue;
                    }
                    return Some((s[..i].trim(), s[i + 1..].trim()));
                }
                _ => {}
            }
        }
        i += 1;
    }
    None
}

pub(crate) fn parse_remove_cli(raw: &str, default_origin: Option<&str>) -> IrResult<RemoveDecl> {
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
                    let (f, s) = parse_complete_where_cli(rhs)?;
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

pub(crate) fn split_complete_where_target(raw: &str) -> Option<(&str, &str)> {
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
