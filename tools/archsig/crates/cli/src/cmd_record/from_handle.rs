//! Group E (E4): `archsig record --on <handle>[#<idx>]` による
//! 検証済みハンドル（`solve` / `plan-obs --from-trace` / `compose --assemble`）からの
//! `proposed` スナップショット原子的実体化（元の `observed` 由来・スナップショットを一切汚染しない）。

use crate::args::{GlobalOpts, RecordOpts};
use crate::cmd_maint::CmdResult;
use crate::cmd_record::{
    commit_record_batch, finish_record_outcome, origin_exists_in_target_map,
    parse_source_anchor_cli, resolve_record_workspace,
};
use crate::loader::load_workspace_context_with_mode;
use archsig_common::control::{Checkpoint, Control};
use archsig_ir::minimal_realization::PersistedMinimalRealization;
use archsig_ir::{
    IrError, IrResult, IrValue, UnifiedIr, Verdict, WireJson, WireJsonExt, decode_wire_ir_value,
    extract_overlay_from_handle, load_evidence, load_minimal_realization_opt,
};
use archsig_lang::ast::archmap::{
    FieldAssign, OriginDecl, OriginKind, OriginMode, SubjectDecl, UpdateDecl,
};
use archsig_lang::lock::LockCheckMode;
use archsig_lang::parser::{parse_type_ref_str, parse_value_expr_str};
use archsig_lang::record::RecordAction;
use archsig_lang::span::Span;
use std::collections::BTreeMap;
use std::path::Path;

pub(super) fn run_record_from_handle(
    opts: &RecordOpts,
    global: &GlobalOpts,
    cwd: &Path,
    control: &Control,
    stderr: &mut String,
) -> CmdResult {
    let raw_on = opts.on.as_deref().ok_or_else(|| {
        IrError::usage(
            "missing_on_handle",
            "`archsig record --on` requires `<handle>[#<idx>]`",
        )
    })?;

    // 1. `observed` 由来汚染の厳禁（`--mode observed` / `--mode specification` を即拒否）
    if let Some(m) = opts.mode.as_deref()
        && m != "proposed"
    {
        return Err(IrError::usage(
            "forbidden_origin_mode",
            format!(
                "`archsig record --on <handle>` always materializes a `proposed` snapshot and forbids `--mode {m}` to prevent polluting `observed` provenance"
            ),
        ));
    }
    if opts.candidate
        || opts.subject.is_some()
        || opts.owned_by.is_some()
        || opts.branch.is_some()
        || opts.where_expr.is_some()
        || opts.observing.is_some()
        || !opts.branch_params.is_empty()
        || !opts.entries.is_empty()
        || !opts.sets.is_empty()
        || !opts.aliases.is_empty()
        || !opts.completes.is_empty()
        || !opts.removes.is_empty()
    {
        return Err(IrError::usage(
            "conflicting_flags",
            "`archsig record --on <handle>` cannot be combined with `--candidate`, `--subject`, `--owned-by`, `--branch`, `--where`, `--param`, `--observing`, `--entry`, `--set`, `--alias`, `--complete`, or `--remove`",
        ));
    }

    let (ws_path, ws_dir, map_rel_path, root_ov) = resolve_record_workspace(global, cwd)?;

    // 2. ワークスペース IR とハンドルを陳腐化検査つきでロード
    let mut ctx_loaded =
        load_workspace_context_with_mode(global, cwd, stderr, LockCheckMode::FastFreshness)?;
    if let Err(sig) = control.checkpoint(Checkpoint::Work) {
        return Ok((crate::interrupted_envelope("record", sig), None, true));
    }
    let ir = ctx_loaded.lower_ir(control)?;

    let (href, loaded, mr_opt) =
        load_minimal_realization_opt(&ctx_loaded.state_dir, raw_on, &ir.ir_digest)?;
    if loaded.stored.envelope.verdict != Verdict::Established {
        return Err(IrError::invalid(
            "unverified_handle",
            format!(
                "`archsig record --on {raw_on}` requires an `established` verified handle, got `{}`",
                loaded.stored.envelope.verdict.as_str()
            ),
        ));
    }
    if !matches!(
        loaded.stored.command.as_str(),
        "solve" | "plan-obs" | "compose"
    ) {
        return Err(IrError::invalid(
            "unsupported_handle",
            format!(
                "`archsig record --on {raw_on}` only supports verified handles from `solve`, `plan-obs`, or `compose`, got `{}`",
                loaded.stored.command
            ),
        ));
    }

    let short_h = sanitize_ident_suffix(
        href.handle
            .strip_prefix("h_")
            .unwrap_or(&href.handle)
            .chars()
            .take(8)
            .collect::<String>()
            .as_str(),
    );
    let idx_suffix = href
        .candidate_index
        .map_or_else(String::new, |i| format!("_{i}"));
    let snap_id = opts
        .snapshot
        .clone()
        .unwrap_or_else(|| format!("proposed_{short_h}{idx_suffix}"));
    let origin_id = opts
        .origin
        .clone()
        .unwrap_or_else(|| format!("proposed_{short_h}"));

    // 3. 既存の `observed` / `specification` 由来・スナップショットの汚染を防止
    if let Some(existing_snap) = ir.object_model.snapshots.get(&snap_id)
        && existing_snap.mode != archsig_ir::OriginMode::Proposed
    {
        return Err(IrError::usage(
            "observed_snapshot_pollution_forbidden",
            format!(
                "target snapshot `{snap_id}` already exists with mode `{}`; `record --on` refuses to overwrite non-`proposed` snapshots",
                existing_snap.mode.as_str()
            ),
        ));
    }
    if let Some(existing_orig) = ir.object_model.origins.get(&origin_id)
        && existing_orig.origin_mode != archsig_ir::OriginMode::Proposed
    {
        return Err(IrError::usage(
            "observed_origin_pollution_forbidden",
            format!(
                "origin `{origin_id}` already exists with mode `{}`; `record --on` requires a `proposed` origin",
                existing_orig.origin_mode.as_str()
            ),
        ));
    }

    let via_kind = match opts.via.as_deref() {
        Some(v) => OriginKind::parse(v)
            .ok_or_else(|| IrError::usage("invalid_origin_kind", format!("unknown --via `{v}`")))?,
        None => OriginKind::LlmCandidate,
    };
    let at_anchor = opts
        .at
        .as_deref()
        .map(parse_source_anchor_cli)
        .transpose()?;
    let origin_already_exists =
        origin_exists_in_target_map(&ws_dir, &map_rel_path, &origin_id, global.max_file_bytes)?;
    let sp = Span::new(0, 0, 0);
    let new_origin = if origin_already_exists {
        None
    } else {
        Some(OriginDecl {
            doc_comments: Vec::new(),
            id: origin_id.clone(),
            mode: OriginMode::Proposed,
            kind: via_kind,
            anchor: at_anchor.clone(),
            note: Some(opts.note.clone().unwrap_or_else(|| {
                format!("materialized proposed snapshot from verified handle {raw_on}")
            })),
            span: sp,
        })
    };

    // 4. ハンドル種別に応じた原子的 RecordAction 列の生成
    let actions = if let Some(mr) = mr_opt {
        if opts.extends.is_some() {
            return Err(IrError::usage(
                "conflicting_flags",
                "`--extends` cannot be combined with `record --on <minimal-realization-handle>` (materializes a standalone proposed snapshot)",
            ));
        }
        if let Some(idx) = href.candidate_index
            && idx != 0
        {
            return Err(IrError::usage(
                "candidate_out_of_range",
                format!(
                    "minimal realization handle `{}` only supports index #0, got #{idx}",
                    href.handle
                ),
            ));
        }
        build_actions_from_minimal_realization(&ir, &mr, &snap_id, &origin_id, &at_anchor, sp)?
    } else if loaded.stored.command == "compose" {
        if opts.extends.is_some() {
            return Err(IrError::usage(
                "conflicting_flags",
                "`--extends` cannot be combined with `record --on <compose-handle>` (materializes a standalone assembled proposed snapshot)",
            ));
        }
        let ev = load_evidence(&ctx_loaded.state_dir, &href.handle)?;
        build_actions_from_compose_assemble(
            &ir,
            &ev.certificates,
            &loaded.stored.envelope.candidates,
            href.candidate_index,
            &snap_id,
            &origin_id,
            &at_anchor,
            sp,
        )?
    } else {
        let ov = extract_overlay_from_handle(&loaded, &href)?;
        let base_snap = opts.extends.clone().or(ov.snapshot_id.clone());
        build_actions_from_overlay(&snap_id, base_snap, &ov, &origin_id, &at_anchor, sp)?
    };

    let outcome = commit_record_batch(
        &ws_path,
        &map_rel_path,
        new_origin,
        actions,
        global,
        root_ov.as_deref(),
    )?;
    finish_record_outcome(outcome, None, global, stderr)
}

fn build_actions_from_minimal_realization(
    ir: &UnifiedIr,
    mr: &PersistedMinimalRealization,
    snap_id: &str,
    origin_id: &str,
    at_anchor: &Option<archsig_lang::ast::archmap::SourceAnchor>,
    sp: Span,
) -> IrResult<Vec<RecordAction>> {
    let mut actions = vec![RecordAction::EnsureSnapshot {
        snapshot_id: snap_id.to_owned(),
        extends: None,
        by_origin: origin_id.to_owned(),
    }];
    for (s_idx, s) in mr.sorts.iter().enumerate() {
        if s.state_dim == 0 || s.input_matrix.iter().any(Vec::is_empty) {
            return Err(IrError::invalid(
                "invalid_handle",
                format!(
                    "minimal realization sort `{}` has empty input matrix",
                    s.sort
                ),
            ));
        }
        let type_name = resolve_entity_type_ref_str(ir, &s.sort);
        let ty = parse_type_ref_str(&type_name)?;
        let mut assigns = Vec::with_capacity(s.state_dim);
        for (row_idx, fname) in s.state_var_names.iter().enumerate() {
            let raw_val =
                format_realization_scalar_dsl(&s.input_matrix[row_idx][0], &mr.coeff_domain);
            let value = parse_value_expr_str(&raw_val)?;
            assigns.push(FieldAssign {
                field: fname.clone(),
                value,
                by_origin: None,
                anchor: None,
                span: sp,
            });
        }
        let short_sort = sanitize_lower_ident(s.sort.rsplit('.').next().unwrap_or(&s.sort));
        let subj_id = if mr.sorts.len() == 1 {
            format!("{short_sort}_realized")
        } else {
            format!("{short_sort}_realized_{s_idx}")
        };
        actions.push(RecordAction::UpsertSubject {
            snapshot_id: snap_id.to_owned(),
            subject: SubjectDecl {
                doc_comments: Vec::new(),
                id: subj_id,
                ty,
                owned_by: None,
                by_origin: Some(origin_id.to_owned()),
                anchor: at_anchor.clone(),
                assigns,
                span: sp,
            },
        });
    }
    Ok(actions)
}

#[allow(clippy::too_many_arguments)]
fn build_actions_from_compose_assemble(
    ir: &UnifiedIr,
    certs: &BTreeMap<String, WireJson>,
    candidates: &[archsig_ir::CandidateEntry],
    idx_opt: Option<usize>,
    snap_id: &str,
    origin_id: &str,
    at_anchor: &Option<archsig_lang::ast::archmap::SourceAnchor>,
    sp: Span,
) -> IrResult<Vec<RecordAction>> {
    let idx = idx_opt.unwrap_or(0);
    let payload = candidates
        .get(idx)
        .filter(|c| c.kind == "assembled_model")
        .map(|c| &c.payload)
        .or_else(|| (idx == 0).then(|| certs.get("assembled_map")).flatten())
        .ok_or_else(|| {
            IrError::invalid(
                "unsupported_handle",
                "compose handle does not contain an `assembled_model` candidate or `assembled_map` certificate",
            )
        })?;
    let obj = payload.as_obj("assembled_map")?;
    let assembled_subjects = obj
        .get("assembled_subjects")
        .ok_or_else(|| {
            IrError::invalid(
                "invalid_handle",
                "assembled_map missing `assembled_subjects`",
            )
        })?
        .as_obj("assembled_map.assembled_subjects")?;
    let eq_classes = obj
        .get("equivalence_classes")
        .and_then(|v| v.as_arr("assembled_map.equivalence_classes").ok());

    // 同値類の先頭メンバーから代表主体の型を逆引きし、全メンバー一覧も保持する
    let mut rep_types: BTreeMap<String, String> = BTreeMap::new();
    let mut eq_class_members: Vec<Vec<String>> = Vec::new();
    if let Some(classes) = eq_classes {
        for cls in classes {
            if let Ok(members) = cls.as_arr("equivalence_class") {
                let mut found_ty: Option<String> = None;
                let mut member_ids = Vec::new();
                let mut full_members = Vec::new();
                for m in members {
                    if let Ok(s) = m.as_str("member") {
                        full_members.push(s.to_owned());
                        if let Some((sid, oid)) = s.split_once("::") {
                            member_ids.push(oid.to_owned());
                            if found_ty.is_none()
                                && let Some(snap) = ir.object_model.snapshots.get(sid)
                                && let Some(subj) = snap.subjects.get(oid)
                            {
                                found_ty = Some(subj.type_qname.clone());
                            }
                        }
                    }
                }
                if let Some(ty) = found_ty {
                    for mid in member_ids {
                        rep_types.entry(mid).or_insert_with(|| ty.clone());
                    }
                }
                if !full_members.is_empty() {
                    eq_class_members.push(full_members);
                }
            }
        }
    }

    let mut actions = vec![RecordAction::EnsureSnapshot {
        snapshot_id: snap_id.to_owned(),
        extends: None,
        by_origin: origin_id.to_owned(),
    }];
    let mut used_ids = std::collections::BTreeSet::new();
    let mut rep_to_clean: BTreeMap<String, String> = BTreeMap::new();
    let mut member_to_clean: BTreeMap<String, String> = BTreeMap::new();
    for rep_id in assembled_subjects.keys() {
        let base_ident = sanitize_lower_ident(rep_id);
        let mut clean_id = base_ident.clone();
        let mut suffix = 1usize;
        while !used_ids.insert(clean_id.clone()) {
            clean_id = format!("{base_ident}_{suffix}");
            suffix += 1;
        }
        rep_to_clean.insert(rep_id.clone(), clean_id.clone());
        for part in rep_id.split('+') {
            if part.contains("::") {
                member_to_clean.insert(part.to_owned(), clean_id.clone());
            }
        }
    }
    for members in &eq_class_members {
        let clean = members
            .iter()
            .find_map(|m| member_to_clean.get(m).cloned())
            .or_else(|| rep_to_clean.get(&members.join("+")).cloned());
        if let Some(cid) = clean {
            for m in members {
                member_to_clean
                    .entry(m.clone())
                    .or_insert_with(|| cid.clone());
            }
        }
    }

    for (rep_id, fields_wire) in assembled_subjects {
        let ty_qname = rep_types
            .get(rep_id)
            .cloned()
            .or_else(|| {
                rep_id.split('+').find_map(|part| {
                    let (sid, oid) = part.split_once("::")?;
                    ir.object_model
                        .snapshots
                        .get(sid)
                        .and_then(|s| s.subjects.get(oid))
                        .map(|su| su.type_qname.clone())
                })
            })
            .or_else(|| {
                ir.object_model
                    .snapshots
                    .values()
                    .find_map(|s| s.subjects.get(rep_id).map(|su| su.type_qname.clone()))
            })
            .ok_or_else(|| {
                IrError::invalid(
                    "unknown_subject_type",
                    format!("could not resolve entity type for assembled subject `{rep_id}`"),
                )
            })?;
        let ty = parse_type_ref_str(&ty_qname)?;
        let fobj = fields_wire.as_obj(&format!("assembled_subjects.{rep_id}"))?;
        let mut assigns = Vec::with_capacity(fobj.len());
        for (fname, fval) in fobj {
            let ir_val =
                remap_assembled_refs(decode_wire_ir_value(fval)?, &rep_to_clean, &member_to_clean);
            let dsl_val = format_ir_value_for_dsl(&ir_val)?;
            let value = parse_value_expr_str(&dsl_val)?;
            assigns.push(FieldAssign {
                field: fname.clone(),
                value,
                by_origin: None,
                anchor: None,
                span: sp,
            });
        }
        let clean_id = rep_to_clean[rep_id].clone();
        actions.push(RecordAction::UpsertSubject {
            snapshot_id: snap_id.to_owned(),
            subject: SubjectDecl {
                doc_comments: Vec::new(),
                id: clean_id,
                ty,
                owned_by: None,
                by_origin: Some(origin_id.to_owned()),
                anchor: at_anchor.clone(),
                assigns,
                span: sp,
            },
        });
    }
    Ok(actions)
}

fn remap_assembled_refs(
    val: IrValue,
    rep_to_clean: &BTreeMap<String, String>,
    member_to_clean: &BTreeMap<String, String>,
) -> IrValue {
    match val {
        IrValue::SelfSubjectRef(t) => {
            let mapped = rep_to_clean
                .get(&t)
                .or_else(|| member_to_clean.get(&t))
                .cloned()
                .unwrap_or(t);
            IrValue::SelfSubjectRef(mapped)
        }
        IrValue::SubjectRef { snapshot, subject } => {
            if let Some(clean) = member_to_clean.get(&format!("{snapshot}::{subject}")) {
                IrValue::SelfSubjectRef(clean.clone())
            } else {
                IrValue::SubjectRef { snapshot, subject }
            }
        }
        IrValue::Some(inner) => IrValue::Some(Box::new(remap_assembled_refs(
            *inner,
            rep_to_clean,
            member_to_clean,
        ))),
        IrValue::Ctor { path, args } => IrValue::Ctor {
            path,
            args: args
                .into_iter()
                .map(|a| remap_assembled_refs(a, rep_to_clean, member_to_clean))
                .collect(),
        },
        IrValue::Tuple(xs) => IrValue::Tuple(
            xs.into_iter()
                .map(|x| remap_assembled_refs(x, rep_to_clean, member_to_clean))
                .collect(),
        ),
        IrValue::List(xs) => IrValue::List(
            xs.into_iter()
                .map(|x| remap_assembled_refs(x, rep_to_clean, member_to_clean))
                .collect(),
        ),
        IrValue::Set(xs) => IrValue::Set(
            xs.into_iter()
                .map(|x| remap_assembled_refs(x, rep_to_clean, member_to_clean))
                .collect(),
        ),
        IrValue::Map(entries) => IrValue::Map(
            entries
                .into_iter()
                .map(|(k, v)| {
                    (
                        remap_assembled_refs(k, rep_to_clean, member_to_clean),
                        remap_assembled_refs(v, rep_to_clean, member_to_clean),
                    )
                })
                .collect(),
        ),
        other => other,
    }
}

fn build_actions_from_overlay(
    snap_id: &str,
    base_snap: Option<String>,
    ov: &archsig_ir::SnapshotOverlay,
    origin_id: &str,
    at_anchor: &Option<archsig_lang::ast::archmap::SourceAnchor>,
    sp: Span,
) -> IrResult<Vec<RecordAction>> {
    if ov.override_iter().next().is_none() {
        return Err(IrError::invalid(
            "empty_candidate",
            "selected handle candidate contains no field assignments to materialize",
        ));
    }
    let mut actions = vec![RecordAction::EnsureSnapshot {
        snapshot_id: snap_id.to_owned(),
        extends: base_snap,
        by_origin: origin_id.to_owned(),
    }];
    let mut per_subj: BTreeMap<String, Vec<FieldAssign>> = BTreeMap::new();
    for ((sid, fname), entry) in ov.override_iter() {
        let value = match entry {
            archsig_ir::OverlayEntry::Known(v) => {
                let dsl = format_ir_value_for_dsl(v)?;
                parse_value_expr_str(&dsl)?
            }
            archsig_ir::OverlayEntry::Missing => parse_value_expr_str("missing")?,
        };
        per_subj.entry(sid.clone()).or_default().push(FieldAssign {
            field: fname.clone(),
            value,
            by_origin: None,
            anchor: None,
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
    Ok(actions)
}

fn format_realization_scalar_dsl(raw: &str, coeff_domain: &str) -> String {
    let s = raw.trim();
    if coeff_domain == "Q" && !s.contains('/') {
        format!("{s}/1")
    } else if let Some(inner) = coeff_domain
        .strip_prefix("Fp(")
        .and_then(|x| x.strip_suffix(')'))
        && !s.contains("mod")
    {
        format!("{s} mod {inner}")
    } else {
        s.to_owned()
    }
}

fn format_ir_value_for_dsl(val: &IrValue) -> IrResult<String> {
    Ok(match val {
        IrValue::Unit => "()".to_owned(),
        IrValue::Bool(b) => b.to_string(),
        IrValue::Int(n) => n.to_string(),
        IrValue::Rat(r) => format!("{}/{}", r.num(), r.den()),
        IrValue::Fp { value, modulus } => format!("{value} mod {modulus}"),
        IrValue::Str(s) => format!("{s:?}"),
        IrValue::Ident(id) => id.clone(),
        IrValue::Ctor { path, args } => {
            if args.is_empty() {
                path.clone()
            } else {
                let rendered = args
                    .iter()
                    .map(format_ir_value_for_dsl)
                    .collect::<IrResult<Vec<_>>>()?;
                format!("{path}({})", rendered.join(", "))
            }
        }
        IrValue::None => "None".to_owned(),
        IrValue::Some(inner) => format!("Some({})", format_ir_value_for_dsl(inner)?),
        IrValue::Tuple(xs) => {
            let rendered = xs
                .iter()
                .map(format_ir_value_for_dsl)
                .collect::<IrResult<Vec<_>>>()?;
            format!("({})", rendered.join(", "))
        }
        IrValue::List(xs) => {
            let rendered = xs
                .iter()
                .map(format_ir_value_for_dsl)
                .collect::<IrResult<Vec<_>>>()?;
            format!("[{}]", rendered.join(", "))
        }
        IrValue::Set(xs) => {
            let rendered = xs
                .iter()
                .map(format_ir_value_for_dsl)
                .collect::<IrResult<Vec<_>>>()?;
            format!("#{{{}}}", rendered.join(", "))
        }
        IrValue::SelfSubjectRef(s) => s.clone(),
        IrValue::SubjectRef { snapshot, subject } => format!("@{snapshot}/{subject}"),
        IrValue::Map(entries) => {
            let mut parts = Vec::with_capacity(entries.len());
            for (k, v) in entries {
                parts.push(format!(
                    "{} => {}",
                    format_ir_value_for_dsl(k)?,
                    format_ir_value_for_dsl(v)?
                ));
            }
            format!("{{{}}}", parts.join(", "))
        }
        IrValue::Fn { .. } => {
            return Err(IrError::unsupported(
                "unsupported_fn_value",
                "function values cannot be materialized into `.archmap` snapshots via `record --on`",
            ));
        }
    })
}

fn resolve_entity_type_ref_str(ir: &UnifiedIr, sort_name: &str) -> String {
    if ir.object_model.entities.contains_key(sort_name) {
        return sort_name.to_owned();
    }
    let short = sort_name.rsplit('.').next().unwrap_or(sort_name);
    ir.object_model
        .entities
        .keys()
        .find(|k| k.ends_with(&format!(".{short}")))
        .cloned()
        .unwrap_or_else(|| sort_name.to_owned())
}

fn sanitize_ident_suffix(raw: &str) -> String {
    let mut out = String::with_capacity(raw.len());
    for ch in raw.chars() {
        if ch.is_ascii_alphanumeric() || ch == '_' {
            out.push(ch);
        } else {
            out.push('_');
        }
    }
    if out.is_empty() { "h".to_owned() } else { out }
}

fn sanitize_lower_ident(raw: &str) -> String {
    let mut out = String::with_capacity(raw.len());
    for ch in raw.chars() {
        if ch.is_ascii_alphanumeric() || ch == '_' {
            out.push(ch.to_ascii_lowercase());
        } else {
            out.push('_');
        }
    }
    if out.is_empty() || !out.chars().next().is_some_and(|c| c.is_ascii_lowercase()) {
        format!("s_{out}")
    } else {
        out
    }
}
