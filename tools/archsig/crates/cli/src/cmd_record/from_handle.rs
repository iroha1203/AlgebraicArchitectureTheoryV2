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
    extract_overlay_from_handle, load_evidence, load_handle_checked, load_minimal_realization_opt,
};
use archsig_lang::ast::archmap::{
    FieldAssign, OriginDecl, OriginKind, OriginMode, RemoveDecl, SourceAnchor, SubjectDecl,
    UpdateDecl, ValueExpr, ValueExprKind,
};
use archsig_lang::ast::types::FpLit;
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
    // `--map` は記録先指定であり、`map_overrides` として CWD 基準読込するとワークスペース外 CWD から失敗するため除外する。
    let mut load_global = global.clone();
    load_global.maps.clear();
    let mut ctx_loaded =
        load_workspace_context_with_mode(&load_global, cwd, stderr, LockCheckMode::FastFreshness)?;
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
        if let (Some(ext), Some(src)) = (opts.extends.as_deref(), ov.snapshot_id.as_deref())
            && ext != src
        {
            return Err(IrError::usage(
                "snapshot_mismatch",
                format!("`--extends {ext}` conflicts with handle `{raw_on}` base snapshot `{src}`"),
            ));
        }
        if let Some(ext) = opts.extends.as_deref()
            && !ir.object_model.snapshots.contains_key(ext)
        {
            return Err(IrError::usage(
                "unknown_snapshot",
                format!("unknown snapshot `{ext}` passed to `--extends`"),
            ));
        }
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

/// `archsig record --adopt <triage_handle>[#<idx>]` により、`triage` / `triage --compare` の
/// 人間確認済み候補を `observed via human_adopted` として原子的に昇格記録する（#8590）。
pub(super) fn run_record_adopt(
    opts: &RecordOpts,
    global: &GlobalOpts,
    cwd: &Path,
    control: &Control,
    stderr: &mut String,
) -> CmdResult {
    let raw_adopt = opts.adopt.as_deref().ok_or_else(|| {
        IrError::usage(
            "missing_adopt_handle",
            "`archsig record --adopt` requires `<triage_handle>[#<idx>]`",
        )
    })?;
    if let Some(m) = opts.mode.as_deref()
        && m != "observed"
    {
        return Err(IrError::usage(
            "conflicting_flags",
            format!(
                "`archsig record --adopt` always records `observed via human_adopted` and forbids `--mode {m}`"
            ),
        ));
    }
    if let Some(v) = opts.via.as_deref()
        && v != "human_adopted"
    {
        return Err(IrError::usage(
            "conflicting_flags",
            format!(
                "`archsig record --adopt` always records `via human_adopted` and forbids `--via {v}`"
            ),
        ));
    }
    if opts.on.is_some()
        || opts.candidate
        || opts.interpretation.is_some()
        || opts.trace.is_some()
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
            "`archsig record --adopt <handle>` cannot be combined with `--on`, `--candidate`, `--interpretation`, `--trace`, `--subject`, `--owned-by`, `--branch`, `--where`, `--param`, `--observing`, `--entry`, `--set`, `--alias`, `--complete`, or `--remove`",
        ));
    }
    let snap_id = opts.snapshot.clone().ok_or_else(|| {
        IrError::usage(
            "missing_snapshot",
            "`archsig record --adopt` requires `--snapshot <ID>`",
        )
    })?;

    let (ws_path, ws_dir, map_rel_path, root_ov) = resolve_record_workspace(global, cwd)?;

    let mut load_global = global.clone();
    load_global.maps.clear();
    let mut ctx_loaded =
        load_workspace_context_with_mode(&load_global, cwd, stderr, LockCheckMode::FastFreshness)?;
    if let Err(sig) = control.checkpoint(Checkpoint::Work) {
        return Ok((crate::interrupted_envelope("record", sig), None, true));
    }
    let ir = ctx_loaded.lower_ir(control)?;

    let href = archsig_ir::store::HandleRef::parse(raw_adopt)?;
    let loaded = load_handle_checked(&ctx_loaded.state_dir, &href, &ir.ir_digest)?;
    if loaded.stored.command != "triage" {
        return Err(IrError::invalid(
            "unsupported_handle",
            format!(
                "`archsig record --adopt {raw_adopt}` requires a `triage` handle, got `{}`",
                loaded.stored.command
            ),
        ));
    }
    let cand_idx = href.candidate_index.unwrap_or(0);
    let cand = loaded
        .stored
        .envelope
        .candidates
        .get(cand_idx)
        .ok_or_else(|| {
            IrError::invalid(
                "candidate_out_of_range",
                format!(
                    "triage handle `{}` has {} candidate(s); index #{cand_idx} is out of range",
                    href.handle,
                    loaded.stored.envelope.candidates.len()
                ),
            )
        })?;
    let payload_obj = cand.payload.as_obj("triage.candidate.payload")?;
    let assigns_obj = payload_obj
        .get("assignments")
        .ok_or_else(|| {
            IrError::invalid(
                "unsupported_handle",
                format!(
                    "triage candidate `{}#{cand_idx}` (kind `{}`) has no adoptable `assignments` payload",
                    href.handle, cand.kind
                ),
            )
        })?
        .as_obj("triage.candidate.payload.assignments")?;
    if assigns_obj.is_empty() {
        return Err(IrError::invalid(
            "empty_candidate",
            format!(
                "triage candidate `{}#{cand_idx}` contains no slot assignments to adopt",
                href.handle
            ),
        ));
    }

    if let Some(existing_snap) = ir.object_model.snapshots.get(&snap_id)
        && existing_snap.provenance.origin_mode != archsig_ir::OriginMode::Observed
    {
        return Err(IrError::usage(
            "conflicting_snapshot_mode",
            format!(
                "snapshot `{snap_id}` already exists with `{}` origin mode; `record --adopt` records `observed via human_adopted` facts and cannot overwrite a `proposed` snapshot",
                existing_snap.provenance.origin_mode.as_str()
            ),
        ));
    }

    let cand_snap = payload_obj.get("snapshot").and_then(|v| match v {
        WireJson::Str(s) => Some(s.clone()),
        _ => None,
    });
    let effective_extends = if ir.object_model.snapshots.contains_key(&snap_id) {
        opts.extends.clone()
    } else {
        opts.extends
            .clone()
            .or_else(|| cand_snap.clone().filter(|s| s != &snap_id))
    };
    let base_snap_id = effective_extends.clone().or(cand_snap);
    if let Some(ext) = &opts.extends
        && !ir.object_model.snapshots.contains_key(ext)
    {
        return Err(IrError::usage(
            "unknown_snapshot",
            format!("unknown snapshot `{ext}` passed to `--extends`"),
        ));
    }
    let ref_snap = base_snap_id
        .as_deref()
        .or_else(|| {
            ir.object_model
                .snapshots
                .contains_key(&snap_id)
                .then_some(snap_id.as_str())
        })
        .and_then(|s| ir.object_model.snapshots.get(s));

    let short_h = sanitize_ident_suffix(
        href.handle
            .strip_prefix("h_")
            .unwrap_or(&href.handle)
            .chars()
            .take(8)
            .collect::<String>()
            .as_str(),
    );
    let origin_id = opts
        .origin
        .clone()
        .unwrap_or_else(|| format!("human_adopted_{short_h}"));

    if let Some(existing_orig) = ir.object_model.origins.get(&origin_id)
        && (existing_orig.origin_mode != archsig_ir::OriginMode::Observed
            || existing_orig.origin_kind != archsig_ir::OriginKind::HumanAdopted)
    {
        return Err(IrError::usage(
            "conflicting_origin_provenance",
            format!(
                "origin `{origin_id}` already exists as `{} via {}`; `record --adopt` requires `observed via human_adopted`",
                existing_orig.origin_mode.as_str(),
                existing_orig.origin_kind.as_str()
            ),
        ));
    }

    let explicit_anchor = opts
        .at
        .as_deref()
        .map(parse_source_anchor_cli)
        .transpose()?;

    // ベーススナップショットから各採用スロットのアンカーを引き継ぐ（--at 明示時はそちらを優先）
    let mut parsed_slots: Vec<(String, String, IrValue, Option<SourceAnchor>)> =
        Vec::with_capacity(assigns_obj.len());
    let mut fallback_origin_anchor: Option<SourceAnchor> = explicit_anchor.clone();
    for (coord, val_json) in assigns_obj {
        let Some((subj_id, field)) = coord.split_once('.') else {
            return Err(IrError::invalid(
                "invalid_handle",
                format!("malformed assignment key `{coord}` in triage handle"),
            ));
        };
        let ir_val = decode_wire_ir_value(val_json)?;
        let slot_anchor = explicit_anchor.clone().or_else(|| {
            ref_snap.and_then(|snap| {
                let subj = snap.subjects.get(subj_id)?;
                let prov = match subj.fields.get(field) {
                    Some(archsig_ir::model::FieldState::Known { provenance, .. }) => provenance,
                    _ => &subj.provenance,
                };
                provenance_to_source_anchor(prov)
            })
        });
        if fallback_origin_anchor.is_none() {
            fallback_origin_anchor = slot_anchor.clone();
        }
        parsed_slots.push((subj_id.to_owned(), field.to_owned(), ir_val, slot_anchor));
    }
    if fallback_origin_anchor.is_none()
        && let Some(snap) = ref_snap
    {
        fallback_origin_anchor = provenance_to_source_anchor(&snap.provenance);
    }

    let origin_already_exists =
        origin_exists_in_target_map(&ws_dir, &map_rel_path, &origin_id, global.max_file_bytes)?;
    let sp = Span::new(0, 0, 0);
    let new_origin = if origin_already_exists {
        None
    } else {
        Some(OriginDecl {
            doc_comments: Vec::new(),
            id: origin_id.clone(),
            mode: OriginMode::Observed,
            kind: OriginKind::HumanAdopted,
            anchor: fallback_origin_anchor.clone(),
            note: Some(opts.note.clone().unwrap_or_else(|| {
                format!("human-adopted resolution from triage handle {raw_adopt}")
            })),
            span: sp,
        })
    };

    let mut actions = vec![RecordAction::EnsureSnapshot {
        snapshot_id: snap_id.clone(),
        extends: effective_extends.clone(),
        by_origin: origin_id.clone(),
    }];

    let mut by_subject: BTreeMap<String, Vec<FieldAssign>> = BTreeMap::new();
    let mut adopted_pairs: Vec<(String, String)> = Vec::new();
    for (subj_id, field, ir_val, slot_anchor) in parsed_slots {
        let value = ir_value_to_value_expr(&ir_val, sp)?;
        by_subject
            .entry(subj_id.clone())
            .or_default()
            .push(FieldAssign {
                field: field.clone(),
                value,
                by_origin: Some(origin_id.clone()),
                anchor: slot_anchor.or_else(|| fallback_origin_anchor.clone()),
                span: sp,
            });
        adopted_pairs.push((subj_id, field));
    }

    let target_snap_cands = ir
        .candidate_family
        .candidates_by_snapshot
        .get(&snap_id)
        .or_else(|| {
            effective_extends
                .as_deref()
                .and_then(|ext| ir.candidate_family.candidates_by_snapshot.get(ext))
        });

    for (subj_id, assigns) in by_subject {
        actions.push(RecordAction::UpdateSubject {
            snapshot_id: snap_id.clone(),
            update: UpdateDecl {
                subject: subj_id,
                by_origin: Some(origin_id.clone()),
                anchor: fallback_origin_anchor.clone(),
                assigns,
                span: sp,
            },
        });
    }

    if let Some(existing_cands) = target_snap_cands {
        for (subj_id, field) in adopted_pairs {
            let has_cand = existing_cands
                .iter()
                .any(|c| c.subject == subj_id && c.field == field);
            if has_cand {
                actions.push(RecordAction::RemoveItem {
                    snapshot_id: snap_id.clone(),
                    remove: RemoveDecl::CandidateField {
                        subject: subj_id,
                        field,
                        by_origin: None,
                        span: sp,
                    },
                });
            }
        }
    }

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

fn provenance_to_source_anchor(prov: &archsig_ir::ProvenanceRef) -> Option<SourceAnchor> {
    let path = prov.anchor_path.clone()?;
    let raw = match (prov.line_start, prov.line_end) {
        (Some(s), Some(e)) => format!("{path}:{s}-{e}"),
        (Some(s), None) => format!("{path}:{s}"),
        (None, _) => path.clone(),
    };
    Some(SourceAnchor {
        raw,
        path,
        line_start: prov.line_start,
        line_end: prov.line_end,
        span: Span::new(0, 0, 0),
    })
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
        let type_name = resolve_entity_type_ref_str(ir, &s.sort)?;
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
            let value = ir_value_to_value_expr(&ir_val, sp)?;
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
            archsig_ir::OverlayEntry::Known(v) => ir_value_to_value_expr(v, sp)?,
            archsig_ir::OverlayEntry::Missing => ValueExpr {
                kind: ValueExprKind::Missing,
                span: sp,
            },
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

fn ir_value_to_value_expr(val: &IrValue, sp: Span) -> IrResult<ValueExpr> {
    let kind = match val {
        IrValue::Unit => ValueExprKind::Unit,
        IrValue::Bool(b) => ValueExprKind::Bool(*b),
        IrValue::Int(n) => ValueExprKind::Int(n.clone()),
        IrValue::Rat(r) => ValueExprKind::Rat {
            num: r.num().clone(),
            den: r.den().clone(),
        },
        IrValue::Fp { value, modulus } => ValueExprKind::Fp(FpLit {
            value: value.clone(),
            modulus: modulus.clone(),
        }),
        IrValue::Str(s) => {
            if s.contains('\r') {
                return Err(IrError::unsupported(
                    "unsupported_string_escape",
                    "string value containing carriage return (\\r) cannot be materialized into `.archmap` DSL",
                ));
            }
            ValueExprKind::String(s.clone())
        }
        IrValue::Ident(id) | IrValue::SelfSubjectRef(id) => ValueExprKind::Ident(id.clone()),
        IrValue::SubjectRef { snapshot, subject } => ValueExprKind::SnapRef {
            snapshot: snapshot.clone(),
            subject: subject.clone(),
        },
        IrValue::Ctor { path, args } => ValueExprKind::Ctor {
            path: parse_type_ref_str(path)?,
            args: args
                .iter()
                .map(|a| ir_value_to_value_expr(a, sp))
                .collect::<IrResult<Vec<_>>>()?,
        },
        IrValue::None => ValueExprKind::None,
        IrValue::Some(inner) => ValueExprKind::Some(Box::new(ir_value_to_value_expr(inner, sp)?)),
        IrValue::Tuple(xs) => ValueExprKind::Tuple(
            xs.iter()
                .map(|x| ir_value_to_value_expr(x, sp))
                .collect::<IrResult<Vec<_>>>()?,
        ),
        IrValue::List(xs) => ValueExprKind::List(
            xs.iter()
                .map(|x| ir_value_to_value_expr(x, sp))
                .collect::<IrResult<Vec<_>>>()?,
        ),
        IrValue::Set(xs) => ValueExprKind::Set(
            xs.iter()
                .map(|x| ir_value_to_value_expr(x, sp))
                .collect::<IrResult<Vec<_>>>()?,
        ),
        IrValue::Map(entries) => {
            let mut out = Vec::with_capacity(entries.len());
            for (k, v) in entries {
                out.push((
                    ir_value_to_value_expr(k, sp)?,
                    ir_value_to_value_expr(v, sp)?,
                ));
            }
            ValueExprKind::Map(out)
        }
        IrValue::Fn { .. } => {
            return Err(IrError::unsupported(
                "unsupported_fn_value",
                "function values cannot be materialized into `.archmap` snapshots via `record --on`",
            ));
        }
    };
    Ok(ValueExpr { kind, span: sp })
}

fn resolve_entity_type_ref_str(ir: &UnifiedIr, sort_name: &str) -> IrResult<String> {
    if ir.object_model.entities.contains_key(sort_name) || sort_name.contains('.') {
        return Ok(sort_name.to_owned());
    }
    let suffix = format!(".{sort_name}");
    let matches: Vec<&String> = ir
        .object_model
        .entities
        .keys()
        .filter(|k| k.ends_with(&suffix))
        .collect();
    match matches.as_slice() {
        [only] => Ok((*only).clone()),
        [] => Ok(sort_name.to_owned()),
        many => Err(IrError::usage(
            "ambiguous_entity",
            format!(
                "ambiguous entity short name `{sort_name}` matches multiple schema entities: {}",
                many.iter()
                    .map(|s| s.as_str())
                    .collect::<Vec<_>>()
                    .join(", ")
            ),
        )),
    }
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
