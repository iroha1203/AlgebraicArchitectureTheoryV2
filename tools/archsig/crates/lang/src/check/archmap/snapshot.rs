//! Observation DSL スナップショット継承・実体化・代入適用・`extends` 欠測追跡。

use super::anchor::check_fact_origin_anchor;
use super::complete::{CompleteCheckCtx, check_complete_decl, upsert_materialized_complete};
use super::{
    CheckedOrigin, MaterializedAlias, MaterializedCandidateField, MaterializedField,
    MaterializedSnapshot, MaterializedSubject, SnapshotSchemaEnv, check_observed_snapshot_origin,
    require_origin,
};
use crate::ast::archmap::{
    CandidateDecl, FieldAssign, OriginKind, OriginMode, RemoveDecl, SnapshotDecl, SnapshotItem,
    ValueExprKind,
};
use crate::check::conclusion_injection::reject_conclusion_injection;
use crate::check::schema::{
    CheckedSchemaCatalog, ResolvedType, resolve_type_ref_in_schemas, span_err,
};
use crate::check::value_type::{ValueTypeCtx, check_value_expr};
use crate::error::LangResult;
use crate::span::{SourceFile, Span};
use crate::typed::CheckedValue;
use std::collections::{BTreeMap, HashMap, HashSet};
use std::sync::Arc;

pub(super) fn subject_expected_owner(
    s: &MaterializedSubject,
    catalog: &CheckedSchemaCatalog,
) -> Option<String> {
    if catalog.expected_owner_type(&s.type_qname).is_some() {
        s.owned_by.clone()
    } else {
        Some(s.id.clone())
    }
}

pub(super) fn resolve_subject_field_type(
    subj: &MaterializedSubject,
    field: &str,
    span: Span,
    catalog: &CheckedSchemaCatalog,
    files: &[SourceFile],
) -> LangResult<ResolvedType> {
    let self_owner = format!("#subj_self_{}", subj.id);
    let parent_owner = match &subj.owned_by {
        Some(o) => format!("#subj_owner_{o}"),
        None => format!("#subj_owner_of_{}", subj.id),
    };
    catalog.resolve_member_type(
        &subj.type_qname,
        field,
        Some((&self_owner, &parent_owner)),
        span,
        files,
    )
}

pub(super) struct AssignApplyCtx<'a> {
    pub subj_id: &'a str,
    pub def_orig: &'a str,
    pub container_anchor: Option<&'a crate::ast::archmap::SourceAnchor>,
    pub snap_mode: OriginMode,
    pub snap_id: &'a str,
    pub origins: &'a BTreeMap<String, CheckedOrigin>,
    pub subjects: &'a mut BTreeMap<String, Arc<MaterializedSubject>>,
    pub candidates: &'a mut Vec<MaterializedCandidateField>,
    pub updated_map_fields: &'a mut HashSet<(String, String)>,
    pub local_protected_fields:
        &'a mut HashMap<(String, String), (CheckedValue, String, OriginKind)>,
    pub anchored_origins: &'a mut HashSet<String>,
    pub vctx: &'a ValueTypeCtx<'a>,
    pub catalog: &'a CheckedSchemaCatalog,
    pub files: &'a [SourceFile],
}

pub(super) fn apply_assigns(
    assigns: &[FieldAssign],
    ctx: &mut AssignApplyCtx<'_>,
) -> LangResult<()> {
    let mut seen_fields: HashSet<&str> = HashSet::with_capacity(assigns.len());
    for a in assigns {
        if !seen_fields.insert(a.field.as_str()) {
            return Err(span_err(
                ctx.files,
                a.span,
                "duplicate_field_assignment",
                format!(
                    "duplicate assignment to `{}.{}` within the same block in snapshot `{}`",
                    ctx.subj_id, a.field, ctx.snap_id
                ),
            ));
        }
        let orig_id = a.by_origin.as_deref().unwrap_or(ctx.def_orig);
        let orig = require_origin(orig_id, ctx.origins, a.span, ctx.files)?;
        check_observed_snapshot_origin(ctx.snap_mode, orig, a.span, ctx.files)?;
        let field_uses_container_anchor =
            a.by_origin.as_deref().is_none_or(|id| id == ctx.def_orig);
        let eff_anchor = a
            .anchor
            .clone()
            .or_else(|| {
                field_uses_container_anchor
                    .then(|| ctx.container_anchor.cloned())
                    .flatten()
            })
            .or_else(|| orig.anchor.clone());
        if !matches!(a.value.kind, ValueExprKind::Missing) || a.anchor.is_some() {
            check_fact_origin_anchor(
                orig,
                eff_anchor.as_ref(),
                a.span,
                ctx.anchored_origins,
                ctx.files,
            )?;
        } else if eff_anchor.is_some() {
            ctx.anchored_origins.insert(orig.id.clone());
        }
        let Some(subj_ref) = ctx.subjects.get(ctx.subj_id) else {
            return Err(span_err(
                ctx.files,
                a.span,
                "unknown_subject",
                format!("unknown subject `{}`", ctx.subj_id),
            ));
        };
        let fty = resolve_subject_field_type(subj_ref, &a.field, a.span, ctx.catalog, ctx.files)?;
        let checked_val = check_value_expr(&a.value, &fty, ctx.vctx, ctx.files)?;

        // 同一スナップショット内での異由来上書き防止ゲート（#8567 / #8579 整合）。
        let slot_key = (ctx.subj_id.to_owned(), a.field.clone());
        let mut preserve_protected_origin = false;
        if orig.kind == OriginKind::LlmCandidate
            && let Some((prev_val, prev_origin_id, prev_kind)) =
                ctx.local_protected_fields.get(&slot_key)
        {
            if checked_val.as_ref() != Some(prev_val) {
                return Err(span_err(
                    ctx.files,
                    a.span,
                    "cross_origin_overwrite_blocked",
                    format!(
                        "refusing to overwrite `{}.{}` in snapshot `{}` (already recorded by `{prev_origin_id}` [{}]) with conflicting `llm_candidate` assignment by `{orig_id}`; record it as a coexisting `candidate` declaration and run `archsig triage`",
                        ctx.subj_id,
                        a.field,
                        ctx.snap_id,
                        prev_kind.as_str(),
                    ),
                ));
            }
            // 同値 `llm_candidate` 再記録は許可するが、元の保護由来（static_analysis / human_adopted）を
            // 保護テーブルと実体化フィールドの双方で降格させない。
            preserve_protected_origin = true;
        }

        let Some(subj_arc) = ctx.subjects.get_mut(ctx.subj_id) else {
            return Err(span_err(
                ctx.files,
                a.span,
                "unknown_subject",
                format!("unknown subject `{}`", ctx.subj_id),
            ));
        };
        let subj = Arc::make_mut(subj_arc);
        if !preserve_protected_origin {
            match (&checked_val, orig.kind) {
                (Some(val), OriginKind::StaticAnalysis | OriginKind::HumanAdopted) => {
                    ctx.local_protected_fields
                        .insert(slot_key, (val.clone(), orig_id.to_owned(), orig.kind));
                }
                _ => {
                    ctx.local_protected_fields.remove(&slot_key);
                }
            }
        }
        if checked_val.is_none() {
            subj.fields.remove(&a.field);
        } else {
            if !preserve_protected_origin {
                subj.fields.insert(
                    a.field.clone(),
                    MaterializedField {
                        value: checked_val,
                        origin_id: orig_id.to_owned(),
                        anchor: eff_anchor,
                        ty: fty,
                        span: a.span,
                    },
                );
            }
            subj.missing_map_keys.remove(&a.field);
            ctx.updated_map_fields
                .insert((ctx.subj_id.to_owned(), a.field.clone()));
            // 確定更新により親スナップショットから継承された同一 (subject, field) の候補を自動解消
            ctx.candidates.retain(|c| {
                !(c.subject == ctx.subj_id && c.field == a.field && c.from_snapshot != ctx.snap_id)
            });
        }
    }
    Ok(())
}

pub(super) struct VctxBase<'a> {
    pub(crate) snapshot_id: &'a str,
    pub(crate) using_schemas: &'a [String],
    pub(crate) catalog: &'a CheckedSchemaCatalog,
    pub(crate) prev_snapshots: &'a BTreeMap<String, MaterializedSnapshot>,
    pub(crate) branch_params: &'a HashMap<String, ResolvedType>,
}

impl<'a> VctxBase<'a> {
    pub(super) fn at<'b>(
        &'b self,
        snapshot_subjects: &'b BTreeMap<String, String>,
        subject_owners: &'b BTreeMap<String, Option<String>>,
        expected_owner_subject: Option<&'b str>,
    ) -> ValueTypeCtx<'b> {
        ValueTypeCtx {
            snapshot_id: Some(self.snapshot_id),
            using_schemas: self.using_schemas,
            catalog: self.catalog,
            snapshot_subjects,
            all_snapshots: self.prev_snapshots,
            branch_params: self.branch_params,
            subject_owners,
            expected_owner_subject,
        }
    }
}

pub(super) fn populate_extends_missing_map_keys(
    subjects: &mut BTreeMap<String, Arc<MaterializedSubject>>,
    newly_added_subjects: &[(String, String, Option<String>)],
    updated_map_fields: &HashSet<(String, String)>,
    catalog: &CheckedSchemaCatalog,
) {
    if newly_added_subjects.is_empty() {
        return;
    }
    for (subj_id, subj_arc) in subjects {
        let subj_exp_owner = subject_expected_owner(subj_arc, catalog);
        let mut to_add: Vec<(String, String)> = Vec::new();
        for (fname, mf) in &subj_arc.fields {
            if updated_map_fields.contains(&(subj_id.clone(), fname.clone())) {
                continue;
            }
            if let ResolvedType::Map(k, _) = &mf.ty {
                match k.as_ref() {
                    ResolvedType::Ref(kq) => {
                        for (new_id, new_ty, _) in newly_added_subjects {
                            if new_ty == kq {
                                to_add.push((fname.clone(), new_id.clone()));
                            }
                        }
                    }
                    ResolvedType::Owned { target: kq, .. } => {
                        for (new_id, new_ty, new_owner) in newly_added_subjects {
                            if new_ty == kq && new_owner.as_deref() == subj_exp_owner.as_deref() {
                                to_add.push((fname.clone(), new_id.clone()));
                            }
                        }
                    }
                    _ => {}
                }
            }
        }
        if !to_add.is_empty() {
            let subj = Arc::make_mut(subj_arc);
            for (fname, new_id) in to_add {
                subj.missing_map_keys
                    .entry(fname)
                    .or_default()
                    .insert(new_id);
            }
        }
    }
}

type ParentSnapshotState = (
    BTreeMap<String, Arc<MaterializedSubject>>,
    Vec<MaterializedCandidateField>,
    Vec<MaterializedAlias>,
    Vec<super::MaterializedComplete>,
);

fn extend_from_parent(
    decl: &SnapshotDecl,
    snap_mode: OriginMode,
    prev_snapshots: &BTreeMap<String, MaterializedSnapshot>,
    files: &[SourceFile],
) -> LangResult<ParentSnapshotState> {
    let Some(parent_id) = &decl.extends else {
        return Ok((BTreeMap::new(), Vec::new(), Vec::new(), Vec::new()));
    };
    let parent = &prev_snapshots[parent_id];
    match (snap_mode, parent.mode) {
        (OriginMode::Observed, OriginMode::Observed)
        | (OriginMode::Proposed, OriginMode::Observed | OriginMode::Proposed)
        | (OriginMode::Specification, OriginMode::Specification) => {}
        _ => {
            return Err(span_err(
                files,
                decl.span,
                "invalid_snapshot_extends_mode",
                format!(
                    "`{}` snapshot `{}` cannot extend `{}` snapshot `{parent_id}`",
                    snap_mode.as_str(),
                    decl.id,
                    parent.mode.as_str()
                ),
            ));
        }
    }
    // 自スナップショット参照は `CheckedValue::SelfSubjectRef` として相対保持しているため、
    // `Ref<E>` / `Owned<E, ...>` / `arrow` を持つ未変更対象も `Arc` CoW 共有を O(1) で維持できる。
    Ok((
        parent.subjects.clone(),
        parent.candidates.clone(),
        parent.aliases.clone(),
        parent.completes.clone(),
    ))
}

type StagedSubjectMaps = (BTreeMap<String, String>, BTreeMap<String, Option<String>>);

fn stage_and_validate_owners(
    decl: &SnapshotDecl,
    snap_mode: OriginMode,
    env: &SnapshotSchemaEnv<'_>,
    base_subjects: &BTreeMap<String, Arc<MaterializedSubject>>,
) -> LangResult<StagedSubjectMaps> {
    let SnapshotSchemaEnv {
        using_schemas,
        origins,
        catalog,
        files,
    } = *env;
    let mut staged_subjects = base_subjects.clone();
    let mut staged_types: BTreeMap<String, String> = staged_subjects
        .iter()
        .map(|(id, s)| (id.clone(), s.type_qname.clone()))
        .collect();
    let mut staged_owners: BTreeMap<String, Option<String>> = staged_subjects
        .iter()
        .map(|(id, s)| (id.clone(), s.owned_by.clone()))
        .collect();
    for item in &decl.items {
        match item {
            SnapshotItem::Subject(subj) => {
                reject_conclusion_injection(&subj.id, "subject", subj.span, files)?;
                if staged_subjects.contains_key(&subj.id) {
                    return Err(span_err(
                        files,
                        subj.span,
                        "duplicate_subject",
                        format!("duplicate subject `{}` in snapshot `{}`", subj.id, decl.id),
                    ));
                }
                let eff_origin_id = subj.by_origin.as_deref().unwrap_or(&decl.by_origin);
                let eff_origin = require_origin(eff_origin_id, origins, subj.span, files)?;
                check_observed_snapshot_origin(snap_mode, eff_origin, subj.span, files)?;
                let type_q = resolve_type_ref_in_schemas(&subj.ty, using_schemas, catalog, files)?;
                let is_arrow = catalog.arrows.contains_key(&type_q);
                if !is_arrow && !catalog.entities.contains_key(&type_q) {
                    return Err(span_err(
                        files,
                        subj.span,
                        "invalid_subject_type",
                        format!(
                            "subject `{}` must have `entity` or `arrow` type, not `{type_q}`",
                            subj.id
                        ),
                    ));
                }
                let mat_s = MaterializedSubject {
                    id: subj.id.clone(),
                    type_qname: type_q.clone(),
                    is_arrow,
                    owned_by: subj.owned_by.clone(),
                    origin_id: eff_origin_id.to_owned(),
                    anchor: subj.anchor.clone().or_else(|| eff_origin.anchor.clone()),
                    fields: BTreeMap::new(),
                    missing_map_keys: BTreeMap::new(),
                    span: subj.span,
                };
                staged_subjects.insert(subj.id.clone(), Arc::new(mat_s));
                staged_types.insert(subj.id.clone(), type_q);
                staged_owners.insert(subj.id.clone(), subj.owned_by.clone());
            }
            SnapshotItem::Remove(RemoveDecl::Subject { subject, span }) => {
                if staged_subjects.remove(subject).is_none() {
                    return Err(span_err(
                        files,
                        *span,
                        "unknown_subject",
                        format!("cannot remove unknown subject `{subject}`"),
                    ));
                }
                staged_types.remove(subject);
                staged_owners.remove(subject);
            }
            _ => {}
        }
    }

    for s in staged_subjects.values() {
        let expected_owner_ty = catalog.expected_owner_type(&s.type_qname);
        match (expected_owner_ty, &s.owned_by) {
            (Some(exp_ty), Some(owner_id)) => {
                let Some(actual_ty) = staged_types.get(owner_id) else {
                    return Err(span_err(
                        files,
                        s.span,
                        "unknown_owner_subject",
                        format!(
                            "owner subject `{owner_id}` not found in snapshot `{}`",
                            decl.id
                        ),
                    ));
                };
                if actual_ty != exp_ty {
                    return Err(span_err(
                        files,
                        s.span,
                        "owner_type_mismatch",
                        format!(
                            "owner `{owner_id}` of `{}` has type `{actual_ty}`, expected `{exp_ty}`",
                            s.id
                        ),
                    ));
                }
            }
            (Some(exp_ty), None) => {
                return Err(span_err(
                    files,
                    s.span,
                    "missing_owner",
                    format!(
                        "subject `{}` of type `{}` must specify `owned by <{exp_ty}>`",
                        s.id, s.type_qname
                    ),
                ));
            }
            (None, Some(_)) => {
                return Err(span_err(
                    files,
                    s.span,
                    "unexpected_owner",
                    format!("root entity subject `{}` cannot have `owned by`", s.id),
                ));
            }
            (None, None) => {}
        }
    }
    Ok((staged_types, staged_owners))
}

pub(super) fn materialize_snapshot(
    decl: &SnapshotDecl,
    env: &SnapshotSchemaEnv<'_>,
    prev_snapshots: &BTreeMap<String, MaterializedSnapshot>,
    anchored_origins: &mut HashSet<String>,
) -> LangResult<MaterializedSnapshot> {
    let SnapshotSchemaEnv {
        using_schemas,
        origins,
        catalog,
        files,
    } = *env;
    let snap_origin = require_origin(&decl.by_origin, origins, decl.span, files)?;
    let snap_mode = snap_origin.mode;

    let (mut subjects, mut candidates, mut aliases, mut completes) =
        extend_from_parent(decl, snap_mode, prev_snapshots, files)?;

    let mut newly_added_subjects: Vec<(String, String, Option<String>)> = Vec::new();
    let mut updated_map_fields: HashSet<(String, String)> = HashSet::new();
    let mut local_protected_fields: HashMap<(String, String), (CheckedValue, String, OriginKind)> =
        HashMap::new();
    let mut local_cand_keys: HashSet<(String, String, String)> = HashSet::new();
    let mut local_alias_keys: HashSet<(String, String, String)> = HashSet::new();

    // パス 1: subject 宣言・削除の型/所有者検証とスナップショット内スコープ構築
    let (staged_types, staged_owners) = stage_and_validate_owners(decl, snap_mode, env, &subjects)?;

    let empty_branch_params = HashMap::new();
    let vbase = VctxBase {
        snapshot_id: &decl.id,
        using_schemas,
        catalog,
        prev_snapshots,
        branch_params: &empty_branch_params,
    };
    let mut live_types: BTreeMap<String, String> = subjects
        .iter()
        .map(|(id, s)| (id.clone(), s.type_qname.clone()))
        .collect();
    let mut live_owners: BTreeMap<String, Option<String>> = subjects
        .iter()
        .map(|(id, s)| (id.clone(), s.owned_by.clone()))
        .collect();
    for (id, ty) in &staged_types {
        live_types.entry(id.clone()).or_insert_with(|| ty.clone());
    }
    for (id, owner) in &staged_owners {
        live_owners
            .entry(id.clone())
            .or_insert_with(|| owner.clone());
    }

    // パス 2: 宣言順で subject / update / remove / candidate を適用・検証する
    for item in &decl.items {
        match item {
            SnapshotItem::Subject(subj) => {
                let def_orig = subj.by_origin.as_deref().unwrap_or(&decl.by_origin);
                let orig = require_origin(def_orig, origins, subj.span, files)?;
                let subj_eff_anc = subj.anchor.clone().or_else(|| orig.anchor.clone());
                let type_q = resolve_type_ref_in_schemas(&subj.ty, using_schemas, catalog, files)?;
                let is_arrow = catalog.arrows.contains_key(&type_q);
                let mat_s = MaterializedSubject {
                    id: subj.id.clone(),
                    type_qname: type_q.clone(),
                    is_arrow,
                    owned_by: subj.owned_by.clone(),
                    origin_id: def_orig.to_owned(),
                    anchor: subj_eff_anc.clone(),
                    fields: BTreeMap::new(),
                    missing_map_keys: BTreeMap::new(),
                    span: subj.span,
                };
                let exp_owner = subject_expected_owner(&mat_s, catalog);
                subjects.insert(subj.id.clone(), Arc::new(mat_s));
                live_types.insert(subj.id.clone(), type_q.clone());
                live_owners.insert(subj.id.clone(), subj.owned_by.clone());
                newly_added_subjects.push((subj.id.clone(), type_q, subj.owned_by.clone()));
                let vctx = vbase.at(&live_types, &live_owners, exp_owner.as_deref());
                let mut actx = AssignApplyCtx {
                    subj_id: &subj.id,
                    def_orig,
                    container_anchor: subj.anchor.as_ref(),
                    snap_mode,
                    snap_id: &decl.id,
                    origins,
                    subjects: &mut subjects,
                    candidates: &mut candidates,
                    updated_map_fields: &mut updated_map_fields,
                    local_protected_fields: &mut local_protected_fields,
                    anchored_origins,
                    vctx: &vctx,
                    catalog,
                    files,
                };
                apply_assigns(&subj.assigns, &mut actx)?;
                if let Some(ms) = subjects.get(&subj.id) {
                    let eff_subj_anchor = ms.anchor.as_ref().or_else(|| {
                        ms.fields.values().find_map(|f| {
                            (f.origin_id == orig.id)
                                .then_some(f.anchor.as_ref())
                                .flatten()
                        })
                    });
                    check_fact_origin_anchor(
                        orig,
                        eff_subj_anchor,
                        subj.span,
                        anchored_origins,
                        files,
                    )?;
                }
            }
            SnapshotItem::Update(upd) => {
                let Some(existing_s) = subjects.get(&upd.subject) else {
                    return Err(span_err(
                        files,
                        upd.span,
                        "unknown_subject",
                        format!("`update` references unknown subject `{}`", upd.subject),
                    ));
                };
                let exp_owner = subject_expected_owner(existing_s, catalog);
                let def_orig = upd.by_origin.as_deref().unwrap_or(&decl.by_origin);
                let orig = require_origin(def_orig, origins, upd.span, files)?;
                check_observed_snapshot_origin(snap_mode, orig, upd.span, files)?;
                let upd_eff_anc = upd.anchor.as_ref().or(orig.anchor.as_ref());
                if upd.assigns.is_empty() {
                    check_fact_origin_anchor(orig, upd_eff_anc, upd.span, anchored_origins, files)?;
                }
                let vctx = vbase.at(&live_types, &live_owners, exp_owner.as_deref());
                let mut actx = AssignApplyCtx {
                    subj_id: &upd.subject,
                    def_orig,
                    container_anchor: upd.anchor.as_ref(),
                    snap_mode,
                    snap_id: &decl.id,
                    origins,
                    subjects: &mut subjects,
                    candidates: &mut candidates,
                    updated_map_fields: &mut updated_map_fields,
                    local_protected_fields: &mut local_protected_fields,
                    anchored_origins,
                    vctx: &vctx,
                    catalog,
                    files,
                };
                apply_assigns(&upd.assigns, &mut actx)?;
            }
            SnapshotItem::Remove(rem) => match rem {
                RemoveDecl::Subject { subject, span } => {
                    if subjects.remove(subject).is_none() {
                        return Err(span_err(
                            files,
                            *span,
                            "unknown_subject",
                            format!("cannot remove unknown subject `{subject}`"),
                        ));
                    }
                    live_types.remove(subject);
                    live_owners.remove(subject);
                    newly_added_subjects.retain(|(id, _, _)| id != subject);
                    local_protected_fields.retain(|(sid, _), _| sid != subject);
                    for s_arc in subjects.values_mut() {
                        if s_arc.missing_map_keys.values().any(|m| m.contains(subject)) {
                            for missing in Arc::make_mut(s_arc).missing_map_keys.values_mut() {
                                missing.remove(subject);
                            }
                        }
                    }
                    candidates.retain(|c| &c.subject != subject);
                    aliases.retain(|a| &a.lhs != subject && &a.rhs != subject);
                }
                RemoveDecl::Field {
                    subject,
                    field,
                    span,
                } => {
                    let Some(s_arc) = subjects.get_mut(subject) else {
                        return Err(span_err(
                            files,
                            *span,
                            "unknown_subject",
                            format!("unknown subject `{subject}` in `remove`"),
                        ));
                    };
                    let _ = resolve_subject_field_type(s_arc, field, *span, catalog, files)?;
                    Arc::make_mut(s_arc).fields.remove(field);
                    local_protected_fields.remove(&(subject.clone(), field.clone()));
                }
                RemoveDecl::CandidateField {
                    subject,
                    field,
                    by_origin,
                    ..
                } => {
                    candidates.retain(|c| {
                        !(&c.subject == subject
                            && &c.field == field
                            && by_origin.as_ref().is_none_or(|o| &c.origin_id == o))
                    });
                }
                RemoveDecl::CandidateAlias {
                    lhs,
                    rhs,
                    by_origin,
                    ..
                } => {
                    aliases.retain(|a| {
                        let same_pair =
                            (&a.lhs == lhs && &a.rhs == rhs) || (&a.lhs == rhs && &a.rhs == lhs);
                        !(same_pair && by_origin.as_ref().is_none_or(|o| &a.origin_id == o))
                    });
                }
                RemoveDecl::Complete {
                    ty,
                    filter_field,
                    filter_subject,
                    ..
                } => {
                    let tq = resolve_type_ref_in_schemas(ty, using_schemas, catalog, files)?;
                    let filt = match (filter_field, filter_subject) {
                        (Some(f), Some(s)) => Some((f.clone(), s.clone())),
                        _ => None,
                    };
                    completes.retain(|c| !(c.type_qname == tq && c.filter == filt));
                }
            },
            SnapshotItem::Complete(comp) => {
                let mut cctx = CompleteCheckCtx {
                    snap_id: &decl.id,
                    snap_mode,
                    using_schemas,
                    origins,
                    catalog,
                    live_types: &live_types,
                    anchored_origins,
                    files,
                };
                let mc = check_complete_decl(comp, &mut cctx)?;
                upsert_materialized_complete(&mut completes, mc);
            }
            SnapshotItem::Candidate(cand) => match cand {
                CandidateDecl::Field {
                    subject,
                    field,
                    value,
                    by_origin,
                    anchor,
                    span,
                } => {
                    let orig = require_origin(by_origin, origins, *span, files)?;
                    let eff_anc = anchor.clone().or_else(|| orig.anchor.clone());
                    check_fact_origin_anchor(
                        orig,
                        eff_anc.as_ref(),
                        *span,
                        anchored_origins,
                        files,
                    )?;
                    let Some(s) = subjects.get(subject) else {
                        return Err(span_err(
                            files,
                            *span,
                            "unknown_subject",
                            format!("candidate references unknown subject `{subject}`"),
                        ));
                    };
                    let fty = resolve_subject_field_type(s, field, *span, catalog, files)?;
                    let exp_owner = subject_expected_owner(s, catalog);
                    let cand_vctx = vbase.at(&live_types, &live_owners, exp_owner.as_deref());
                    let checked_val = check_value_expr(value, &fty, &cand_vctx, files)?;
                    let key = (subject.clone(), field.clone(), by_origin.clone());
                    if !local_cand_keys.insert(key) {
                        return Err(span_err(
                            files,
                            *span,
                            "duplicate_candidate",
                            format!("duplicate candidate for `{subject}.{field}` by `{by_origin}`"),
                        ));
                    }
                    candidates.retain(|c| {
                        !(&c.subject == subject && &c.field == field && &c.origin_id == by_origin)
                    });
                    candidates.push(MaterializedCandidateField {
                        subject: subject.clone(),
                        field: field.clone(),
                        value: checked_val,
                        origin_id: by_origin.clone(),
                        anchor: eff_anc,
                        from_snapshot: decl.id.clone(),
                        span: *span,
                    });
                }
                CandidateDecl::Alias {
                    lhs,
                    rhs,
                    by_origin,
                    anchor,
                    span,
                } => {
                    let orig = require_origin(by_origin, origins, *span, files)?;
                    let eff_anc = anchor.clone().or_else(|| orig.anchor.clone());
                    check_fact_origin_anchor(
                        orig,
                        eff_anc.as_ref(),
                        *span,
                        anchored_origins,
                        files,
                    )?;
                    let (a, b) = if lhs <= rhs {
                        (lhs.clone(), rhs.clone())
                    } else {
                        (rhs.clone(), lhs.clone())
                    };
                    if !local_alias_keys.insert((a.clone(), b.clone(), by_origin.clone())) {
                        return Err(span_err(
                            files,
                            *span,
                            "duplicate_candidate",
                            format!("duplicate alias candidate `{lhs} == {rhs}` by `{by_origin}`"),
                        ));
                    }
                    aliases.retain(|x| {
                        let (xa, xb) = if x.lhs <= x.rhs {
                            (&x.lhs, &x.rhs)
                        } else {
                            (&x.rhs, &x.lhs)
                        };
                        !(xa == &a && xb == &b && &x.origin_id == by_origin)
                    });
                    aliases.push(MaterializedAlias {
                        lhs: lhs.clone(),
                        rhs: rhs.clone(),
                        origin_id: by_origin.clone(),
                        anchor: eff_anc,
                        from_snapshot: decl.id.clone(),
                        span: *span,
                    });
                }
            },
        }
    }

    // `extends` で新規 subject が追加された場合、継承された Map<Ref<E>/Owned<E, owner>, V> の未更新キーを missing 追跡
    if decl.extends.is_some() && !newly_added_subjects.is_empty() {
        populate_extends_missing_map_keys(
            &mut subjects,
            &newly_added_subjects,
            &updated_map_fields,
            catalog,
        );
    }

    Ok(MaterializedSnapshot {
        id: decl.id.clone(),
        mode: snap_mode,
        extends: decl.extends.clone(),
        by_origin: decl.by_origin.clone(),
        using_schemas: using_schemas.to_vec(),
        subjects,
        candidates,
        aliases,
        completes,
        span: decl.span,
    })
}

#[cfg(test)]
mod tests {
    use crate::typed::CheckedValue;
    use num_bigint::BigInt;
    use std::sync::Arc;

    #[test]
    fn resolve_self_snap_resorts_mixed_set_and_map() {
        let s_self = CheckedValue::SelfSubjectRef("x".to_owned());
        let s_mid = CheckedValue::SubjectRef {
            snapshot: "v_m".to_owned(),
            subject: "y".to_owned(),
        };
        let set = CheckedValue::Set(vec![s_mid.clone(), s_self.clone()]);
        let resolved_z = set.resolve_self_snap("v_z").into_owned();
        let expected_z = CheckedValue::SubjectRef {
            snapshot: "v_z".to_owned(),
            subject: "x".to_owned(),
        };
        assert_eq!(
            resolved_z,
            CheckedValue::Set(vec![s_mid.clone(), expected_z])
        );

        let resolved_a = set.resolve_self_snap("v_a").into_owned();
        let expected_a = CheckedValue::SubjectRef {
            snapshot: "v_a".to_owned(),
            subject: "x".to_owned(),
        };
        assert_eq!(
            resolved_a,
            CheckedValue::Set(vec![expected_a.clone(), s_mid.clone()])
        );

        let map = CheckedValue::Map(vec![
            (s_mid.clone(), CheckedValue::Int(BigInt::from(2))),
            (s_self, CheckedValue::Int(BigInt::from(1))),
        ]);
        let resolved_map_a = map.resolve_self_snap("v_a").into_owned();
        assert_eq!(
            resolved_map_a,
            CheckedValue::Map(vec![
                (expected_a, CheckedValue::Int(BigInt::from(1))),
                (s_mid, CheckedValue::Int(BigInt::from(2))),
            ])
        );
    }

    #[test]
    fn bare_ident_subject_ref_uses_self_ref_cow_while_branch_param_stays_ident() {
        let schema_src = r#"
schema S version 1 {
  entity Node "n" { v: Z "v"; }
  arrow Edge owned by n: Node "e" { from: Node; to: Node; }
}
"#;
        let law_src = "law L using S {}\n";
        let map_src = r#"
archmap M using S {
  origin o observed via static_analysis @ "a.rs:1";
  snapshot s1 by o {
    subject n1: Node { v = 1; }
    subject n2: Node { v = 2; }
    subject e1: Edge owned by n1 { from = n1; to = n2; }
  }
  snapshot s2 extends s1 by o {}
  interpretation it on s1 {
    branch b(p: Ref<Node>) by o {
      e1.from = p;
    }
  }
}
"#;
        let bundle = crate::test_support::check_inline(schema_src, law_src, map_src);

        // `arrow Edge` with bare self-snapshot refs keeps Arc CoW across `snapshot extends`
        assert!(Arc::ptr_eq(
            &bundle.archmap.snapshots["s1"].subjects["e1"],
            &bundle.archmap.snapshots["s2"].subjects["e1"],
        ));
        let s1_from = bundle.archmap.snapshots["s1"].subjects["e1"].fields["from"]
            .value
            .as_ref()
            .unwrap();
        assert_eq!(s1_from, &CheckedValue::SelfSubjectRef("n1".to_owned()));
        assert_eq!(
            s1_from.resolve_self_snap("s1").as_ref(),
            &CheckedValue::SubjectRef {
                snapshot: "s1".to_owned(),
                subject: "n1".to_owned(),
            }
        );
        let s2_from = bundle.archmap.snapshots["s2"].subjects["e1"].fields["from"]
            .value
            .as_ref()
            .unwrap();
        assert_eq!(
            s2_from.resolve_self_snap("s2").as_ref(),
            &CheckedValue::SubjectRef {
                snapshot: "s2".to_owned(),
                subject: "n1".to_owned(),
            }
        );
        let br_val = &bundle.archmap.interpretations["it"].branches[0].assigns[0].2;
        assert_eq!(
            br_val,
            &crate::check::archmap::CheckedBranchVal::Value(Some(CheckedValue::Ident(
                "p".to_owned()
            )))
        );
    }

    #[test]
    fn issue_8579_rejects_duplicate_field_assignment_in_subject_and_update() {
        let schema = r#"
schema S79 version 1 {
  entity Order "order" {
    discount: Z "discount";
    cap: Z "cap";
  }
}
"#;
        let law = "law L79 using S79 {}\n";
        let dup_in_subject = r#"
archmap M79 using S79 {
  origin sa observed via static_analysis @ "a.rs:1";
  origin llm observed via llm_candidate @ "a.rs:1";
  snapshot v0 by sa {
    subject o1: Order {
      discount = 300 by sa;
      discount = 200 by llm;
      cap = 250;
    }
  }
}
"#;
        let err = crate::test_support::check_inline_result(schema, law, dup_in_subject)
            .expect_err("duplicate field assignment in subject must be rejected");
        assert_eq!(err.code, "duplicate_field_assignment");
        assert!(err.message.contains("o1.discount"), "msg={}", err.message);
        assert!(err.line.is_some(), "expected line info on error: {err:?}");

        let dup_in_update = r#"
archmap M79 using S79 {
  origin sa observed via static_analysis @ "a.rs:1";
  snapshot v0 by sa {
    subject o1: Order {
      discount = 300;
      cap = 250;
    }
    update o1 by sa {
      discount = 250;
      discount = 200;
    }
  }
}
"#;
        let err_upd = crate::test_support::check_inline_result(schema, law, dup_in_update)
            .expect_err("duplicate field assignment in update must be rejected");
        assert_eq!(err_upd.code, "duplicate_field_assignment");
        assert!(
            err_upd.message.contains("o1.discount"),
            "msg={}",
            err_upd.message
        );
    }

    #[test]
    fn issue_8579_same_snapshot_cross_origin_overwrite_guard_and_allowed_evolutions() {
        let schema = r#"
schema S79 version 1 {
  entity Order "order" {
    discount: Z "discount";
    cap: Z "cap";
  }
}
"#;
        let law = "law L79 using S79 {}\n";

        // 1. Same snapshot: static_analysis -> conflicting llm_candidate update is rejected.
        let blocked_sa = r#"
archmap M79 using S79 {
  origin sa observed via static_analysis @ "a.rs:1";
  origin llm observed via llm_candidate @ "a.rs:1";
  snapshot v0 by sa {
    subject o1: Order {
      discount = 300;
      cap = 250;
    }
    update o1 by llm {
      discount = 200;
    }
  }
}
"#;
        let err = crate::test_support::check_inline_result(schema, law, blocked_sa)
            .expect_err("conflicting llm_candidate update over static_analysis must fail");
        assert_eq!(err.code, "cross_origin_overwrite_blocked");
        assert!(
            err.message.contains("candidate") && err.message.contains("triage"),
            "msg={}",
            err.message
        );

        // 2. Same snapshot: human_adopted -> conflicting llm_candidate update is also rejected.
        let blocked_human = r#"
archmap M79 using S79 {
  origin hu observed via human_adopted @ "a.rs:1";
  origin llm observed via llm_candidate @ "a.rs:1";
  snapshot v0 by hu {
    subject o1: Order {
      discount = 300;
      cap = 250;
    }
    update o1 by llm {
      discount = 180;
    }
  }
}
"#;
        let err_h = crate::test_support::check_inline_result(schema, law, blocked_human)
            .expect_err("conflicting llm_candidate update over human_adopted must fail");
        assert_eq!(err_h.code, "cross_origin_overwrite_blocked");

        // 3. Same snapshot: same-value llm_candidate update is allowed, and keeps protection against subsequent conflict.
        let same_then_conflict = r#"
archmap M79 using S79 {
  origin sa observed via static_analysis @ "a.rs:1";
  origin llm1 observed via llm_candidate @ "a.rs:1";
  origin llm2 observed via llm_candidate @ "a.rs:1";
  snapshot v0 by sa {
    subject o1: Order {
      discount = 300;
      cap = 250;
    }
    update o1 by llm1 {
      discount = 300;
    }
    update o1 by llm2 {
      discount = 150;
    }
  }
}
"#;
        let err_chain = crate::test_support::check_inline_result(schema, law, same_then_conflict)
            .expect_err("same-value llm_candidate must not downgrade static_analysis protection");
        assert_eq!(err_chain.code, "cross_origin_overwrite_blocked");

        // 4. Negative cases that MUST be accepted:
        //    - extends + update across snapshots by llm_candidate
        //    - coexisting `candidate` declaration in same snapshot
        //    - same-snapshot promotion by `human_adopted`
        let allowed = r#"
archmap M79 using S79 {
  origin sa observed via static_analysis @ "a.rs:1";
  origin hu observed via human_adopted @ "a.rs:1";
  origin llm observed via llm_candidate @ "a.rs:1";
  snapshot v0 by sa {
    subject o1: Order {
      discount = 300;
      cap = 250;
    }
    candidate o1.discount = 200 by llm;
    update o1 by hu {
      cap = 300;
    }
  }
  snapshot v1 extends v0 by sa {
    update o1 by llm {
      discount = 200;
    }
  }
}
"#;
        crate::test_support::check_inline_result(schema, law, allowed)
            .expect("extends update, candidate coexistence, and human_adopted update must succeed");
    }
}
