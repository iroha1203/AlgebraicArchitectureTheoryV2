//! Observation DSL（`*.archmap`）静的検査・スナップショット継承展開（`inputs.md §3`）。

use crate::ast::archmap::{
    ArchMapFile, ArchMapItem, CandidateDecl, OriginKind, OriginMode, RemoveDecl, SnapshotDecl,
    SnapshotItem, SourceAnchor, ValueExpr,
};
use crate::check::archmap_anchor::{check_fact_origin_anchor, verify_origin_anchor_coverage};
use crate::check::archmap_branch::{
    ArchMapSharedCtx, AssignApplyCtx, apply_assigns, check_interpretation, check_trace,
    compute_default_snapshot, resolve_subject_field_type, subject_expected_owner,
    transport_self_snap_ref,
};
use crate::check::conclusion_injection::reject_conclusion_injection;
use crate::check::schema::{
    CheckedSchemaCatalog, ResolvedType, resolve_type_ref_in_schemas, span_err,
};
use crate::check::value_type::{ValueTypeCtx, check_value_expr};
use crate::error::{LangError, LangResult};
use crate::span::{SourceFile, Span};
use crate::typed::TypedExpr;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CheckedOrigin {
    pub id: String,
    pub mode: OriginMode,
    pub kind: OriginKind,
    pub anchor: Option<SourceAnchor>,
    pub note: Option<String>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MaterializedField {
    pub value: ValueExpr,
    pub origin_id: String,
    pub anchor: Option<SourceAnchor>,
    pub ty: ResolvedType,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MaterializedSubject {
    pub id: String,
    pub type_qname: String,
    pub is_arrow: bool,
    pub owned_by: Option<String>,
    pub origin_id: String,
    pub anchor: Option<SourceAnchor>,
    pub fields: BTreeMap<String, MaterializedField>,
    pub missing_map_keys: BTreeMap<String, BTreeSet<String>>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MaterializedCandidateField {
    pub subject: String,
    pub field: String,
    pub value: ValueExpr,
    pub origin_id: String,
    pub anchor: Option<SourceAnchor>,
    pub from_snapshot: String,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MaterializedAlias {
    pub lhs: String,
    pub rhs: String,
    pub origin_id: String,
    pub anchor: Option<SourceAnchor>,
    pub from_snapshot: String,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MaterializedSnapshot {
    pub id: String,
    pub mode: OriginMode,
    pub extends: Option<String>,
    pub by_origin: String,
    pub using_schemas: Vec<String>,
    pub subjects: BTreeMap<String, MaterializedSubject>,
    pub candidates: Vec<MaterializedCandidateField>,
    pub aliases: Vec<MaterializedAlias>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CheckedBranchVal {
    Value(ValueExpr),
    Expr(TypedExpr),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CheckedBranch {
    pub id: String,
    pub params: Vec<(String, ResolvedType)>,
    pub where_expr: Option<TypedExpr>,
    pub by_origin: String,
    pub anchor: Option<SourceAnchor>,
    pub assigns: Vec<(String, String, CheckedBranchVal, Option<SourceAnchor>, Span)>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CheckedInterpretation {
    pub id: String,
    pub on_snapshot: String,
    pub using_schemas: Vec<String>,
    pub branches: Vec<CheckedBranch>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CheckedTrace {
    pub id: String,
    pub on_types: Vec<String>,
    pub subject: Option<String>,
    pub observing: ResolvedType,
    pub by_origin: String,
    pub anchor: Option<SourceAnchor>,
    pub using_schemas: Vec<String>,
    pub entries: Vec<crate::ast::archmap::TraceEntry>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum DefaultSnapshotResolution {
    Unique(String),
    Ambiguous(Vec<String>),
    None,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CheckedArchMap {
    pub origins: BTreeMap<String, CheckedOrigin>,
    pub snapshots: BTreeMap<String, MaterializedSnapshot>,
    pub snapshot_topo: Vec<String>,
    pub default_snapshot: DefaultSnapshotResolution,
    pub interpretations: BTreeMap<String, CheckedInterpretation>,
    pub traces: BTreeMap<String, CheckedTrace>,
}

impl CheckedArchMap {
    /// `--snapshot` 省略時の既定スナップショット解決（分岐 DAG 時は exit `64`）。
    pub fn resolve_snapshot_id(&self, explicit: Option<&str>) -> LangResult<&str> {
        if let Some(id) = explicit {
            return self
                .snapshots
                .get(id)
                .map(|s| s.id.as_str())
                .ok_or_else(|| {
                    LangError::invalid("unknown_snapshot", format!("unknown snapshot `{id}`"))
                });
        }
        match &self.default_snapshot {
            DefaultSnapshotResolution::Unique(id) => Ok(id.as_str()),
            DefaultSnapshotResolution::Ambiguous(maximals) => Err(LangError::usage(
                "ambiguous_default_snapshot",
                format!(
                    "multiple maximal snapshots exist in branching DAG ({}); pass `--snapshot` or set `default_snapshot`",
                    maximals.join(", ")
                ),
            )),
            DefaultSnapshotResolution::None => Err(LangError::usage(
                "missing_snapshot",
                "no snapshots declared in archmap",
            )),
        }
    }
}

pub fn check_archmap_files(
    archmap_files: &[ArchMapFile],
    catalog: &CheckedSchemaCatalog,
    workspace_default_snapshot: Option<&str>,
    files: &[SourceFile],
) -> LangResult<CheckedArchMap> {
    let mut origins = BTreeMap::new();
    let mut raw_snaps: BTreeMap<String, (&SnapshotDecl, Vec<String>)> = BTreeMap::new();
    let mut raw_interps = Vec::new();
    let mut raw_traces = Vec::new();

    for af in archmap_files {
        for m in &af.modules {
            reject_conclusion_injection(&m.name, "archmap", m.span, files)?;
            for s in &m.using_schemas {
                if !catalog.schemas.contains_key(s) {
                    return Err(span_err(
                        files,
                        m.span,
                        "unknown_schema",
                        format!("archmap `{}` references unknown schema `{s}`", m.name),
                    ));
                }
            }
            for item in &m.items {
                match item {
                    ArchMapItem::Origin(o) => {
                        check_origin_decl(o, &mut origins, files)?;
                    }
                    ArchMapItem::Snapshot(s) => {
                        reject_conclusion_injection(&s.id, "snapshot", s.span, files)?;
                        if raw_snaps.contains_key(&s.id) {
                            return Err(span_err(
                                files,
                                s.span,
                                "duplicate_snapshot",
                                format!("duplicate snapshot `{}` across workspace", s.id),
                            ));
                        }
                        raw_snaps.insert(s.id.clone(), (s, m.using_schemas.clone()));
                    }
                    ArchMapItem::Interpretation(it) => {
                        reject_conclusion_injection(&it.id, "interpretation", it.span, files)?;
                        raw_interps.push((it, m.using_schemas.clone()));
                    }
                    ArchMapItem::Trace(tr) => {
                        reject_conclusion_injection(&tr.id, "trace", tr.span, files)?;
                        raw_traces.push((tr, m.using_schemas.clone()));
                    }
                }
            }
        }
    }

    let snapshot_topo = check_snapshot_dag(&raw_snaps, files)?;
    let mut all_snapshot_subjects: HashMap<(String, String), String> = HashMap::new();
    let mut all_snapshot_owners: HashMap<(String, String), Option<String>> = HashMap::new();
    let mut snapshots = BTreeMap::new();

    let mut cross_refs = SnapshotCrossRefs {
        subjects: &mut all_snapshot_subjects,
        owners: &mut all_snapshot_owners,
    };
    let mut anchored_origins: HashSet<String> = HashSet::new();

    let env = SnapshotSchemaEnv {
        using_schemas: &[],
        origins: &origins,
        catalog,
        files,
    };
    for snap_id in &snapshot_topo {
        let (decl, using_schemas) = &raw_snaps[snap_id];
        let snap_env = SnapshotSchemaEnv {
            using_schemas,
            ..env
        };
        let mat = materialize_snapshot(
            decl,
            &snap_env,
            &snapshots,
            &mut cross_refs,
            &mut anchored_origins,
        )?;
        snapshots.insert(snap_id.clone(), mat);
    }

    let default_snapshot =
        compute_default_snapshot(&snapshots, &raw_snaps, workspace_default_snapshot, files)?;

    let mut shared_ctx = ArchMapSharedCtx {
        origins: &origins,
        snapshots: &snapshots,
        all_snapshot_subjects: &all_snapshot_subjects,
        all_snapshot_owners: &all_snapshot_owners,
        catalog,
        anchored_origins: &mut anchored_origins,
        files,
    };

    let mut interpretations = BTreeMap::new();
    for (it, using_schemas) in raw_interps {
        let checked = check_interpretation(it, &using_schemas, &mut shared_ctx)?;
        if interpretations
            .insert(checked.id.clone(), checked)
            .is_some()
        {
            return Err(span_err(
                files,
                it.span,
                "duplicate_interpretation",
                format!("duplicate interpretation `{}`", it.id),
            ));
        }
    }

    let mut traces = BTreeMap::new();
    for (tr, using_schemas) in raw_traces {
        let checked = check_trace(tr, &using_schemas, &mut shared_ctx)?;
        if traces.insert(checked.id.clone(), checked).is_some() {
            return Err(span_err(
                files,
                tr.span,
                "duplicate_trace",
                format!("duplicate trace `{}`", tr.id),
            ));
        }
    }

    verify_origin_anchor_coverage(&origins, &anchored_origins, files)?;

    Ok(CheckedArchMap {
        origins,
        snapshots,
        snapshot_topo,
        default_snapshot,
        interpretations,
        traces,
    })
}

fn check_origin_decl(
    o: &crate::ast::archmap::OriginDecl,
    origins: &mut BTreeMap<String, CheckedOrigin>,
    files: &[SourceFile],
) -> LangResult<()> {
    reject_conclusion_injection(&o.id, "origin", o.span, files)?;
    if origins.contains_key(&o.id) {
        return Err(span_err(
            files,
            o.span,
            "duplicate_origin",
            format!("duplicate origin `{}`", o.id),
        ));
    }
    origins.insert(
        o.id.clone(),
        CheckedOrigin {
            id: o.id.clone(),
            mode: o.mode,
            kind: o.kind,
            anchor: o.anchor.clone(),
            note: o.note.clone(),
            span: o.span,
        },
    );
    Ok(())
}

fn check_snapshot_dag(
    raw_snaps: &BTreeMap<String, (&SnapshotDecl, Vec<String>)>,
    files: &[SourceFile],
) -> LangResult<Vec<String>> {
    #[derive(Clone, Copy, PartialEq, Eq)]
    enum Mark {
        Visiting,
        Done,
    }
    fn visit(
        id: &str,
        raw_snaps: &BTreeMap<String, (&SnapshotDecl, Vec<String>)>,
        marks: &mut HashMap<String, Mark>,
        order: &mut Vec<String>,
        files: &[SourceFile],
    ) -> LangResult<()> {
        if let Some(&m) = marks.get(id) {
            return match m {
                Mark::Done => Ok(()),
                Mark::Visiting => Err(span_err(
                    files,
                    raw_snaps[id].0.span,
                    "cyclic_snapshot_extends",
                    format!("cyclic `extends` involving snapshot `{id}`"),
                )),
            };
        }
        marks.insert(id.to_owned(), Mark::Visiting);
        let (decl, _) = &raw_snaps[id];
        if let Some(parent) = &decl.extends {
            if !raw_snaps.contains_key(parent) {
                return Err(span_err(
                    files,
                    decl.span,
                    "unknown_snapshot",
                    format!("snapshot `{id}` extends unknown snapshot `{parent}`"),
                ));
            }
            visit(parent, raw_snaps, marks, order, files)?;
        }
        marks.insert(id.to_owned(), Mark::Done);
        order.push(id.to_owned());
        Ok(())
    }
    let mut marks = HashMap::new();
    let mut order = Vec::new();
    for id in raw_snaps.keys() {
        visit(id, raw_snaps, &mut marks, &mut order, files)?;
    }
    Ok(order)
}

pub(crate) fn require_origin<'a>(
    id: &str,
    origins: &'a BTreeMap<String, CheckedOrigin>,
    span: Span,
    files: &[SourceFile],
) -> LangResult<&'a CheckedOrigin> {
    origins.get(id).ok_or_else(|| {
        span_err(
            files,
            span,
            "unknown_origin",
            format!("unknown origin `{id}`"),
        )
    })
}

pub(super) fn check_observed_snapshot_origin(
    snap_mode: OriginMode,
    origin: &CheckedOrigin,
    span: Span,
    files: &[SourceFile],
) -> LangResult<()> {
    if snap_mode == OriginMode::Observed && origin.mode != OriginMode::Observed {
        return Err(span_err(
            files,
            span,
            "observed_snapshot_mode_violation",
            format!(
                "`observed` snapshot cannot contain definite fact from `{}` origin `{}`",
                origin.mode.as_str(),
                origin.id
            ),
        ));
    }
    Ok(())
}

struct SnapshotCrossRefs<'a> {
    subjects: &'a mut HashMap<(String, String), String>,
    owners: &'a mut HashMap<(String, String), Option<String>>,
}

#[derive(Clone, Copy)]
struct SnapshotSchemaEnv<'a> {
    using_schemas: &'a [String],
    origins: &'a BTreeMap<String, CheckedOrigin>,
    catalog: &'a CheckedSchemaCatalog,
    files: &'a [SourceFile],
}

fn materialize_snapshot(
    decl: &SnapshotDecl,
    env: &SnapshotSchemaEnv<'_>,
    prev_snapshots: &BTreeMap<String, MaterializedSnapshot>,
    cross_refs: &mut SnapshotCrossRefs<'_>,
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

    let (mut subjects, mut candidates, mut aliases) = if let Some(parent_id) = &decl.extends {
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
        let mut s = parent.subjects.clone();
        for subj in s.values_mut() {
            for fld in subj.fields.values_mut() {
                fld.value = transport_self_snap_ref(&fld.value, parent_id, &decl.id);
            }
        }
        let mut cands = parent.candidates.clone();
        for cand in &mut cands {
            cand.value = transport_self_snap_ref(&cand.value, parent_id, &decl.id);
        }
        (s, cands, parent.aliases.clone())
    } else {
        (BTreeMap::new(), Vec::new(), Vec::new())
    };

    let mut newly_added_subjects: Vec<(String, String, Option<String>)> = Vec::new();
    let mut updated_map_fields: HashSet<(String, String)> = HashSet::new();
    let mut local_cand_keys: HashSet<(String, String, String)> = HashSet::new();
    let mut local_alias_keys: HashSet<(String, String, String)> = HashSet::new();

    // パス 1: subject 宣言・削除の型/所有者検証とスナップショット内スコープ構築
    let mut staged_subjects: BTreeMap<String, MaterializedSubject> = subjects.clone();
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
                staged_subjects.insert(subj.id.clone(), mat_s);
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

    for (id, t) in &staged_types {
        cross_refs
            .subjects
            .insert((decl.id.clone(), id.clone()), t.clone());
    }
    for (id, o) in &staged_owners {
        cross_refs
            .owners
            .insert((decl.id.clone(), id.clone()), o.clone());
    }

    // 所有者検証（生存 subject のみ）
    for s in staged_subjects.values() {
        let expected_owner_ty = if s.is_arrow {
            Some(catalog.arrows[&s.type_qname].owned_by.1.as_str())
        } else {
            catalog.entities[&s.type_qname]
                .owned_by
                .as_ref()
                .map(|(_, o)| o.as_str())
        };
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

    let empty_branch_params = HashMap::new();
    let vbase = VctxBase {
        using_schemas,
        catalog,
        cross_refs,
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
                subjects.insert(subj.id.clone(), mat_s);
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
                    anchored_origins,
                    vctx: &vctx,
                    catalog,
                    files,
                };
                apply_assigns(&subj.assigns, &mut actx)?;
                if let Some(ms) = subjects.get(&subj.id) {
                    let eff_subj_anchor = ms.anchor.as_ref().or_else(|| {
                        ms.fields
                            .values()
                            .find_map(|f| (f.origin_id == orig.id).then_some(f.anchor.as_ref()).flatten())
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
                    check_fact_origin_anchor(
                        orig,
                        upd_eff_anc,
                        upd.span,
                        anchored_origins,
                        files,
                    )?;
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
                    for s in subjects.values_mut() {
                        for missing in s.missing_map_keys.values_mut() {
                            missing.remove(subject);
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
                    let Some(s) = subjects.get_mut(subject) else {
                        return Err(span_err(
                            files,
                            *span,
                            "unknown_subject",
                            format!("unknown subject `{subject}` in `remove`"),
                        ));
                    };
                    let _ = resolve_subject_field_type(s, field, *span, catalog, files)?;
                    s.fields.remove(field);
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
            },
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
                    check_value_expr(value, &fty, &cand_vctx, files)?;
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
                        value: value.as_ref().clone(),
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
        for (subj_id, subj) in &mut subjects {
            let subj_exp_owner = subject_expected_owner(subj, catalog);
            for (fname, mf) in &mut subj.fields {
                if updated_map_fields.contains(&(subj_id.clone(), fname.clone())) {
                    continue;
                }
                if let ResolvedType::Map(k, _) = &mf.ty {
                    match k.as_ref() {
                        ResolvedType::Ref(kq) => {
                            for (new_id, new_ty, _) in &newly_added_subjects {
                                if new_ty == kq {
                                    subj.missing_map_keys
                                        .entry(fname.clone())
                                        .or_default()
                                        .insert(new_id.clone());
                                }
                            }
                        }
                        ResolvedType::Owned { target: kq, .. } => {
                            for (new_id, new_ty, new_owner) in &newly_added_subjects {
                                if new_ty == kq && new_owner.as_deref() == subj_exp_owner.as_deref()
                                {
                                    subj.missing_map_keys
                                        .entry(fname.clone())
                                        .or_default()
                                        .insert(new_id.clone());
                                }
                            }
                        }
                        _ => {}
                    }
                }
            }
        }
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
        span: decl.span,
    })
}

struct VctxBase<'a> {
    using_schemas: &'a [String],
    catalog: &'a CheckedSchemaCatalog,
    cross_refs: &'a SnapshotCrossRefs<'a>,
    branch_params: &'a HashMap<String, ResolvedType>,
}

impl<'a> VctxBase<'a> {
    fn at<'b>(
        &'b self,
        snapshot_subjects: &'b BTreeMap<String, String>,
        subject_owners: &'b BTreeMap<String, Option<String>>,
        expected_owner_subject: Option<&'b str>,
    ) -> ValueTypeCtx<'b> {
        ValueTypeCtx {
            using_schemas: self.using_schemas,
            catalog: self.catalog,
            snapshot_subjects,
            all_snapshot_subjects: self.cross_refs.subjects,
            branch_params: self.branch_params,
            subject_owners,
            all_snapshot_owners: self.cross_refs.owners,
            expected_owner_subject,
        }
    }
}
