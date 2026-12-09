//! Observation DSL の `interpretation` / `trace` 検証補助。

use crate::ast::archmap::{
    BranchVal, FieldAssign, InterpretationDecl, OriginMode, SnapshotDecl, TraceDecl, ValueExpr,
    ValueExprKind,
};
use crate::check::archmap::{
    CheckedBranch, CheckedBranchVal, CheckedInterpretation, CheckedOrigin, CheckedTrace,
    DefaultSnapshotResolution, MaterializedCandidateField, MaterializedField, MaterializedSnapshot,
    MaterializedSubject, SnapshotCrossRefs, check_observed_snapshot_origin, require_origin,
};
use crate::check::archmap_anchor::check_fact_origin_anchor;
use crate::check::expr_type::{ExprCheckEnv, check_expr, rebind_owner_pairs};
use crate::check::schema::{
    CheckedSchemaCatalog, ResolvedType, resolve_type_in_schemas, resolve_type_ref_in_schemas,
    span_err,
};
use crate::check::value_type::{ValueTypeCtx, check_value_expr};
use crate::digest::format_resolved_type as fmt_ty;
use crate::error::{LangError, LangResult};
use crate::span::{SourceFile, Span};
use std::collections::{BTreeMap, HashMap, HashSet};

pub(crate) fn subject_expected_owner(
    s: &MaterializedSubject,
    catalog: &CheckedSchemaCatalog,
) -> Option<String> {
    if s.is_arrow || catalog.entities[&s.type_qname].owned_by.is_some() {
        s.owned_by.clone()
    } else {
        Some(s.id.clone())
    }
}

pub(crate) fn resolve_subject_field_type(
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
    if subj.is_arrow {
        let arr = &catalog.arrows[&subj.type_qname];
        if field == "from" || field == "to" {
            let ep = if field == "from" {
                &arr.from_entity
            } else {
                &arr.to_entity
            };
            if ep == &arr.owned_by.1 {
                return Ok(ResolvedType::Ref(ep.clone()));
            }
            return Ok(ResolvedType::Owned {
                target: ep.clone(),
                owner: parent_owner,
            });
        }
        arr.fields
            .iter()
            .find(|f| f.name == field)
            .map(|f| {
                rebind_owner_pairs(
                    &f.ty,
                    &[
                        ("self", self_owner.as_str()),
                        (arr.owned_by.0.as_str(), parent_owner.as_str()),
                    ],
                )
            })
            .ok_or_else(|| {
                span_err(
                    files,
                    span,
                    "unknown_field",
                    format!("arrow `{}` has no field `{field}`", subj.type_qname),
                )
            })
    } else {
        if field == "from" || field == "to" {
            return Err(span_err(
                files,
                span,
                "invalid_field_access",
                format!(
                    "`.{field}` endpoint field is only valid on `arrow` subjects, not `{}`",
                    subj.type_qname
                ),
            ));
        }
        let ent = &catalog.entities[&subj.type_qname];
        ent.fields
            .iter()
            .find(|f| f.name == field)
            .map(|f| {
                let mut pairs = vec![("self", self_owner.as_str())];
                if let Some((p, _)) = &ent.owned_by {
                    pairs.push((p.as_str(), parent_owner.as_str()));
                }
                rebind_owner_pairs(&f.ty, &pairs)
            })
            .ok_or_else(|| {
                span_err(
                    files,
                    span,
                    "unknown_field",
                    format!("entity `{}` has no field `{field}`", subj.type_qname),
                )
            })
    }
}

pub(crate) fn compute_default_snapshot(
    snapshots: &BTreeMap<String, MaterializedSnapshot>,
    raw_snaps: &BTreeMap<String, (&SnapshotDecl, Vec<String>)>,
    ws_default: Option<&str>,
    files: &[SourceFile],
) -> LangResult<DefaultSnapshotResolution> {
    if let Some(def) = ws_default {
        if !snapshots.contains_key(def) {
            let mut err = LangError::invalid(
                "unknown_default_snapshot",
                format!("workspace `default_snapshot {def}` does not exist in archmaps"),
            );
            if let Some(ws_f) = files.iter().find(|f| f.path.ends_with(".workspace")) {
                let offset = ws_f.text.find("default_snapshot").unwrap_or(0);
                let lc = ws_f.line_col(offset);
                err = err.with_location(ws_f.path.clone(), lc.line, lc.col);
            }
            return Err(err);
        }
        return Ok(DefaultSnapshotResolution::Unique(def.to_owned()));
    }
    if snapshots.is_empty() {
        return Ok(DefaultSnapshotResolution::None);
    }
    let mut has_children = HashSet::new();
    for (decl, _) in raw_snaps.values() {
        if let Some(p) = &decl.extends {
            has_children.insert(p.clone());
        }
    }
    let maximals: Vec<String> = snapshots
        .keys()
        .filter(|id| !has_children.contains(*id))
        .cloned()
        .collect();
    if maximals.len() == 1 {
        Ok(DefaultSnapshotResolution::Unique(
            maximals.into_iter().next().unwrap(),
        ))
    } else if maximals.is_empty() {
        Ok(DefaultSnapshotResolution::None)
    } else {
        Ok(DefaultSnapshotResolution::Ambiguous(maximals))
    }
}

pub(crate) fn transport_self_snap_ref(
    val: &ValueExpr,
    from_snap: &str,
    to_snap: &str,
) -> ValueExpr {
    let kind = match &val.kind {
        ValueExprKind::SnapRef { snapshot, subject } if snapshot == from_snap => {
            ValueExprKind::SnapRef {
                snapshot: to_snap.to_owned(),
                subject: subject.clone(),
            }
        }
        ValueExprKind::Some(inner) => {
            ValueExprKind::Some(Box::new(transport_self_snap_ref(inner, from_snap, to_snap)))
        }
        ValueExprKind::Annotated { expr, ty } => ValueExprKind::Annotated {
            expr: Box::new(transport_self_snap_ref(expr, from_snap, to_snap)),
            ty: ty.clone(),
        },
        ValueExprKind::Tuple(vs) => ValueExprKind::Tuple(
            vs.iter()
                .map(|v| transport_self_snap_ref(v, from_snap, to_snap))
                .collect(),
        ),
        ValueExprKind::List(vs) => ValueExprKind::List(
            vs.iter()
                .map(|v| transport_self_snap_ref(v, from_snap, to_snap))
                .collect(),
        ),
        ValueExprKind::Set(vs) => ValueExprKind::Set(
            vs.iter()
                .map(|v| transport_self_snap_ref(v, from_snap, to_snap))
                .collect(),
        ),
        ValueExprKind::Map(es) => ValueExprKind::Map(
            es.iter()
                .map(|(k, v)| {
                    (
                        transport_self_snap_ref(k, from_snap, to_snap),
                        transport_self_snap_ref(v, from_snap, to_snap),
                    )
                })
                .collect(),
        ),
        ValueExprKind::Ctor { path, args } => ValueExprKind::Ctor {
            path: path.clone(),
            args: args
                .iter()
                .map(|v| transport_self_snap_ref(v, from_snap, to_snap))
                .collect(),
        },
        other => other.clone(),
    };
    ValueExpr {
        kind,
        span: val.span,
    }
}

pub(crate) struct ArchMapSharedCtx<'a> {
    pub origins: &'a BTreeMap<String, CheckedOrigin>,
    pub snapshots: &'a BTreeMap<String, MaterializedSnapshot>,
    pub all_snapshot_subjects: &'a HashMap<(String, String), String>,
    pub all_snapshot_owners: &'a HashMap<(String, String), Option<String>>,
    pub catalog: &'a CheckedSchemaCatalog,
    pub anchored_origins: &'a mut HashSet<String>,
    pub files: &'a [SourceFile],
}

pub(crate) fn check_interpretation(
    it: &InterpretationDecl,
    using_schemas: &[String],
    shared: &mut ArchMapSharedCtx<'_>,
) -> LangResult<CheckedInterpretation> {
    let files = shared.files;
    let origins = shared.origins;
    let snapshots = shared.snapshots;
    let catalog = shared.catalog;
    let all_snapshot_subjects = shared.all_snapshot_subjects;
    let all_snapshot_owners = shared.all_snapshot_owners;
    let Some(snap) = snapshots.get(&it.on_snapshot) else {
        return Err(span_err(
            files,
            it.span,
            "unknown_snapshot",
            format!(
                "interpretation `{}` references unknown snapshot `{}`",
                it.id, it.on_snapshot
            ),
        ));
    };
    let snap_subject_types: BTreeMap<String, String> = snap
        .subjects
        .iter()
        .map(|(k, v)| (k.clone(), v.type_qname.clone()))
        .collect();
    let subject_owners: BTreeMap<String, Option<String>> = snap
        .subjects
        .iter()
        .map(|(k, v)| (k.clone(), v.owned_by.clone()))
        .collect();

    let mut branches = Vec::with_capacity(it.branches.len());
    let mut seen_b = HashSet::new();
    for b in &it.branches {
        crate::check::conclusion_injection::reject_conclusion_injection(
            &b.id, "branch", b.span, files,
        )?;
        if !seen_b.insert(b.id.clone()) {
            return Err(span_err(
                files,
                b.span,
                "duplicate_branch",
                format!("duplicate branch `{}` in interpretation `{}`", b.id, it.id),
            ));
        }
        let orig = require_origin(&b.by_origin, origins, b.span, files)?;
        let branch_eff_anc = b.anchor.as_ref().or(orig.anchor.as_ref()).cloned();
        if b.assigns.is_empty() {
            check_fact_origin_anchor(
                orig,
                branch_eff_anc.as_ref(),
                b.span,
                shared.anchored_origins,
                files,
            )?;
        }
        let mut params = Vec::with_capacity(b.params.len());
        let mut param_map = HashMap::new();
        let mut bound_owners = HashMap::new();
        for p in &b.params {
            let rty =
                resolve_type_in_schemas(&p.ty, using_schemas, catalog, &bound_owners, true, files)?;
            if param_map.insert(p.name.clone(), rty.clone()).is_some() {
                return Err(span_err(
                    files,
                    p.span,
                    "duplicate_parameter",
                    format!("duplicate branch parameter `{}`", p.name),
                ));
            }
            if let ResolvedType::Entity(eq) = &rty {
                bound_owners.insert(p.name.clone(), eq.clone());
            }
            params.push((p.name.clone(), rty));
        }
        let empty_views = HashMap::new();
        let empty_aliases = HashMap::new();
        let where_expr = if let Some(w) = &b.where_expr {
            let mut env = ExprCheckEnv {
                using_schemas,
                catalog,
                vars: param_map.clone(),
                bound_owners: bound_owners.clone(),
                views: &empty_views,
                view_aliases: &empty_aliases,
                allow_prime: false,
                allow_views: false,
                next_anon_owner: 0,
                depth: 0,
            };
            let w_typed = check_expr(w, Some(&ResolvedType::Bool), &mut env, files)?;
            if w_typed.ty != ResolvedType::Bool {
                return Err(span_err(
                    files,
                    w.span,
                    "type_mismatch",
                    format!(
                        "branch `where` condition must be `Bool`, found `{}`",
                        fmt_ty(&w_typed.ty)
                    ),
                ));
            }
            Some(w_typed)
        } else {
            None
        };
        let base_vctx = ValueTypeCtx {
            using_schemas,
            catalog,
            snapshot_subjects: &snap_subject_types,
            all_snapshot_subjects,
            branch_params: &param_map,
            subject_owners: &subject_owners,
            all_snapshot_owners,
            expected_owner_subject: None,
        };
        let mut assigns = Vec::with_capacity(b.assigns.len());
        for a in &b.assigns {
            let Some(subj) = snap.subjects.get(&a.subject) else {
                return Err(span_err(
                    files,
                    a.span,
                    "unknown_subject",
                    format!(
                        "branch `{}` references unknown subject `{}`",
                        b.id, a.subject
                    ),
                ));
            };
            let fty = resolve_subject_field_type(subj, &a.field, a.span, catalog, files)?;
            let exp_owner = subject_expected_owner(subj, catalog);
            let vctx = ValueTypeCtx {
                expected_owner_subject: exp_owner.as_deref(),
                ..base_vctx
            };
            let checked_val = match &a.value {
                BranchVal::Value(v) => {
                    check_value_expr(v, &fty, &vctx, files)?;
                    CheckedBranchVal::Value(v.clone())
                }
                BranchVal::Expr(e) => {
                    let mut env = ExprCheckEnv {
                        using_schemas,
                        catalog,
                        vars: param_map.clone(),
                        bound_owners: bound_owners.clone(),
                        views: &empty_views,
                        view_aliases: &empty_aliases,
                        allow_prime: false,
                        allow_views: false,
                        next_anon_owner: 0,
                        depth: 0,
                    };
                    let e_typed = check_expr(e, Some(&fty), &mut env, files)?;
                    if e_typed.ty != fty {
                        return Err(span_err(
                            files,
                            e.span,
                            "type_mismatch",
                            format!(
                                "branch assignment expects `{}`, found `{}`",
                                fmt_ty(&fty),
                                fmt_ty(&e_typed.ty)
                            ),
                        ));
                    }
                    CheckedBranchVal::Expr(e_typed)
                }
            };
            let assign_anc = a.anchor.clone().or_else(|| branch_eff_anc.clone());
            check_fact_origin_anchor(
                orig,
                assign_anc.as_ref(),
                a.span,
                shared.anchored_origins,
                files,
            )?;
            assigns.push((
                a.subject.clone(),
                a.field.clone(),
                checked_val,
                assign_anc,
                a.span,
            ));
        }
        branches.push(CheckedBranch {
            id: b.id.clone(),
            params,
            where_expr,
            by_origin: b.by_origin.clone(),
            anchor: branch_eff_anc,
            assigns,
            span: b.span,
        });
    }
    Ok(CheckedInterpretation {
        id: it.id.clone(),
        on_snapshot: it.on_snapshot.clone(),
        using_schemas: using_schemas.to_vec(),
        branches,
        span: it.span,
    })
}

pub(crate) fn check_trace(
    tr: &TraceDecl,
    using_schemas: &[String],
    shared: &mut ArchMapSharedCtx<'_>,
) -> LangResult<CheckedTrace> {
    let files = shared.files;
    let origins = shared.origins;
    let snapshots = shared.snapshots;
    let catalog = shared.catalog;
    let all_snapshot_subjects = shared.all_snapshot_subjects;
    let all_snapshot_owners = shared.all_snapshot_owners;
    let orig = require_origin(&tr.by_origin, origins, tr.span, files)?;
    let trace_eff_anc = tr.anchor.clone().or_else(|| orig.anchor.clone());
    check_fact_origin_anchor(
        orig,
        trace_eff_anc.as_ref(),
        tr.span,
        shared.anchored_origins,
        files,
    )?;
    let mut on_types = Vec::with_capacity(tr.on_types.len());
    for t in &tr.on_types {
        let q = resolve_type_ref_in_schemas(t, using_schemas, catalog, files)?;
        if !catalog.entities.contains_key(&q) && !catalog.arrows.contains_key(&q) {
            return Err(span_err(
                files,
                t.span,
                "invalid_trace_type",
                format!("trace `on` type `{q}` must be an `entity` or `arrow`"),
            ));
        }
        on_types.push(q);
    }
    if let Some(subj) = &tr.subject {
        let exists = snapshots.values().any(|s| s.subjects.contains_key(subj));
        if !exists {
            return Err(span_err(
                files,
                tr.span,
                "unknown_subject",
                format!("trace `{}` references unknown subject `{subj}`", tr.id),
            ));
        }
    }
    let empty_owners = HashMap::new();
    let obs_ty = resolve_type_in_schemas(
        &tr.observing,
        using_schemas,
        catalog,
        &empty_owners,
        false,
        files,
    )?;
    let empty_subjects = BTreeMap::new();
    let empty_params = HashMap::new();
    let empty_subj_owners = BTreeMap::new();
    let vctx = ValueTypeCtx {
        using_schemas,
        catalog,
        snapshot_subjects: &empty_subjects,
        all_snapshot_subjects,
        branch_params: &empty_params,
        subject_owners: &empty_subj_owners,
        all_snapshot_owners,
        expected_owner_subject: None,
    };
    for entry in &tr.entries {
        check_value_expr(&entry.output, &obs_ty, &vctx, files)?;
    }
    Ok(CheckedTrace {
        id: tr.id.clone(),
        on_types,
        subject: tr.subject.clone(),
        observing: obs_ty,
        by_origin: tr.by_origin.clone(),
        anchor: trace_eff_anc,
        using_schemas: using_schemas.to_vec(),
        entries: tr.entries.clone(),
        span: tr.span,
    })
}

pub(super) struct AssignApplyCtx<'a> {
    pub subj_id: &'a str,
    pub def_orig: &'a str,
    pub container_anchor: Option<&'a crate::ast::archmap::SourceAnchor>,
    pub snap_mode: OriginMode,
    pub snap_id: &'a str,
    pub origins: &'a BTreeMap<String, CheckedOrigin>,
    pub subjects: &'a mut BTreeMap<String, MaterializedSubject>,
    pub candidates: &'a mut Vec<MaterializedCandidateField>,
    pub updated_map_fields: &'a mut HashSet<(String, String)>,
    pub anchored_origins: &'a mut HashSet<String>,
    pub vctx: &'a ValueTypeCtx<'a>,
    pub catalog: &'a CheckedSchemaCatalog,
    pub files: &'a [SourceFile],
}

pub(super) fn apply_assigns(
    assigns: &[FieldAssign],
    ctx: &mut AssignApplyCtx<'_>,
) -> LangResult<()> {
    for a in assigns {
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
        check_value_expr(&a.value, &fty, ctx.vctx, ctx.files)?;

        let Some(subj) = ctx.subjects.get_mut(ctx.subj_id) else {
            return Err(span_err(
                ctx.files,
                a.span,
                "unknown_subject",
                format!("unknown subject `{}`", ctx.subj_id),
            ));
        };
        if matches!(a.value.kind, ValueExprKind::Missing) {
            subj.fields.remove(&a.field);
        } else {
            subj.fields.insert(
                a.field.clone(),
                MaterializedField {
                    value: a.value.clone(),
                    origin_id: orig_id.to_owned(),
                    anchor: eff_anchor,
                    ty: fty,
                    span: a.span,
                },
            );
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

pub(crate) struct VctxBase<'a> {
    pub(crate) using_schemas: &'a [String],
    pub(crate) catalog: &'a CheckedSchemaCatalog,
    pub(crate) cross_refs: &'a SnapshotCrossRefs<'a>,
    pub(crate) branch_params: &'a HashMap<String, ResolvedType>,
}

impl<'a> VctxBase<'a> {
    pub(crate) fn at<'b>(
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

pub(crate) fn populate_extends_missing_map_keys(
    subjects: &mut BTreeMap<String, MaterializedSubject>,
    newly_added_subjects: &[(String, String, Option<String>)],
    updated_map_fields: &HashSet<(String, String)>,
    catalog: &CheckedSchemaCatalog,
) {
    for (subj_id, subj) in subjects {
        let subj_exp_owner = subject_expected_owner(subj, catalog);
        for (fname, mf) in &mut subj.fields {
            if updated_map_fields.contains(&(subj_id.clone(), fname.clone())) {
                continue;
            }
            if let ResolvedType::Map(k, _) = &mf.ty {
                match k.as_ref() {
                    ResolvedType::Ref(kq) => {
                        for (new_id, new_ty, _) in newly_added_subjects {
                            if new_ty == kq {
                                subj.missing_map_keys
                                    .entry(fname.clone())
                                    .or_default()
                                    .insert(new_id.clone());
                            }
                        }
                    }
                    ResolvedType::Owned { target: kq, .. } => {
                        for (new_id, new_ty, new_owner) in newly_added_subjects {
                            if new_ty == kq && new_owner.as_deref() == subj_exp_owner.as_deref() {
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
