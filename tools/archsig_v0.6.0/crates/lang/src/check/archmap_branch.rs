//! Observation DSL の `interpretation` / `trace` 検証補助。

use crate::ast::archmap::{BranchVal, InterpretationDecl, TraceDecl, ValueExpr, ValueExprKind};
use crate::check::archmap::{
    CheckedBranch, CheckedInterpretation, CheckedOrigin, CheckedTrace, MaterializedSnapshot,
    require_origin, resolve_subject_field_type,
};
use crate::check::expr_type::{ExprCheckEnv, check_expr};
use crate::check::schema::{
    CheckedSchemaCatalog, ResolvedType, resolve_type_in_schemas, resolve_type_ref_in_schemas,
    span_err,
};
use crate::check::value_type::{ValueTypeCtx, check_value_expr};
use crate::error::LangResult;
use crate::span::SourceFile;
use std::collections::{BTreeMap, HashMap, HashSet};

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

pub(crate) fn check_interpretation(
    it: &InterpretationDecl,
    using_schemas: &[String],
    origins: &BTreeMap<String, CheckedOrigin>,
    snapshots: &BTreeMap<String, MaterializedSnapshot>,
    all_snapshot_subjects: &HashMap<(String, String), String>,
    catalog: &CheckedSchemaCatalog,
    files: &[SourceFile],
) -> LangResult<CheckedInterpretation> {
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
        let _ = require_origin(&b.by_origin, origins, b.span, files)?;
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
            params.push((p.name.clone(), rty));
        }
        let empty_views = HashMap::new();
        let empty_aliases = HashMap::new();
        if let Some(w) = &b.where_expr {
            let mut env = ExprCheckEnv {
                using_schemas,
                catalog,
                vars: param_map.clone(),
                bound_owners: bound_owners.clone(),
                views: &empty_views,
                view_aliases: &empty_aliases,
                allow_prime: false,
                allow_views: false,
            };
            let wty = check_expr(w, Some(&ResolvedType::Bool), &mut env, files)?;
            if wty != ResolvedType::Bool {
                return Err(span_err(
                    files,
                    w.span,
                    "type_mismatch",
                    format!("branch `where` condition must be `Bool`, found `{wty:?}`"),
                ));
            }
        }
        let vctx = ValueTypeCtx {
            using_schemas,
            catalog,
            snapshot_subjects: &snap_subject_types,
            all_snapshot_subjects,
            branch_params: &param_map,
            subject_owners: &subject_owners,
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
            match &a.value {
                BranchVal::Value(v) => check_value_expr(v, &fty, &vctx, files)?,
                BranchVal::Expr(e) => {
                    let mut env = ExprCheckEnv {
                        using_schemas,
                        catalog,
                        vars: param_map.clone(),
                        bound_owners: std::mem::take(&mut bound_owners),
                        views: &empty_views,
                        view_aliases: &empty_aliases,
                        allow_prime: false,
                        allow_views: false,
                    };
                    let ety = check_expr(e, Some(&fty), &mut env, files)?;
                    bound_owners = env.bound_owners;
                    if ety != fty {
                        return Err(span_err(
                            files,
                            e.span,
                            "type_mismatch",
                            format!("branch assignment expects `{fty:?}`, found `{ety:?}`"),
                        ));
                    }
                }
            }
            assigns.push((a.subject.clone(), a.field.clone(), a.value.clone(), a.span));
        }
        branches.push(CheckedBranch {
            id: b.id.clone(),
            params,
            where_expr: b.where_expr.clone(),
            by_origin: b.by_origin.clone(),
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
    origins: &BTreeMap<String, CheckedOrigin>,
    snapshots: &BTreeMap<String, MaterializedSnapshot>,
    all_snapshot_subjects: &HashMap<(String, String), String>,
    catalog: &CheckedSchemaCatalog,
    files: &[SourceFile],
) -> LangResult<CheckedTrace> {
    let _ = require_origin(&tr.by_origin, origins, tr.span, files)?;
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
        using_schemas: using_schemas.to_vec(),
        entries: tr.entries.clone(),
        span: tr.span,
    })
}
