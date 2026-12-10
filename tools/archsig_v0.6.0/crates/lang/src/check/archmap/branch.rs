//! Observation DSL の `interpretation` / `trace` 検証。

use super::anchor::check_fact_origin_anchor;
use super::snapshot::{resolve_subject_field_type, subject_expected_owner};
use super::{
    CheckedBranch, CheckedBranchVal, CheckedInterpretation, CheckedOrigin, CheckedTrace,
    MaterializedSnapshot, require_origin,
};
use crate::ast::archmap::{BranchVal, InterpretationDecl, TraceDecl};
use crate::check::expr_type::{ExprCheckEnv, check_expr};
use crate::check::schema::{
    CheckedSchemaCatalog, ResolvedType, resolve_type_in_schemas, resolve_type_ref_in_schemas,
    span_err,
};
use crate::check::value_type::{ValueTypeCtx, check_value_expr, normalize_untyped_value_expr};
use crate::digest::format_resolved_type as fmt_ty;
use crate::error::LangResult;
use crate::span::SourceFile;
use crate::typed::{CheckedTraceEntry, CheckedTraceStep};
use std::collections::{BTreeMap, HashMap, HashSet};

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
            snapshot_id: Some(&it.on_snapshot),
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
                    CheckedBranchVal::Value(check_value_expr(v, &fty, &vctx, files)?)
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
        snapshot_id: None,
        using_schemas,
        catalog,
        snapshot_subjects: &empty_subjects,
        all_snapshot_subjects,
        branch_params: &empty_params,
        subject_owners: &empty_subj_owners,
        all_snapshot_owners,
        expected_owner_subject: None,
    };
    let mut checked_entries = Vec::with_capacity(tr.entries.len());
    for entry in &tr.entries {
        let mut checked_steps = Vec::with_capacity(entry.steps.len());
        for step in &entry.steps {
            let mut checked_args = Vec::with_capacity(step.args.len());
            for arg in &step.args {
                checked_args.push(normalize_untyped_value_expr(
                    arg,
                    using_schemas,
                    &catalog.data_types,
                    files,
                )?);
            }
            checked_steps.push(CheckedTraceStep {
                op: step.op.clone(),
                args: checked_args,
            });
        }
        let output = check_value_expr(&entry.output, &obs_ty, &vctx, files)?;
        checked_entries.push(CheckedTraceEntry {
            steps: checked_steps,
            output,
        });
    }
    Ok(CheckedTrace {
        id: tr.id.clone(),
        on_types,
        subject: tr.subject.clone(),
        observing: obs_ty,
        by_origin: tr.by_origin.clone(),
        anchor: trace_eff_anc,
        using_schemas: using_schemas.to_vec(),
        entries: checked_entries,
        span: tr.span,
    })
}
