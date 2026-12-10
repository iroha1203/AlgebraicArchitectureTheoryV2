//! Law DSL（`view` / `expose` / `invariant` / `operation` / `change` / `correspondence` / `migration`）の IR 低下補助。

use crate::classify::{
    classify_typed_expr_class, classify_typed_operation_class, collect_typed_expr_refs,
};
use crate::error::IrResult;
use crate::model::{
    ChangeModel, CorrespondenceModel, IrAllowRule, IrChange, IrCorrespondence, IrExpose,
    IrInvariant, IrMigration, IrOperation, IrOptionalRead, IrRat, IrTrace, IrView, OperationSystem,
};
use crate::provenance::ProvenanceRef;
use crate::typed::{
    IrChangeClause, IrCorrClause, IrExposeClause, IrMigrationClause, IrPostAssign, IrSymRule,
    IrWordStep, TypedExpr, TypedExprKind, visit_typed_expr,
};
use archsig_lang::ast::types::RatOrIntLit;
use archsig_lang::check::CheckedBundle;
use archsig_lang::check::law::{CheckedLawCatalog, LawDeclKind};
use archsig_lang::check::schema::{CheckedSchemaCatalog, ResolvedType};
use archsig_lang::typed::{
    CheckedChangeClause, CheckedCorrClause, CheckedExposeClause, CheckedMigrationClause,
    CheckedParam,
};
use std::collections::{BTreeMap, BTreeSet, HashSet};

fn lower_params(params: &[CheckedParam]) -> Vec<(String, ResolvedType)> {
    params
        .iter()
        .map(|p| (p.name.clone(), p.ty.clone()))
        .collect()
}

pub(crate) fn lower_views(
    laws: &CheckedLawCatalog,
    _catalog: &CheckedSchemaCatalog,
) -> crate::error::IrResult<BTreeMap<String, IrView>> {
    let mut out = BTreeMap::new();
    for (mn, lm) in &laws.modules {
        for (vq, cv) in &lm.views {
            let refs = collect_typed_expr_refs(&cv.body);
            let mut referenced_views = refs.view_qnames;
            referenced_views.remove(vq);
            out.insert(
                vq.clone(),
                IrView {
                    qname: vq.clone(),
                    module: mn.clone(),
                    name: cv.short_name.clone(),
                    params: lower_params(&cv.params),
                    ret_ty: cv.ret_ty.clone(),
                    observe_cost: cv.observe_cost.as_ref().map(try_lower_rat).transpose()?,
                    support_fields: refs.type_fields,
                    referenced_views,
                    body: cv.body.clone(),
                },
            );
        }
    }
    Ok(out)
}

pub(crate) fn expand_view_supports(
    views: &mut BTreeMap<String, IrView>,
    _laws: &CheckedLawCatalog,
    _catalog: &CheckedSchemaCatalog,
) {
    let view_edges: BTreeMap<String, BTreeSet<String>> = views
        .iter()
        .map(|(vq, irv)| (vq.clone(), collect_typed_expr_refs(&irv.body).view_qnames))
        .collect();
    for _ in 0..views.len() {
        let mut changed = false;
        let snapshot_fields: BTreeMap<String, BTreeSet<(String, String)>> = views
            .iter()
            .map(|(k, v)| (k.clone(), v.support_fields.clone()))
            .collect();
        for (vq, irv) in views.iter_mut() {
            if let Some(callees) = view_edges.get(vq) {
                for callee in callees {
                    if let Some(extra) = snapshot_fields.get(callee) {
                        let before = irv.support_fields.len();
                        irv.support_fields.extend(extra.iter().cloned());
                        if irv.support_fields.len() != before {
                            changed = true;
                        }
                    }
                }
            }
        }
        if !changed {
            break;
        }
    }
}

fn expand_refs_with_views(
    exprs: &[&TypedExpr],
    views: &BTreeMap<String, IrView>,
) -> (BTreeSet<(String, String)>, BTreeSet<String>) {
    let mut fields = BTreeSet::new();
    let mut view_qnames = BTreeSet::new();
    for e in exprs {
        let r = collect_typed_expr_refs(e);
        fields.extend(r.type_fields);
        for vq in r.view_qnames {
            view_qnames.insert(vq.clone());
            if let Some(v) = views.get(&vq) {
                fields.extend(v.support_fields.iter().cloned());
            }
        }
    }
    (fields, view_qnames)
}

fn resolve_op_qname(name: &str, module_name: &str, laws: &CheckedLawCatalog) -> Option<String> {
    let m = laws.modules.get(module_name)?;
    if m.decl_kinds.get(name) == Some(&LawDeclKind::Operation) {
        return Some(format!("{module_name}.{name}"));
    }
    let mut matches = m.uses.iter().filter_map(|u| {
        if u.alias.is_some() {
            return None;
        }
        let lm = laws.modules.get(&u.target)?;
        (lm.decl_kinds.get(name) == Some(&LawDeclKind::Operation))
            .then(|| format!("{}.{}", u.target, name))
    });
    let first = matches.next()?;
    matches.next().is_none().then_some(first)
}

pub(crate) fn lower_exposes(
    laws: &CheckedLawCatalog,
    _catalog: &CheckedSchemaCatalog,
    views: &BTreeMap<String, IrView>,
) -> crate::error::IrResult<BTreeMap<String, IrExpose>> {
    let mut out = BTreeMap::new();
    for (mn, lm) in &laws.modules {
        for (qname, ex) in &lm.exposes {
            let mut reads_fields = BTreeSet::new();
            let mut when_fields = BTreeSet::new();
            let mut cost_fields = BTreeSet::new();
            let mut optional_reads = Vec::new();
            let mut observe_cost_count = 0usize;
            let mut clauses = Vec::with_capacity(ex.clauses.len());
            let mut referenced_views = BTreeSet::new();
            for cl in &ex.clauses {
                match cl {
                    CheckedExposeClause::Reads(exprs) => {
                        let refs: Vec<&TypedExpr> = exprs.iter().collect();
                        let (fs, vs) = expand_refs_with_views(&refs, views);
                        reads_fields.extend(fs);
                        referenced_views.extend(vs);
                        clauses.push(IrExposeClause::Reads(exprs.clone()));
                    }
                    CheckedExposeClause::OptionalReads { expr, cost } => {
                        let (fields, vs) = expand_refs_with_views(&[expr], views);
                        referenced_views.extend(vs);
                        let ir_cost = cost.as_ref().map(try_lower_rat).transpose()?;
                        optional_reads.push(IrOptionalRead {
                            fields,
                            cost: ir_cost.clone(),
                        });
                        clauses.push(IrExposeClause::OptionalReads {
                            expr: expr.clone(),
                            cost: ir_cost,
                        });
                    }
                    CheckedExposeClause::ObserveCost { expr, cost } => {
                        observe_cost_count += 1;
                        let (fs, vs) = expand_refs_with_views(&[expr], views);
                        cost_fields.extend(fs);
                        referenced_views.extend(vs);
                        clauses.push(IrExposeClause::ObserveCost {
                            expr: expr.clone(),
                            cost: try_lower_rat(cost)?,
                        });
                    }
                }
            }
            if let Some(w) = &ex.when_expr {
                let (fs, vs) = expand_refs_with_views(&[w], views);
                when_fields.extend(fs);
                referenced_views.extend(vs);
            }
            out.insert(
                qname.clone(),
                IrExpose {
                    qname: qname.clone(),
                    module: mn.clone(),
                    name: ex.short_name.clone(),
                    params: lower_params(&ex.params),
                    reads_fields,
                    when_fields,
                    cost_fields,
                    optional_reads,
                    observe_cost_count,
                    when_expr: ex.when_expr.clone(),
                    clauses,
                    referenced_views,
                },
            );
        }
    }
    Ok(out)
}

pub(crate) fn lower_invariants(
    laws: &CheckedLawCatalog,
    _catalog: &CheckedSchemaCatalog,
    views: &BTreeMap<String, IrView>,
) -> BTreeMap<String, IrInvariant> {
    let mut out = BTreeMap::new();
    for (mn, lm) in &laws.modules {
        for (qname, inv) in &lm.invariants {
            let params = lower_params(&inv.params);
            let (entity_params, scalar_params): (Vec<_>, Vec<_>) =
                params.iter().cloned().partition(|(_, t)| {
                    matches!(
                        t,
                        ResolvedType::Entity(_)
                            | ResolvedType::Ref(_)
                            | ResolvedType::Owned { .. }
                            | ResolvedType::Arrow(_)
                    )
                });
            let mut exprs = vec![&inv.body];
            if let Some(w) = &inv.when_expr {
                exprs.push(w);
            }
            let (support_fields, referenced_views) = expand_refs_with_views(&exprs, views);
            let expr_class = classify_typed_expr_class(&exprs, views);
            out.insert(
                qname.clone(),
                IrInvariant {
                    qname: qname.clone(),
                    module: mn.clone(),
                    name: inv.short_name.clone(),
                    role: inv.role,
                    entity_params,
                    scalar_params,
                    has_guard: inv.when_expr.is_some(),
                    expr_class,
                    support_fields,
                    referenced_views,
                    when_expr: inv.when_expr.clone(),
                    body: inv.body.clone(),
                },
            );
        }
    }
    out
}

pub(crate) fn lower_operation_system(
    bundle: &CheckedBundle,
    origins: &BTreeMap<String, ProvenanceRef>,
    root_dir: Option<&std::path::Path>,
    fact_cache: &mut BTreeMap<(String, Option<String>), ProvenanceRef>,
    source_cache: &mut archsig_lang::source_cache::SourceFileCache,
    views: &BTreeMap<String, IrView>,
) -> IrResult<OperationSystem> {
    let mut operations = BTreeMap::new();
    for (mn, lm) in &bundle.laws.modules {
        for (qname, op) in &lm.operations {
            let mut mutated_fields = BTreeSet::new();
            let mut rhs_exprs: Vec<&TypedExpr> = Vec::new();
            let mut post_assigns = Vec::with_capacity(op.post_assigns.len());
            for pa in &op.post_assigns {
                rhs_exprs.push(&pa.value);
                mutated_fields.insert((pa.owner_type_qname.clone(), pa.field.clone()));
                post_assigns.push(IrPostAssign {
                    target: pa.target.clone(),
                    owner_type_qname: pa.owner_type_qname.clone(),
                    field: pa.field.clone(),
                    value: pa.value.clone(),
                });
            }
            if let Some(w) = &op.when_expr {
                rhs_exprs.push(w);
            }
            let (read_fields, referenced_views) = expand_refs_with_views(&rhs_exprs, views);
            let class = classify_typed_operation_class(op, views, &bundle.schemas);
            operations.insert(
                qname.clone(),
                IrOperation {
                    qname: qname.clone(),
                    module: mn.clone(),
                    name: op.short_name.clone(),
                    params: lower_params(&op.params),
                    class,
                    is_guarded: op.when_expr.is_some(),
                    mutated_fields,
                    read_fields,
                    when_expr: op.when_expr.clone(),
                    post_assigns,
                    referenced_views,
                },
            );
        }
    }

    let mut traces = BTreeMap::new();
    for (tid, ctr) in &bundle.archmap.traces {
        let prov = crate::lower::resolve_fact_provenance(
            &ctr.by_origin,
            ctr.anchor.as_ref(),
            origins,
            bundle,
            root_dir,
            fact_cache,
            source_cache,
        )?;
        traces.insert(
            tid.clone(),
            IrTrace {
                id: ctr.id.clone(),
                on_types: ctr.on_types.clone(),
                subject: ctr.subject.clone(),
                observing: ctr.observing.clone(),
                provenance: prov,
                entries: ctr.entries.clone(),
            },
        );
    }

    Ok(OperationSystem { operations, traces })
}

pub(crate) fn lower_change_model(
    laws: &CheckedLawCatalog,
    _catalog: &CheckedSchemaCatalog,
    views: &BTreeMap<String, IrView>,
) -> crate::error::IrResult<ChangeModel> {
    let mut changes = BTreeMap::new();
    for (mn, lm) in &laws.modules {
        for (qname, ch) in &lm.changes {
            let mut fixed_decls = BTreeSet::new();
            let mut fixed_fields = BTreeSet::new();
            let mut allows = Vec::new();
            let mut target_fields = BTreeSet::new();
            let mut referenced_views = BTreeSet::new();
            let mut observe_cost_fields = BTreeSet::new();
            let mut has_rem_observation = false;
            let mut goals = Vec::new();
            let mut invertibles = Vec::new();
            let mut ir_clauses = Vec::with_capacity(ch.clauses.len());

            for cl in &ch.clauses {
                match cl {
                    CheckedChangeClause::FixDecl(dq) => {
                        fixed_decls.insert(dq.clone());
                        ir_clauses.push(IrChangeClause::FixDecl(dq.clone()));
                    }
                    CheckedChangeClause::FixField {
                        target,
                        owner_type_qname,
                        field,
                    } => {
                        fixed_fields.insert((owner_type_qname.clone(), field.clone()));
                        target_fields.insert((owner_type_qname.clone(), field.clone()));
                        ir_clauses.push(IrChangeClause::FixField {
                            target: target.clone(),
                            owner_type_qname: owner_type_qname.clone(),
                            field: field.clone(),
                        });
                    }
                    CheckedChangeClause::Allow {
                        target,
                        owner_type_qname,
                        field,
                        value,
                        cost,
                    } => {
                        let ir_cost = cost.as_ref().map(try_lower_rat).transpose()?;
                        target_fields.insert((owner_type_qname.clone(), field.clone()));
                        allows.push(IrAllowRule {
                            target_param: target.clone(),
                            type_field: (owner_type_qname.clone(), field.clone()),
                            cost: ir_cost.clone(),
                        });
                        let (fs, vs) = expand_refs_with_views(&[value], views);
                        target_fields.extend(fs);
                        referenced_views.extend(vs);
                        ir_clauses.push(IrChangeClause::Allow {
                            target: target.clone(),
                            owner_type_qname: owner_type_qname.clone(),
                            field: field.clone(),
                            value: value.clone(),
                            cost: ir_cost,
                        });
                    }
                    CheckedChangeClause::ObserveCost { expr, cost } => {
                        let (fs, vs) = expand_refs_with_views(&[expr], views);
                        if expr_has_rem(expr)
                            || vs
                                .iter()
                                .any(|vq| view_has_rem(vq, views, &mut HashSet::new()))
                        {
                            has_rem_observation = true;
                        }
                        observe_cost_fields.extend(fs.iter().cloned());
                        target_fields.extend(fs);
                        referenced_views.extend(vs);
                        ir_clauses.push(IrChangeClause::ObserveCost {
                            expr: expr.clone(),
                            cost: try_lower_rat(cost)?,
                        });
                    }
                    CheckedChangeClause::Goal(expr) => {
                        let (fs, vs) = expand_refs_with_views(&[expr], views);
                        target_fields.extend(fs);
                        referenced_views.extend(vs);
                        goals.push(expr.clone());
                        ir_clauses.push(IrChangeClause::Goal(expr.clone()));
                    }
                    CheckedChangeClause::Invertible(expr) => {
                        let (fs, vs) = expand_refs_with_views(&[expr], views);
                        target_fields.extend(fs);
                        referenced_views.extend(vs);
                        invertibles.push(expr.clone());
                        ir_clauses.push(IrChangeClause::Invertible(expr.clone()));
                    }
                }
            }
            if let Some(w) = &ch.when_expr {
                let (fs, vs) = expand_refs_with_views(&[w], views);
                target_fields.extend(fs);
                referenced_views.extend(vs);
            }
            for dq in &fixed_decls {
                if let Some(v) = views.get(dq) {
                    target_fields.extend(v.support_fields.iter().cloned());
                    referenced_views.insert(dq.clone());
                }
            }
            let has_goal = !goals.is_empty();
            let has_invertible = !invertibles.is_empty();
            changes.insert(
                qname.clone(),
                IrChange {
                    qname: qname.clone(),
                    module: mn.clone(),
                    name: ch.short_name.clone(),
                    params: lower_params(&ch.params),
                    default_cost: ch.default_cost.as_ref().map(try_lower_rat).transpose()?,
                    fixed_decls,
                    fixed_fields,
                    allows,
                    target_fields,
                    referenced_views,
                    observe_cost_fields,
                    has_rem_observation,
                    has_goal,
                    has_invertible,
                    when_expr: ch.when_expr.clone(),
                    clauses: ir_clauses,
                    goal_exprs: goals,
                    invertible_exprs: invertibles,
                },
            );
        }
    }
    Ok(ChangeModel { changes })
}

pub(crate) fn lower_correspondence_model(
    laws: &CheckedLawCatalog,
    _catalog: &CheckedSchemaCatalog,
    views: &BTreeMap<String, IrView>,
) -> crate::error::IrResult<CorrespondenceModel> {
    let mut correspondences = BTreeMap::new();
    let mut migrations = BTreeMap::new();
    for (mn, lm) in &laws.modules {
        for (qname, corr) in &lm.correspondences {
            let left_params = lower_params(&corr.left_params);
            let right_params = lower_params(&corr.right_params);
            let mut params = left_params.clone();
            params.extend(right_params.clone());

            let mut preserved_decls = BTreeSet::new();
            let mut referenced_ops = BTreeSet::new();
            let mut referenced_views = BTreeSet::new();
            let mut support_fields = BTreeSet::new();
            let mut has_symmetry = false;
            let mut ir_clauses = Vec::with_capacity(corr.clauses.len());
            let sym_names: HashSet<&str> = corr
                .clauses
                .iter()
                .filter_map(|cl| match cl {
                    CheckedCorrClause::Symmetry { name, .. } => Some(name.as_str()),
                    _ => None,
                })
                .collect();

            for cl in &corr.clauses {
                match cl {
                    CheckedCorrClause::Map { left, right } => {
                        let (fs, vs) = expand_refs_with_views(&[left, right], views);
                        support_fields.extend(fs);
                        referenced_views.extend(vs);
                        ir_clauses.push(IrCorrClause::Map {
                            left: left.clone(),
                            right: right.clone(),
                        });
                    }
                    CheckedCorrClause::Lift {
                        target,
                        owner_type_qname,
                        field,
                        expr,
                    } => {
                        support_fields.insert((owner_type_qname.clone(), field.clone()));
                        let (fs, vs) = expand_refs_with_views(&[expr], views);
                        support_fields.extend(fs);
                        referenced_views.extend(vs);
                        ir_clauses.push(IrCorrClause::Lift {
                            target: target.clone(),
                            owner_type_qname: owner_type_qname.clone(),
                            field: field.clone(),
                            expr: expr.clone(),
                        });
                    }
                    CheckedCorrClause::Domain(expr) => {
                        let (fs, vs) = expand_refs_with_views(&[expr], views);
                        support_fields.extend(fs);
                        referenced_views.extend(vs);
                        ir_clauses.push(IrCorrClause::Domain(expr.clone()));
                    }
                    CheckedCorrClause::Preserve(dq) => {
                        preserved_decls.insert(dq.clone());
                        ir_clauses.push(IrCorrClause::Preserve(dq.clone()));
                    }
                    CheckedCorrClause::Translate { from_op, to_ops } => {
                        let resolved_from = resolve_op_qname(from_op, mn, laws);
                        if let Some(oq) = &resolved_from {
                            referenced_ops.insert(oq.clone());
                        }
                        let mut resolved_tos = Vec::with_capacity(to_ops.len());
                        for name in to_ops {
                            let r = resolve_op_qname(name, mn, laws);
                            if let Some(oq) = &r {
                                referenced_ops.insert(oq.clone());
                            }
                            resolved_tos.push(r.unwrap_or_else(|| name.clone()));
                        }
                        ir_clauses.push(IrCorrClause::Translate {
                            from_op: resolved_from.unwrap_or_else(|| from_op.clone()),
                            to_ops: resolved_tos,
                        });
                    }
                    CheckedCorrClause::CheckWord {
                        name,
                        params: wparams,
                        steps,
                    } => {
                        let mut ir_steps = Vec::with_capacity(steps.len());
                        for step in steps {
                            let resolved_op = resolve_op_qname(&step.op, mn, laws);
                            if let Some(oq) = &resolved_op {
                                referenced_ops.insert(oq.clone());
                            }
                            let arg_refs: Vec<&TypedExpr> = step.args.iter().collect();
                            let (fs, vs) = expand_refs_with_views(&arg_refs, views);
                            support_fields.extend(fs);
                            referenced_views.extend(vs);
                            ir_steps.push(IrWordStep {
                                op: resolved_op.unwrap_or_else(|| step.op.clone()),
                                args: step.args.clone(),
                            });
                        }
                        ir_clauses.push(IrCorrClause::CheckWord {
                            name: name.clone(),
                            params: lower_params(wparams),
                            steps: ir_steps,
                        });
                    }
                    CheckedCorrClause::LiftWord {
                        name,
                        params: wparams,
                        steps,
                        max_length,
                    } => {
                        let mut ir_steps = Vec::with_capacity(steps.len());
                        for step in steps {
                            let resolved_op = resolve_op_qname(&step.op, mn, laws);
                            if let Some(oq) = &resolved_op {
                                referenced_ops.insert(oq.clone());
                            }
                            let arg_refs: Vec<&TypedExpr> = step.args.iter().collect();
                            let (fs, vs) = expand_refs_with_views(&arg_refs, views);
                            support_fields.extend(fs);
                            referenced_views.extend(vs);
                            ir_steps.push(IrWordStep {
                                op: resolved_op.unwrap_or_else(|| step.op.clone()),
                                args: step.args.clone(),
                            });
                        }
                        ir_clauses.push(IrCorrClause::LiftWord {
                            name: name.clone(),
                            params: lower_params(wparams),
                            steps: ir_steps,
                            max_length: *max_length,
                        });
                    }
                    CheckedCorrClause::Transition { name } => {
                        let resolved_tr = if sym_names.contains(name.as_str()) {
                            None
                        } else {
                            resolve_op_qname(name, mn, laws)
                        };
                        if let Some(oq) = &resolved_tr {
                            referenced_ops.insert(oq.clone());
                        }
                        ir_clauses.push(IrCorrClause::Transition {
                            name: resolved_tr.unwrap_or_else(|| name.clone()),
                        });
                    }
                    CheckedCorrClause::Symmetry { name, rules } => {
                        has_symmetry = true;
                        ir_clauses.push(IrCorrClause::Symmetry {
                            name: name.clone(),
                            rules: rules
                                .iter()
                                .map(|r| IrSymRule {
                                    lhs: r.lhs.clone(),
                                    rhs: r.rhs.clone(),
                                })
                                .collect(),
                        });
                    }
                    CheckedCorrClause::AllowSymmetry { names } => {
                        has_symmetry = true;
                        ir_clauses.push(IrCorrClause::AllowSymmetry {
                            names: names.clone(),
                        });
                    }
                }
            }
            correspondences.insert(
                qname.clone(),
                IrCorrespondence {
                    qname: qname.clone(),
                    module: mn.clone(),
                    name: corr.short_name.clone(),
                    left_params,
                    right_params,
                    params,
                    preserved_decls,
                    referenced_ops,
                    referenced_views,
                    support_fields,
                    has_symmetry,
                    clauses: ir_clauses,
                },
            );
        }

        for (qname, mig) in &lm.migrations {
            let params = lower_params(&mig.params);
            let mut via_decls = BTreeSet::new();
            let mut target_fields = BTreeSet::new();
            let mut referenced_views = BTreeSet::new();
            let mut max_concurrent_changes = None;
            let mut max_temporary_bridges = None;
            let mut max_steps = None;
            let mut ir_clauses = Vec::with_capacity(mig.clauses.len());

            for cl in &mig.clauses {
                match cl {
                    CheckedMigrationClause::MaxConcurrentChanges(v) => {
                        max_concurrent_changes = Some(*v);
                        ir_clauses.push(IrMigrationClause::MaxConcurrentChanges(*v));
                    }
                    CheckedMigrationClause::MaxTemporaryBridges(v) => {
                        max_temporary_bridges = Some(*v);
                        ir_clauses.push(IrMigrationClause::MaxTemporaryBridges(*v));
                    }
                    CheckedMigrationClause::MaxSteps(v) => {
                        max_steps = Some(*v);
                        ir_clauses.push(IrMigrationClause::MaxSteps(*v));
                    }
                    CheckedMigrationClause::Bridge { id, left, right } => {
                        ir_clauses.push(IrMigrationClause::Bridge {
                            id: id.clone(),
                            left: left.clone(),
                            right: right.clone(),
                        });
                    }
                    CheckedMigrationClause::Phase {
                        id,
                        resource,
                        when_expr,
                    } => {
                        if let Some(w) = when_expr {
                            let (fs, vs) = expand_refs_with_views(&[w], views);
                            target_fields.extend(fs);
                            referenced_views.extend(vs);
                        }
                        ir_clauses.push(IrMigrationClause::Phase {
                            id: id.clone(),
                            resource: *resource,
                            when_expr: when_expr.clone(),
                        });
                    }
                    CheckedMigrationClause::Step {
                        id,
                        from_phase,
                        to_phase,
                        via,
                        changes,
                        cost,
                        width,
                        after,
                    } => {
                        if let Some(dq) = via {
                            via_decls.insert(dq.clone());
                        }
                        for (_, owner_type_qname, field) in changes {
                            target_fields.insert((owner_type_qname.clone(), field.clone()));
                        }
                        ir_clauses.push(IrMigrationClause::Step {
                            id: id.clone(),
                            from_phase: from_phase.clone(),
                            to_phase: to_phase.clone(),
                            via: via.clone(),
                            changes: changes.clone(),
                            cost: cost.as_ref().map(try_lower_rat).transpose()?,
                            width: *width,
                            after: after.clone(),
                        });
                    }
                }
            }
            migrations.insert(
                qname.clone(),
                IrMigration {
                    qname: qname.clone(),
                    module: mn.clone(),
                    name: mig.short_name.clone(),
                    params,
                    via_decls,
                    target_fields,
                    referenced_views,
                    max_concurrent_changes,
                    max_temporary_bridges,
                    max_steps,
                    clauses: ir_clauses,
                },
            );
        }
    }
    Ok(CorrespondenceModel {
        correspondences,
        migrations,
    })
}

fn view_has_rem(vq: &str, views: &BTreeMap<String, IrView>, visited: &mut HashSet<String>) -> bool {
    if !visited.insert(vq.to_owned()) {
        return false;
    }
    let Some(v) = views.get(vq) else {
        return false;
    };
    if expr_has_rem(&v.body) {
        return true;
    }
    let refs = collect_typed_expr_refs(&v.body);
    refs.view_qnames
        .iter()
        .any(|sub_vq| view_has_rem(sub_vq, views, visited))
}

fn expr_has_rem(expr: &TypedExpr) -> bool {
    let mut found = false;
    visit_typed_expr(expr, &mut |node| {
        if matches!(node.kind, TypedExprKind::Rem { .. }) {
            found = true;
        }
    });
    found
}

fn try_lower_rat(r: &RatOrIntLit) -> crate::error::IrResult<IrRat> {
    match r {
        RatOrIntLit::Int(n) => Ok(IrRat::from_int(n.clone())),
        RatOrIntLit::Rat { num, den } => {
            IrRat::try_new(num.clone(), den.clone()).ok_or_else(|| {
                crate::error::IrError::invalid(
                    "zero_denominator",
                    format!("rational literal `{num}/{den}` has zero denominator"),
                )
            })
        }
    }
}
