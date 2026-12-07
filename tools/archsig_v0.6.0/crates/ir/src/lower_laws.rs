//! Law DSL（`view` / `expose` / `invariant` / `operation` / `change` / `correspondence` / `migration`）の IR 低下補助。

use crate::classify::{
    classify_expr_class, classify_operation_class, collect_expr_refs, collect_view_refs,
    resolve_law_decl_qname,
};
use crate::error::IrResult;
use crate::model::{
    ChangeModel, CorrespondenceModel, IrAllowRule, IrChange, IrCorrespondence, IrExpose,
    IrInvariant, IrMigration, IrOperation, IrOptionalRead, IrRat, IrTrace, IrView, OperationSystem,
};
use crate::provenance::ProvenanceRef;
use archsig_lang::ast::expr::{Expr, ExprKind, QuantDomain};
use archsig_lang::ast::law::{
    ChangeClause, CorrClause, ExposeClause, FixTarget, LawDecl, MigrationClause, WordStep,
};
use archsig_lang::ast::types::{DeclRef, RatOrIntLit};
use archsig_lang::check::CheckedBundle;
use archsig_lang::check::law::{CheckedLawCatalog, LawDeclKind};
use archsig_lang::check::schema::{CheckedSchemaCatalog, ResolvedType, resolve_type_in_schemas};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

pub(crate) fn lower_views(
    laws: &CheckedLawCatalog,
    catalog: &CheckedSchemaCatalog,
) -> BTreeMap<String, IrView> {
    let mut out = BTreeMap::new();
    for (mn, lm) in &laws.modules {
        for (vq, cv) in &lm.views {
            let params: Vec<(String, ResolvedType)> = cv
                .params
                .iter()
                .map(|p| (p.name.clone(), p.ty.clone()))
                .collect();
            let refs =
                collect_view_refs(&cv.raw_ast, &params, mn, &lm.using_schemas, laws, catalog);
            out.insert(
                vq.clone(),
                IrView {
                    qname: vq.clone(),
                    module: mn.clone(),
                    name: cv.short_name.clone(),
                    params,
                    ret_ty: cv.ret_ty.clone(),
                    observe_cost: cv.raw_ast.observe_cost.as_ref().map(lower_rat),
                    support_fields: refs.type_fields,
                    raw_ast: cv.raw_ast.clone(),
                },
            );
        }
    }
    out
}

pub(crate) fn expand_view_supports(
    views: &mut BTreeMap<String, IrView>,
    laws: &CheckedLawCatalog,
    catalog: &CheckedSchemaCatalog,
) {
    let mut view_edges: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    for (vq, irv) in views.iter() {
        let refs = collect_view_refs(
            &irv.raw_ast,
            &irv.params,
            &irv.module,
            &laws.modules[&irv.module].using_schemas,
            laws,
            catalog,
        );
        view_edges.insert(vq.clone(), refs.view_qnames);
    }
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

fn resolve_module_params(
    params: &[archsig_lang::ast::types::Param],
    using_schemas: &[String],
    catalog: &CheckedSchemaCatalog,
) -> Vec<(String, ResolvedType)> {
    let mut owners = HashMap::new();
    let mut out = Vec::with_capacity(params.len());
    for p in params {
        if let Ok(rty) = resolve_type_in_schemas(&p.ty, using_schemas, catalog, &owners, true, &[])
        {
            if let ResolvedType::Entity(eq) = &rty {
                owners.insert(p.name.clone(), eq.clone());
            }
            out.push((p.name.clone(), rty));
        }
    }
    out
}

fn expand_refs_with_views(
    exprs: &[&Expr],
    params: &[(String, ResolvedType)],
    module_name: &str,
    using_schemas: &[String],
    laws: &CheckedLawCatalog,
    catalog: &CheckedSchemaCatalog,
    views: &BTreeMap<String, IrView>,
) -> (BTreeSet<(String, String)>, BTreeSet<String>) {
    let mut fields = BTreeSet::new();
    let mut view_qnames = BTreeSet::new();
    for e in exprs {
        let r = collect_expr_refs(e, params, module_name, using_schemas, laws, catalog);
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

fn expand_refs(
    exprs: &[&Expr],
    params: &[(String, ResolvedType)],
    module_name: &str,
    using_schemas: &[String],
    laws: &CheckedLawCatalog,
    catalog: &CheckedSchemaCatalog,
    views: &BTreeMap<String, IrView>,
) -> BTreeSet<(String, String)> {
    expand_refs_with_views(
        exprs,
        params,
        module_name,
        using_schemas,
        laws,
        catalog,
        views,
    )
    .0
}

fn resolve_op_qname(
    name: &str,
    module_name: &str,
    laws: &CheckedLawCatalog,
    span: archsig_lang::span::Span,
) -> Option<String> {
    let dref = DeclRef {
        module: None,
        name: name.to_owned(),
        span,
    };
    let q = resolve_law_decl_qname(&dref, module_name, laws)?;
    let (mn, short) = q.split_once('.')?;
    let is_op = laws
        .modules
        .get(mn)
        .and_then(|lm| lm.decl_kinds.get(short))
        .is_some_and(|dk| *dk == LawDeclKind::Operation);
    is_op.then_some(q)
}

struct WordStepCtx<'a> {
    outer_raw_params: &'a [archsig_lang::ast::types::Param],
    module_name: &'a str,
    using_schemas: &'a [String],
    laws: &'a CheckedLawCatalog,
    catalog: &'a CheckedSchemaCatalog,
    views: &'a BTreeMap<String, IrView>,
}

struct CorrAcc {
    preserved_decls: BTreeSet<String>,
    referenced_ops: BTreeSet<String>,
    referenced_views: BTreeSet<String>,
    support_fields: BTreeSet<(String, String)>,
    has_symmetry: bool,
}

fn collect_word_steps(
    steps: &[WordStep],
    wparams: &[archsig_lang::ast::types::Param],
    ctx: &WordStepCtx<'_>,
    acc: &mut CorrAcc,
) {
    let mut all_raw = ctx.outer_raw_params.to_vec();
    all_raw.extend_from_slice(wparams);
    let combined = resolve_module_params(&all_raw, ctx.using_schemas, ctx.catalog);
    for step in steps {
        if let Some(oq) = resolve_op_qname(&step.op, ctx.module_name, ctx.laws, step.span) {
            acc.referenced_ops.insert(oq);
        }
        let arg_refs: Vec<&Expr> = step.args.iter().collect();
        let (fs, vs) = expand_refs_with_views(
            &arg_refs,
            &combined,
            ctx.module_name,
            ctx.using_schemas,
            ctx.laws,
            ctx.catalog,
            ctx.views,
        );
        acc.support_fields.extend(fs);
        acc.referenced_views.extend(vs);
    }
}

pub(crate) fn lower_exposes(
    laws: &CheckedLawCatalog,
    catalog: &CheckedSchemaCatalog,
    views: &BTreeMap<String, IrView>,
) -> BTreeMap<String, IrExpose> {
    let mut out = BTreeMap::new();
    for (mn, lm) in &laws.modules {
        for d in &lm.raw_ast.decls {
            if let LawDecl::Expose(ex) = d {
                let qname = format!("{mn}.{}", ex.name);
                let params = resolve_module_params(&ex.params, &lm.using_schemas, catalog);
                let mut reads_fields = BTreeSet::new();
                let mut optional_reads = Vec::new();
                let mut observe_cost_count = 0usize;
                for cl in &ex.clauses {
                    match cl {
                        ExposeClause::Reads { exprs, .. } => {
                            let refs: Vec<&Expr> = exprs.iter().collect();
                            reads_fields.extend(expand_refs(
                                &refs,
                                &params,
                                mn,
                                &lm.using_schemas,
                                laws,
                                catalog,
                                views,
                            ));
                        }
                        ExposeClause::OptionalReads { expr, cost, .. } => {
                            let fields = expand_refs(
                                &[expr],
                                &params,
                                mn,
                                &lm.using_schemas,
                                laws,
                                catalog,
                                views,
                            );
                            optional_reads.push(IrOptionalRead {
                                fields,
                                cost: cost.as_ref().map(lower_rat),
                            });
                        }
                        ExposeClause::ObserveCost { expr, .. } => {
                            observe_cost_count += 1;
                            reads_fields.extend(expand_refs(
                                &[expr],
                                &params,
                                mn,
                                &lm.using_schemas,
                                laws,
                                catalog,
                                views,
                            ));
                        }
                    }
                }
                if let Some(w) = &ex.when_expr {
                    reads_fields.extend(expand_refs(
                        &[w],
                        &params,
                        mn,
                        &lm.using_schemas,
                        laws,
                        catalog,
                        views,
                    ));
                }
                out.insert(
                    qname.clone(),
                    IrExpose {
                        qname,
                        module: mn.clone(),
                        name: ex.name.clone(),
                        params,
                        reads_fields,
                        optional_reads,
                        observe_cost_count,
                        raw_ast: ex.clone(),
                    },
                );
            }
        }
    }
    out
}

pub(crate) fn lower_invariants(
    laws: &CheckedLawCatalog,
    catalog: &CheckedSchemaCatalog,
    views: &BTreeMap<String, IrView>,
) -> BTreeMap<String, IrInvariant> {
    let mut out = BTreeMap::new();
    for (mn, lm) in &laws.modules {
        for d in &lm.raw_ast.decls {
            if let LawDecl::Invariant(inv) = d {
                let qname = format!("{mn}.{}", inv.name);
                let params = resolve_module_params(&inv.params, &lm.using_schemas, catalog);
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
                let support_fields =
                    expand_refs(&exprs, &params, mn, &lm.using_schemas, laws, catalog, views);
                let expr_class =
                    classify_expr_class(&exprs, &params, mn, &lm.using_schemas, laws, catalog);
                out.insert(
                    qname.clone(),
                    IrInvariant {
                        qname,
                        module: mn.clone(),
                        name: inv.name.clone(),
                        role: inv.role,
                        entity_params,
                        scalar_params,
                        has_guard: inv.when_expr.is_some(),
                        expr_class,
                        support_fields,
                        raw_ast: inv.clone(),
                    },
                );
            }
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
        for d in &lm.raw_ast.decls {
            if let LawDecl::Operation(op) = d {
                let qname = format!("{mn}.{}", op.name);
                let params = resolve_module_params(&op.params, &lm.using_schemas, &bundle.schemas);
                let pmap: HashMap<&str, &ResolvedType> =
                    params.iter().map(|(n, t)| (n.as_str(), t)).collect();
                let mut mutated_fields = BTreeSet::new();
                let mut rhs_exprs: Vec<&Expr> = Vec::new();
                for pa in &op.post_assigns {
                    rhs_exprs.push(&pa.value);
                    if let Some(&ty) = pmap.get(pa.target.as_str())
                        && let Some(tq) = type_qname_of(ty)
                    {
                        mutated_fields.insert((tq, pa.field.clone()));
                    }
                }
                if let Some(w) = &op.when_expr {
                    rhs_exprs.push(w);
                }
                let read_fields = expand_refs(
                    &rhs_exprs,
                    &params,
                    mn,
                    &lm.using_schemas,
                    &bundle.laws,
                    &bundle.schemas,
                    views,
                );
                let class = classify_operation_class(
                    op,
                    &params,
                    mn,
                    &lm.using_schemas,
                    &bundle.laws,
                    &bundle.schemas,
                );
                operations.insert(
                    qname.clone(),
                    IrOperation {
                        qname,
                        module: mn.clone(),
                        name: op.name.clone(),
                        params,
                        class,
                        is_guarded: op.when_expr.is_some(),
                        mutated_fields,
                        read_fields,
                        raw_ast: op.clone(),
                    },
                );
            }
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
    catalog: &CheckedSchemaCatalog,
    views: &BTreeMap<String, IrView>,
) -> ChangeModel {
    let mut changes = BTreeMap::new();
    for (mn, lm) in &laws.modules {
        for d in &lm.raw_ast.decls {
            if let LawDecl::Change(ch) = d {
                let qname = format!("{mn}.{}", ch.name);
                let params = resolve_module_params(&ch.params, &lm.using_schemas, catalog);
                let pmap: HashMap<&str, &ResolvedType> =
                    params.iter().map(|(n, t)| (n.as_str(), t)).collect();
                let mut fixed_decls = BTreeSet::new();
                let mut fixed_fields = BTreeSet::new();
                let mut allows = Vec::new();
                let mut target_fields = BTreeSet::new();
                let mut referenced_views = BTreeSet::new();
                let mut observe_cost_fields = BTreeSet::new();
                let mut has_rem_observation = false;
                let mut goals = Vec::new();
                let mut invertibles = Vec::new();
                for cl in &ch.clauses {
                    match cl {
                        ChangeClause::Fix { target, .. } => match target {
                            FixTarget::Decl(dref) => {
                                if let Some(dq) = resolve_law_decl_qname(dref, mn, laws) {
                                    fixed_decls.insert(dq);
                                }
                            }
                            FixTarget::Field { target, field } => {
                                if let Some(&ty) = pmap.get(target.as_str())
                                    && let Some(tq) = type_qname_of(ty)
                                {
                                    fixed_fields.insert((tq.clone(), field.clone()));
                                    target_fields.insert((tq, field.clone()));
                                }
                            }
                        },
                        ChangeClause::Allow {
                            target,
                            field,
                            value,
                            cost,
                            ..
                        } => {
                            if let Some(&ty) = pmap.get(target.as_str())
                                && let Some(tq) = type_qname_of(ty)
                            {
                                target_fields.insert((tq.clone(), field.clone()));
                                allows.push(IrAllowRule {
                                    target_param: target.clone(),
                                    type_field: (tq, field.clone()),
                                    cost: cost.as_ref().map(lower_rat),
                                });
                            }
                            let (fs, vs) = expand_refs_with_views(
                                &[value],
                                &params,
                                mn,
                                &lm.using_schemas,
                                laws,
                                catalog,
                                views,
                            );
                            target_fields.extend(fs);
                            referenced_views.extend(vs);
                        }
                        ChangeClause::ObserveCost { expr, .. } => {
                            let (fs, vs) = expand_refs_with_views(
                                &[expr],
                                &params,
                                mn,
                                &lm.using_schemas,
                                laws,
                                catalog,
                                views,
                            );
                            if expr_has_rem(expr)
                                || vs.iter().any(|vq| {
                                    view_has_rem(vq, views, laws, catalog, &mut HashSet::new())
                                })
                            {
                                has_rem_observation = true;
                            }
                            observe_cost_fields.extend(fs.iter().cloned());
                            target_fields.extend(fs);
                            referenced_views.extend(vs);
                        }
                        ChangeClause::Goal { expr, .. } => {
                            let (fs, vs) = expand_refs_with_views(
                                &[expr],
                                &params,
                                mn,
                                &lm.using_schemas,
                                laws,
                                catalog,
                                views,
                            );
                            target_fields.extend(fs);
                            referenced_views.extend(vs);
                            goals.push(expr.clone());
                        }
                        ChangeClause::Invertible { expr, .. } => {
                            let (fs, vs) = expand_refs_with_views(
                                &[expr],
                                &params,
                                mn,
                                &lm.using_schemas,
                                laws,
                                catalog,
                                views,
                            );
                            target_fields.extend(fs);
                            referenced_views.extend(vs);
                            invertibles.push(expr.clone());
                        }
                    }
                }
                if let Some(w) = &ch.when_expr {
                    let (fs, vs) = expand_refs_with_views(
                        &[w],
                        &params,
                        mn,
                        &lm.using_schemas,
                        laws,
                        catalog,
                        views,
                    );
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
                        qname,
                        module: mn.clone(),
                        name: ch.name.clone(),
                        params,
                        default_cost: ch.default_cost.as_ref().map(lower_rat),
                        fixed_decls,
                        fixed_fields,
                        allows,
                        target_fields,
                        referenced_views,
                        observe_cost_fields,
                        has_rem_observation,
                        has_goal,
                        has_invertible,
                        goal_exprs: goals,
                        invertible_exprs: invertibles,
                        raw_ast: ch.clone(),
                    },
                );
            }
        }
    }
    ChangeModel { changes }
}

pub(crate) fn lower_correspondence_model(
    laws: &CheckedLawCatalog,
    catalog: &CheckedSchemaCatalog,
    views: &BTreeMap<String, IrView>,
) -> CorrespondenceModel {
    let mut correspondences = BTreeMap::new();
    let mut migrations = BTreeMap::new();
    for (mn, lm) in &laws.modules {
        for d in &lm.raw_ast.decls {
            match d {
                LawDecl::Correspondence(corr) => {
                    let qname = format!("{mn}.{}", corr.name);
                    let mut all_raw_params = corr.left_params.clone();
                    all_raw_params.extend(corr.right_params.clone());
                    let params = resolve_module_params(&all_raw_params, &lm.using_schemas, catalog);
                    let pmap: HashMap<&str, &ResolvedType> =
                        params.iter().map(|(n, t)| (n.as_str(), t)).collect();
                    let mut acc = CorrAcc {
                        preserved_decls: BTreeSet::new(),
                        referenced_ops: BTreeSet::new(),
                        referenced_views: BTreeSet::new(),
                        support_fields: BTreeSet::new(),
                        has_symmetry: false,
                    };
                    let wctx = WordStepCtx {
                        outer_raw_params: &all_raw_params,
                        module_name: mn,
                        using_schemas: &lm.using_schemas,
                        laws,
                        catalog,
                        views,
                    };
                    for cl in &corr.clauses {
                        match cl {
                            CorrClause::Map { left, right, .. } => {
                                let (fs, vs) = expand_refs_with_views(
                                    &[left, right],
                                    &params,
                                    mn,
                                    &lm.using_schemas,
                                    laws,
                                    catalog,
                                    views,
                                );
                                acc.support_fields.extend(fs);
                                acc.referenced_views.extend(vs);
                            }
                            CorrClause::Lift {
                                target,
                                field,
                                expr,
                                ..
                            } => {
                                if let Some(&ty) = pmap.get(target.as_str())
                                    && let Some(tq) = type_qname_of(ty)
                                {
                                    acc.support_fields.insert((tq, field.clone()));
                                }
                                let (fs, vs) = expand_refs_with_views(
                                    &[expr],
                                    &params,
                                    mn,
                                    &lm.using_schemas,
                                    laws,
                                    catalog,
                                    views,
                                );
                                acc.support_fields.extend(fs);
                                acc.referenced_views.extend(vs);
                            }
                            CorrClause::Domain { expr, .. } => {
                                let (fs, vs) = expand_refs_with_views(
                                    &[expr],
                                    &params,
                                    mn,
                                    &lm.using_schemas,
                                    laws,
                                    catalog,
                                    views,
                                );
                                acc.support_fields.extend(fs);
                                acc.referenced_views.extend(vs);
                            }
                            CorrClause::Preserve { target, .. } => {
                                if let Some(dq) = resolve_law_decl_qname(target, mn, laws) {
                                    acc.preserved_decls.insert(dq);
                                }
                            }
                            CorrClause::Translate {
                                from_op,
                                to_ops,
                                span,
                            } => {
                                for name in std::iter::once(from_op).chain(to_ops.iter()) {
                                    if let Some(oq) = resolve_op_qname(name, mn, laws, *span) {
                                        acc.referenced_ops.insert(oq);
                                    }
                                }
                            }
                            CorrClause::CheckWord {
                                params: wparams,
                                steps,
                                ..
                            }
                            | CorrClause::LiftWord {
                                params: wparams,
                                steps,
                                ..
                            } => collect_word_steps(steps, wparams, &wctx, &mut acc),
                            CorrClause::Transition { name, span } => {
                                if let Some(oq) = resolve_op_qname(name, mn, laws, *span) {
                                    acc.referenced_ops.insert(oq);
                                }
                            }
                            CorrClause::Symmetry { .. } | CorrClause::AllowSymmetry { .. } => {
                                acc.has_symmetry = true;
                            }
                        }
                    }
                    correspondences.insert(
                        qname.clone(),
                        IrCorrespondence {
                            qname,
                            module: mn.clone(),
                            name: corr.name.clone(),
                            params,
                            preserved_decls: acc.preserved_decls,
                            referenced_ops: acc.referenced_ops,
                            referenced_views: acc.referenced_views,
                            support_fields: acc.support_fields,
                            has_symmetry: acc.has_symmetry,
                            raw_ast: corr.clone(),
                        },
                    );
                }
                LawDecl::Migration(mig) => {
                    let qname = format!("{mn}.{}", mig.name);
                    let params = resolve_module_params(&mig.params, &lm.using_schemas, catalog);
                    let pmap: HashMap<&str, &ResolvedType> =
                        params.iter().map(|(n, t)| (n.as_str(), t)).collect();
                    let mut via_decls = BTreeSet::new();
                    let mut target_fields = BTreeSet::new();
                    let mut max_concurrent_changes = None;
                    let mut max_temporary_bridges = None;
                    let mut max_steps = None;
                    for cl in &mig.clauses {
                        match cl {
                            MigrationClause::MaxConcurrentChanges { value, .. } => {
                                max_concurrent_changes = Some(*value);
                            }
                            MigrationClause::MaxTemporaryBridges { value, .. } => {
                                max_temporary_bridges = Some(*value);
                            }
                            MigrationClause::MaxSteps { value, .. } => max_steps = Some(*value),
                            MigrationClause::Phase {
                                when_expr: Some(w), ..
                            } => {
                                target_fields.extend(expand_refs(
                                    &[w],
                                    &params,
                                    mn,
                                    &lm.using_schemas,
                                    laws,
                                    catalog,
                                    views,
                                ));
                            }
                            MigrationClause::Step { via, changes, .. } => {
                                if let Some(vref) = via
                                    && let Some(dq) = resolve_law_decl_qname(vref, mn, laws)
                                {
                                    via_decls.insert(dq);
                                }
                                for fr in changes {
                                    if let Some(&ty) = pmap.get(fr.target.as_str())
                                        && let Some(tq) = type_qname_of(ty)
                                    {
                                        target_fields.insert((tq, fr.field.clone()));
                                    }
                                }
                            }
                            _ => {}
                        }
                    }
                    migrations.insert(
                        qname.clone(),
                        IrMigration {
                            qname,
                            module: mn.clone(),
                            name: mig.name.clone(),
                            via_decls,
                            target_fields,
                            max_concurrent_changes,
                            max_temporary_bridges,
                            max_steps,
                            raw_ast: mig.clone(),
                        },
                    );
                }
                _ => {}
            }
        }
    }
    CorrespondenceModel {
        correspondences,
        migrations,
    }
}

fn type_qname_of(ty: &ResolvedType) -> Option<String> {
    match ty {
        ResolvedType::Entity(q)
        | ResolvedType::Ref(q)
        | ResolvedType::Owned { target: q, .. }
        | ResolvedType::Arrow(q) => Some(q.clone()),
        _ => None,
    }
}

fn view_has_rem(
    vq: &str,
    views: &BTreeMap<String, IrView>,
    laws: &CheckedLawCatalog,
    catalog: &CheckedSchemaCatalog,
    visited: &mut HashSet<String>,
) -> bool {
    if !visited.insert(vq.to_owned()) {
        return false;
    }
    let Some(v) = views.get(vq) else {
        return false;
    };
    if expr_has_rem(&v.raw_ast.body) {
        return true;
    }
    let Some(lm) = laws.modules.get(&v.module) else {
        return false;
    };
    let refs = collect_view_refs(
        &v.raw_ast,
        &v.params,
        &v.module,
        &lm.using_schemas,
        laws,
        catalog,
    );
    refs.view_qnames
        .iter()
        .any(|sub_vq| view_has_rem(sub_vq, views, laws, catalog, visited))
}

fn expr_has_rem(expr: &Expr) -> bool {
    match &expr.kind {
        ExprKind::Rem { .. } => true,
        ExprKind::Unit
        | ExprKind::Bool(_)
        | ExprKind::String(_)
        | ExprKind::Int(_)
        | ExprKind::Rat { .. }
        | ExprKind::Fp(_)
        | ExprKind::None
        | ExprKind::Var(_)
        | ExprKind::Ctor(_)
        | ExprKind::QualDecl(_) => false,
        ExprKind::Some(inner)
        | ExprKind::Annotated { expr: inner, .. }
        | ExprKind::OwnedAll { owner: inner, .. }
        | ExprKind::Count(inner)
        | ExprKind::Sum(inner)
        | ExprKind::FieldAccess { target: inner, .. }
        | ExprKind::TupleIndex { target: inner, .. }
        | ExprKind::Pow { base: inner, .. }
        | ExprKind::Unary { expr: inner, .. } => expr_has_rem(inner),
        ExprKind::Tuple(xs) | ExprKind::ListLit(xs) | ExprKind::SetLit(xs) => {
            xs.iter().any(expr_has_rem)
        }
        ExprKind::Call { callee, args } => expr_has_rem(callee) || args.iter().any(expr_has_rem),
        ExprKind::Index { target, index } => expr_has_rem(target) || expr_has_rem(index),
        ExprKind::Binary { lhs, rhs, .. } => expr_has_rem(lhs) || expr_has_rem(rhs),
        ExprKind::Let { value, body, .. } => expr_has_rem(value) || expr_has_rem(body),
        ExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => expr_has_rem(cond) || expr_has_rem(then_branch) || expr_has_rem(else_branch),
        ExprKind::ListComp {
            elem, iter, filter, ..
        }
        | ExprKind::SetComp {
            elem, iter, filter, ..
        } => {
            expr_has_rem(elem) || expr_has_rem(iter) || filter.as_deref().is_some_and(expr_has_rem)
        }
        ExprKind::Match { scrutinee, arms } => {
            expr_has_rem(scrutinee) || arms.iter().any(|arm| expr_has_rem(&arm.body))
        }
        ExprKind::Quant { domain, body, .. } => {
            matches!(domain, QuantDomain::Collection(e) if expr_has_rem(e)) || expr_has_rem(body)
        }
    }
}

fn lower_rat(r: &RatOrIntLit) -> IrRat {
    match r {
        RatOrIntLit::Int(n) => IrRat::new(n.clone(), 1.into()),
        RatOrIntLit::Rat { num, den } => IrRat::new(num.clone(), den.clone()),
    }
}
