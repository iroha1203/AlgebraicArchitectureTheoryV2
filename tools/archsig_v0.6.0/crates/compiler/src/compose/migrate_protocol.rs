//! `compose --migrate` 用 `ProtocolExecutionSpec`（`EnlargedProtocolExecutionPath`）接続（P5.2）。

use crate::poly_lower::{
    PolyLowerEnv, expr_to_poly, formula_to_poly_equations, provenance_to_source_ref,
};
use crate::shigure_bridge::{CompileCtx, build_shigure_provenance, run_shigure_guarded};
use archsig_common::control::Signal;
use archsig_eval::EvalError;
use archsig_ir::{IrMigration, IrMigrationClause, IrOperation, IrResult, UnifiedIr};
use archsig_lang::check::schema::ResolvedType;
use archsig_shigure::ir::change::{ChangeSpec, ParamDecl};
use archsig_shigure::ir::morphism::MorphismDirection;
use archsig_shigure::ir::path::{
    CheckedPathTask, PathKind, PathQueryMode, PathSpec, ProtocolExecutionSpec,
};
use archsig_shigure::ir::presentation::{
    ComparisonPair, CoordDecl, LawKind, OperationDecl, PhaseDecl, Presentation, SortDecl,
    StateComparison, StateLaw, TranslatedStep, TranslatedWord, WordTranslation,
};
use archsig_shigure::ir::provenance::MathClause;
use archsig_shigure::ir::result::{SolverOutcome, Verdict as ShVerdict};
use archsig_shigure::ir::term::{CoeffDomain, PolyExpr};
use archsig_shigure::solve_path_task;
use archsig_lang::typed::{TypedExpr, TypedExprKind};
use std::collections::{BTreeMap, BTreeSet};

pub(crate) struct MigrateProtocolOutcome {
    pub(crate) outcome: SolverOutcome,
    pub(crate) direct_switch_outcome: Option<SolverOutcome>,
    pub(crate) direct_switch_rejected: bool,
    pub(crate) checked_lengths: Vec<usize>,
}

struct ProtoPhaseInfo {
    id: String,
    when_expr: Option<TypedExpr>,
}

struct ProtoStepInfo {
    id: String,
    from_phase: String,
    to_phase: String,
    via: Option<String>,
    changes: Vec<(String, String, String)>,
}

/// `migration` にフェーズ不変条件 (`when`) または操作指定 (`via`) が含まれる場合、
/// SHIGURE `PathKind::EnlargedProtocolExecutionPath` (`ProtocolExecutionSpec`) を実行する。
pub(crate) fn run_migrate_protocol(
    ctx: &CompileCtx<'_>,
    mig: &IrMigration,
    start_phase_opt: Option<&str>,
    end_phase_opt: Option<&str>,
    eff_max_steps: usize,
) -> IrResult<Result<Option<MigrateProtocolOutcome>, (Signal, String)>> {
    let mut phases: Vec<ProtoPhaseInfo> = Vec::new();
    let mut steps: Vec<ProtoStepInfo> = Vec::new();
    for cl in &mig.clauses {
        match cl {
            IrMigrationClause::Phase { id, when_expr, .. } => {
                phases.push(ProtoPhaseInfo {
                    id: id.clone(),
                    when_expr: when_expr.clone(),
                });
            }
            IrMigrationClause::Step {
                id,
                from_phase,
                to_phase,
                via,
                changes,
                ..
            } => {
                if let (Some(fp), Some(tp)) = (from_phase, to_phase) {
                    steps.push(ProtoStepInfo {
                        id: id.clone(),
                        from_phase: fp.clone(),
                        to_phase: tp.clone(),
                        via: via.clone(),
                        changes: changes.clone(),
                    });
                }
            }
            _ => {}
        }
    }

    let has_phase_guards = phases.iter().any(|p| p.when_expr.is_some());
    let has_via_ops = steps.iter().any(|s| s.via.is_some());
    if phases.len() < 2 || (!has_phase_guards && !has_via_ops) || steps.is_empty() {
        return Ok(Ok(None));
    }

    let start_phase = start_phase_opt
        .map(str::to_owned)
        .unwrap_or_else(|| phases[0].id.clone());
    let end_phase = end_phase_opt
        .map(str::to_owned)
        .unwrap_or_else(|| phases[phases.len() - 1].id.clone());

    let domain = CoeffDomain::Q;
    let entity_params: BTreeSet<String> = mig
        .params
        .iter()
        .filter(|(_, ty)| is_entity_ty(ty))
        .map(|(n, _)| n.clone())
        .collect();

    let mut coord_names: BTreeSet<String> = BTreeSet::new();
    for ph in &phases {
        if let Some(w) = &ph.when_expr {
            collect_field_names(w, &mut coord_names);
        }
    }
    for st in &steps {
        for (_, f, _) in &st.changes {
            coord_names.insert(f.clone());
        }
        if let Some(via_name) = &st.via
            && let Some(op) = resolve_op_opt(ctx.ir, &mig.module, via_name)
        {
            for pa in &op.post_assigns {
                coord_names.insert(pa.field.clone());
            }
            if let Some(w) = &op.when_expr {
                collect_field_names(w, &mut coord_names);
            }
        }
    }
    if coord_names.is_empty() {
        coord_names.insert("_state".to_owned());
    }

    let mut prov = build_shigure_provenance(ctx.ir, vec![MathClause::G140P5Dot2]);
    let sref = ctx
        .ir
        .object_model
        .origins
        .values()
        .next()
        .map(provenance_to_source_ref);
    if prov.origins.is_empty()
        && let Some(sr) = &sref
    {
        prov.origins.push(sr.clone());
    }

    let coord_decls: Vec<CoordDecl> = coord_names
        .iter()
        .map(|c| CoordDecl::symbolic(c.clone(), "D"))
        .collect();
    let id_updates: BTreeMap<String, PolyExpr> = coord_names
        .iter()
        .map(|c| (c.clone(), PolyExpr::state(c)))
        .collect();
    let sc_map: BTreeMap<String, PolyExpr> = coord_names
        .iter()
        .map(|c| (c.clone(), PolyExpr::state(c)))
        .collect();

    let before_pres = Presentation {
        name: "ProtoBefore".to_owned(),
        coeff_domain: domain.clone(),
        sorts: vec![SortDecl {
            name: "D".to_owned(),
            rank: 1,
            coeff_domain: domain.clone(),
            provenance: sref.clone(),
        }],
        phases: vec![PhaseDecl {
            name: start_phase.clone(),
            coords: coord_decls.clone(),
            state_laws: Vec::new(),
            provenance: sref.clone(),
        }],
        operations: Vec::new(),
        observations: Vec::new(),
        provenance: prov.clone(),
    };

    let mut phase_laws_map: BTreeMap<String, Vec<StateLaw>> = BTreeMap::new();
    for ph in &phases {
        let mut laws = Vec::new();
        if let Some(w) = &ph.when_expr {
            let env = make_proto_env(ctx.ir, &mig.module, &domain, &entity_params, &coord_names);
            if let Ok(polys) = formula_to_poly_equations(w, &env) {
                for (li, poly) in polys.into_iter().enumerate() {
                    laws.push(StateLaw {
                        name: format!("{}_law_{li}", ph.id),
                        kind: LawKind::Semantic,
                        polynomial: poly,
                        provenance: sref.clone(),
                    });
                }
            }
        }
        phase_laws_map.insert(ph.id.clone(), laws);
    }

    let mut ops_declared: Vec<OperationDecl> = Vec::new();
    let mut allowed_ops: Vec<String> = Vec::new();
    for st in &steps {
        let mut updates = id_updates.clone();
        let mut domain_laws = Vec::new();
        if let Some(via_name) = &st.via
            && let Some(op) = resolve_op_opt(ctx.ir, &mig.module, via_name)
        {
            let op_entities: BTreeSet<String> = op
                .params
                .iter()
                .filter(|(_, ty)| is_entity_ty(ty))
                .map(|(n, _)| n.clone())
                .collect();
            let env = make_proto_env(ctx.ir, &op.module, &domain, &op_entities, &coord_names);
            for pa in &op.post_assigns {
                if coord_names.contains(&pa.field)
                    && let Ok(pe) = expr_to_poly(&pa.value, &env, 0)
                {
                    updates.insert(pa.field.clone(), pe);
                }
            }
            if let Some(w) = &op.when_expr
                && let Ok(polys) = formula_to_poly_equations(w, &env)
            {
                for (wi, p) in polys.into_iter().enumerate() {
                    domain_laws.push(StateLaw {
                        name: format!("{}_guard_{wi}", st.id),
                        kind: LawKind::Semantic,
                        polynomial: p,
                        provenance: sref.clone(),
                    });
                }
            }
        }
        for (_, fname, rhs_val) in &st.changes {
            if coord_names.contains(fname)
                && let Ok(n) = rhs_val.trim().parse::<i64>()
            {
                updates.insert(
                    fname.clone(),
                    PolyExpr::Const(archsig_shigure::ir::term::ScalarLit::rat(n, 1).expect("rat")),
                );
            }
        }
        ops_declared.push(OperationDecl {
            name: st.id.clone(),
            source_phase: st.from_phase.clone(),
            target_phase: st.to_phase.clone(),
            args: Vec::new(),
            domain_laws,
            updates,
            provenance: sref.clone(),
        });
        allowed_ops.push(st.id.clone());
    }

    let phase_decls: Vec<PhaseDecl> = phases
        .iter()
        .map(|ph| PhaseDecl {
            name: ph.id.clone(),
            coords: coord_decls.clone(),
            // `phase.state_laws` は全操作の事前検査に使われるため空に保ち、
            // 候補列ごとの個別成否は `start_laws` / `end_laws` / `op.domain_laws` で判定する。
            state_laws: Vec::new(),
            provenance: sref.clone(),
        })
        .collect();

    let start_laws = phase_laws_map
        .get(&start_phase)
        .cloned()
        .unwrap_or_default()
        .into_iter()
        .map(|mut l| {
            l.name = format!("start_{}", l.name);
            l
        })
        .collect::<Vec<_>>();
    let end_laws = phase_laws_map
        .get(&end_phase)
        .cloned()
        .unwrap_or_default()
        .into_iter()
        .map(|mut l| {
            l.name = format!("end_{}", l.name);
            l
        })
        .collect::<Vec<_>>();

    let change_spec = ChangeSpec {
        name: format!("{}_protocol_H", mig.name),
        coeff_domain: domain.clone(),
        parameters: Vec::<ParamDecl>::new(),
        fixed: Vec::new(),
        editable: Vec::new(),
        provenance: prov.clone(),
    };

    // 1. 長さ 1 の直接切替検査（宣言済み直接ステップがあればそれを用い、無ければ恒等直接プローブで検証）
    let mut probe_ops = ops_declared.clone();
    let mut probe_allowed = allowed_ops.clone();
    let has_direct_declared = steps
        .iter()
        .any(|s| s.from_phase == start_phase && s.to_phase == end_phase);
    if !has_direct_declared {
        let probe_name = "__direct_switch_probe".to_owned();
        probe_ops.push(OperationDecl {
            name: probe_name.clone(),
            source_phase: start_phase.clone(),
            target_phase: end_phase.clone(),
            args: Vec::new(),
            domain_laws: Vec::new(),
            updates: id_updates,
            provenance: sref.clone(),
        });
        probe_allowed.push(probe_name);
    }
    let mirror_before_ops = |ops: &[OperationDecl]| -> (Vec<OperationDecl>, WordTranslation) {
        let before_ops = ops
            .iter()
            .map(|op| OperationDecl {
                name: op.name.clone(),
                source_phase: start_phase.clone(),
                target_phase: start_phase.clone(),
                args: op.args.clone(),
                domain_laws: Vec::new(),
                updates: op.updates.clone(),
                provenance: sref.clone(),
            })
            .collect();
        let wt = WordTranslation {
            entries: ops
                .iter()
                .map(|op| TranslatedWord {
                    after_operation: op.name.clone(),
                    steps: vec![TranslatedStep {
                        before_operation: op.name.clone(),
                        arg_exprs: Vec::new(),
                    }],
                    provenance: sref.clone(),
                })
                .collect(),
        };
        (before_ops, wt)
    };

    let (direct_before_ops, direct_wt) = mirror_before_ops(&probe_ops);
    let direct_before = Presentation {
        operations: direct_before_ops,
        ..before_pres.clone()
    };
    let direct_after = Presentation {
        name: "ProtoAfterDirect".to_owned(),
        coeff_domain: domain.clone(),
        sorts: before_pres.sorts.clone(),
        phases: phase_decls.clone(),
        operations: probe_ops,
        observations: Vec::new(),
        provenance: prov.clone(),
    };
    let all_state_comparisons: Vec<StateComparison> = phases
        .iter()
        .map(|ph| StateComparison {
            after_phase: ph.id.clone(),
            before_phase: start_phase.clone(),
            map: sc_map.clone(),
            provenance: sref.clone(),
        })
        .collect();
    let direct_cmp = ComparisonPair {
        before: direct_before,
        after: direct_after,
        state_comparisons: all_state_comparisons.clone(),
        word_translation: direct_wt,
    };
    let direct_spec = PathSpec {
        name: format!("{}_direct_switch", mig.qname),
        kind: PathKind::EnlargedProtocolExecutionPath,
        direction: MorphismDirection::TimeOrder,
        query_mode: PathQueryMode::Find,
        length: Some(1),
        vertices: BTreeMap::new(),
        rules: Vec::new(),
        start: None,
        end: None,
        protocol: Some(ProtocolExecutionSpec {
            comparison: direct_cmp,
            start_phase: start_phase.clone(),
            start_laws: start_laws.clone(),
            end_phase: end_phase.clone(),
            end_laws: end_laws.clone(),
            allowed_ops: probe_allowed,
        }),
        change_spec: change_spec.clone(),
        eval_condition: None,
        provenance: prov.clone(),
    };
    let direct_out = match eval_path_spec(ctx, direct_spec)? {
        Ok(o) => o,
        Err(sig) => return Ok(Err(sig)),
    };
    let direct_switch_rejected = matches!(direct_out.verdict, ShVerdict::Refuted);

    // 2. 宣言された許容ステップを用いた 1..=eff_max_steps の合法実行経路探索
    let (main_before_ops, main_wt) = mirror_before_ops(&ops_declared);
    let main_before = Presentation {
        operations: main_before_ops,
        ..before_pres
    };
    let after_pres = Presentation {
        name: "ProtoAfter".to_owned(),
        coeff_domain: domain,
        sorts: main_before.sorts.clone(),
        phases: phase_decls,
        operations: ops_declared,
        observations: Vec::new(),
        provenance: prov.clone(),
    };
    let cmp = ComparisonPair {
        before: main_before,
        after: after_pres,
        state_comparisons: all_state_comparisons,
        word_translation: main_wt,
    };

    let mut checked_lengths = Vec::new();
    let mut final_out: Option<SolverOutcome> = None;
    let upper = eff_max_steps.max(1);
    for len in 1..=upper {
        checked_lengths.push(len);
        let path_spec = PathSpec {
            name: format!("{}_protocol_len_{len}", mig.qname),
            kind: PathKind::EnlargedProtocolExecutionPath,
            direction: MorphismDirection::TimeOrder,
            query_mode: PathQueryMode::Find,
            length: Some(len),
            vertices: BTreeMap::new(),
            rules: Vec::new(),
            start: None,
            end: None,
            protocol: Some(ProtocolExecutionSpec {
                comparison: cmp.clone(),
                start_phase: start_phase.clone(),
                start_laws: start_laws.clone(),
                end_phase: end_phase.clone(),
                end_laws: end_laws.clone(),
                allowed_ops: allowed_ops.clone(),
            }),
            change_spec: change_spec.clone(),
            eval_condition: None,
            provenance: prov.clone(),
        };
        let out = match eval_path_spec(ctx, path_spec)? {
            Ok(o) => o,
            Err(sig) => return Ok(Err(sig)),
        };
        let found = matches!(out.verdict, ShVerdict::Established);
        let undet = matches!(out.verdict, ShVerdict::Undetermined(_));
        final_out = Some(out);
        if found || undet {
            break;
        }
    }

    let outcome = final_out.unwrap_or(direct_out.clone());
    Ok(Ok(Some(MigrateProtocolOutcome {
        outcome,
        direct_switch_outcome: Some(direct_out),
        direct_switch_rejected,
        checked_lengths,
    })))
}

fn eval_path_spec(
    ctx: &CompileCtx<'_>,
    spec: PathSpec,
) -> IrResult<Result<SolverOutcome, (Signal, String)>> {
    let checked = CheckedPathTask::validate(spec).map_err(|e| {
        archsig_ir::IrError::invalid("protocol_path_validation", e.to_string())
    })?;
    match run_shigure_guarded(ctx.ir, ctx.control, || solve_path_task(&checked)) {
        Ok(o) => Ok(Ok(o)),
        Err(EvalError::Interrupted { signal, detail }) => Ok(Err((signal, detail))),
        Err(e) => Err(crate::shigure_bridge::eval_err_to_ir(e)),
    }
}

fn resolve_op_opt<'a>(ir: &'a UnifiedIr, module: &str, name: &str) -> Option<&'a IrOperation> {
    ir.operation_system
        .operations
        .get(name)
        .or_else(|| ir.operation_system.operations.get(&format!("{module}.{name}")))
}

fn is_entity_ty(ty: &ResolvedType) -> bool {
    matches!(
        ty,
        ResolvedType::Entity(_)
            | ResolvedType::Arrow(_)
            | ResolvedType::Ref(_)
            | ResolvedType::Owned { .. }
    )
}

fn make_proto_env<'a>(
    ir: &'a UnifiedIr,
    module_name: &'a str,
    domain: &'a CoeffDomain,
    entity_params: &BTreeSet<String>,
    coords: &BTreeSet<String>,
) -> PolyLowerEnv<'a> {
    let mut field_vars = BTreeMap::new();
    for ep in entity_params {
        for c in coords {
            field_vars.insert((ep.clone(), c.clone()), PolyExpr::state(c));
        }
    }
    PolyLowerEnv {
        ir,
        snapshot_id: None,
        module_name,
        domain: domain.clone(),
        var_polys: BTreeMap::new(),
        entity_params: entity_params.clone(),
        field_vars,
        post_field_vars: BTreeMap::new(),
        arg_vars: BTreeMap::new(),
    }
}

fn collect_field_names(expr: &TypedExpr, out: &mut BTreeSet<String>) {
    archsig_ir::typed::visit_typed_expr(expr, &mut |node| {
        if let TypedExprKind::FieldAccess { field, .. } = &node.kind {
            out.insert(field.clone());
        }
    });
}
