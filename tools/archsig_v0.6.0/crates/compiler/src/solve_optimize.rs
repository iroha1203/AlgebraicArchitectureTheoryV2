//! 経路 6: `solve --optimize scope,cost` → `repair_obs`（保存則・整数十分性・パレート前線）。

use crate::poly_lower::{PolyLowerEnv, expr_to_poly, poly_to_affine_row};
use crate::shigure_bridge::{
    CompileCtx, ComputeOutcomeArgs, build_adjust_limit_action, build_limit_actions_from_code,
    build_shigure_provenance, eval_err_to_ir, finalize_compute_outcome, finalize_interrupted,
    map_silence_reason, run_shigure_guarded, shigure_checks_to_ir, shigure_json_to_wire,
    slot_keys_to_missing_slots,
};
use crate::solve::SolveRequest;
use crate::solve_lower::{
    EntityTupleError, LoweredSolveProblem, SolveLowerOutcome, lower_solve_problem,
};
use crate::solve_lower_expr::lower_rat_or_int;
use crate::solve_optimize_lower::{
    OptimizeLowerErr, SymbolicOptimizeModel, add_lits, build_symbolic_optimize_model, div_lit,
    is_zero_lit, lit_to_fp_lossless, lit_to_rat_lossless, lit_to_z_lossless, mul_lits_pub,
    sanitize_ident, sub_lit, subst_map_lits, zero_lit,
};
use crate::solve_restore::restore_and_reeval_candidate;
use archsig_eval::EvalError;
use archsig_ir::store::CommandCacheKey;
use archsig_ir::{
    BackendKind, CandidateEntry, EvidenceDoc, Finding, FindingKind, HumanGate, IrChange, IrRat,
    IrResult, NextAction, ProofScopeKind, ResponseEnvelope, Severity, UndeterminedCode, Verdict,
    WireJson,
};
use archsig_lang::ast::expr::{Expr, ExprKind};
use archsig_lang::ast::law::{ChangeClause, ExposeClause};
use archsig_shigure::algebra::artin::{AffineSolutionField, solve_affine_field};
use archsig_shigure::algebra::linear::{
    AffineSolutionQ, AffineSolutionZ, solve_affine_q, solve_affine_z,
};
use archsig_shigure::algebra::scalar::{FpElem, Rat};
use archsig_shigure::ir::provenance::{MathClause, OriginKind, Provenance, SourceRef};
use archsig_shigure::ir::repair_obs::{
    CheckedRepairObsTask, OverwriteQueryKind, OverwriteQuerySpec, RepairObsTaskSpec,
};
use archsig_shigure::ir::result::Verdict as ShVerdict;
use archsig_shigure::ir::term::{CoeffDomain, PolyExpr, ScalarLit};
use archsig_shigure::solver::solve_repair_obs_task;
use num_bigint::BigInt;
use num_traits::Zero;
use std::collections::{BTreeMap, BTreeSet};

pub fn run_solve_optimize(
    ctx: &CompileCtx<'_>,
    snap_id: &str,
    ch: &IrChange,
    canon: &str,
    cache_key: Option<&CommandCacheKey>,
    req: &SolveRequest,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    let inputs_doc = WireJson::obj([
        ("change", WireJson::Str(ch.qname.clone())),
        ("snapshot", WireJson::Str(snap_id.to_owned())),
        (
            "optimize",
            WireJson::Arr(req.optimize.iter().cloned().map(WireJson::Str).collect()),
        ),
    ]);

    let prob = match lower_solve_problem(
        ctx.ir,
        snap_id,
        ch,
        &req.targets,
        &req.bindings,
        ctx.control,
    )? {
        SolveLowerOutcome::Ready(p) => p,
        SolveLowerOutcome::Interrupted { signal, detail } => {
            return finalize_interrupted(
                ctx,
                "solve",
                canon,
                signal,
                detail,
                vec![BackendKind::RepairObs],
                inputs_doc,
            );
        }
        SolveLowerOutcome::Undetermined {
            code,
            detail,
            missing_slots,
            ..
        } => {
            let acts = undet_actions_for_opt(ctx.ir, snap_id, code, &detail, None);
            return finalize_opt_undet(OptUndetArgs {
                ctx,
                snap_id,
                canon,
                cache_key,
                ch,
                code,
                detail,
                missing_slots,
                acts,
                inputs_doc,
            });
        }
    };

    if prob.allow_slots.is_empty() {
        return finalize_opt_undet(OptUndetArgs {
            ctx,
            snap_id,
            canon,
            cache_key,
            ch,
            code: UndeterminedCode::ApplicabilityConditionNotMet,
            detail: format!(
                "change `{}` has no mutable `allow` slots for `--optimize`",
                ch.qname
            ),
            missing_slots: BTreeSet::new(),
            acts: Vec::new(),
            inputs_doc,
        });
    }

    if !prob.inequalities_le_zero.is_empty() || !prob.invertibles.is_empty() {
        return finalize_opt_undet(OptUndetArgs {
            ctx,
            snap_id,
            canon,
            cache_key,
            ch,
            code: UndeterminedCode::ApplicabilityConditionNotMet,
            detail: "`--optimize` requires closed affine equalities without inequalities or `invertible`"
                .to_owned(),
            missing_slots: BTreeSet::new(),
            acts: Vec::new(),
            inputs_doc,
        });
    }

    let mut prov = build_shigure_provenance(ctx.ir, vec![MathClause::AatCh21Thm21Dot34]);
    let default_origin = prov
        .origins
        .first()
        .cloned()
        .unwrap_or_else(|| SourceRef::new("solve_optimize", OriginKind::StaticAnalysis));
    if prov.origins.is_empty() {
        prov = Provenance::new(
            vec![default_origin.clone()],
            vec![MathClause::AatCh21Thm21Dot34],
        );
    }

    let model = match build_symbolic_optimize_model(
        ctx,
        ch,
        &prob,
        &default_origin,
        |input_slots, input_idx_map, input_vars, orig, zero, one| {
            collect_optimize_queries(&QueryCollectCtx {
                ctx,
                ch,
                prob: &prob,
                input_slots,
                input_idx_map,
                input_vars,
                default_origin: orig,
                zero,
                one,
            })
        },
    ) {
        Ok(m) => m,
        Err(OptimizeLowerErr {
            code,
            detail,
            missing_slots,
            limit_hint,
        }) => {
            let acts = undet_actions_for_opt(ctx.ir, snap_id, code, &detail, limit_hint);
            return finalize_opt_undet(OptUndetArgs {
                ctx,
                snap_id,
                canon,
                cache_key,
                ch,
                code,
                detail,
                missing_slots,
                acts,
                inputs_doc,
            });
        }
    };

    let task = RepairObsTaskSpec {
        name: format!("opt:{}", ch.qname),
        coeff_domain: prob.domain.clone(),
        adaptive: None,
        conservation: model.conservation.clone(),
        integer_sufficiency: model.integer_sufficiency.clone(),
        overwrite_pareto: Some(model.pareto.clone()),
        provenance: prov,
        undeclared_unobserved_slots: Vec::new(),
    };

    let checked = match CheckedRepairObsTask::validate(task) {
        Ok(c) => c,
        Err(e) => {
            return finalize_opt_undet(OptUndetArgs {
                ctx,
                snap_id,
                canon,
                cache_key,
                ch,
                code: UndeterminedCode::ApplicabilityConditionNotMet,
                detail: format!("repair_obs spec validation failed: {e:?}"),
                missing_slots: BTreeSet::new(),
                acts: Vec::new(),
                inputs_doc,
            });
        }
    };

    let sh_out = match run_shigure_guarded(ctx.ir, ctx.control, || solve_repair_obs_task(&checked))
    {
        Ok(o) => o,
        Err(EvalError::Interrupted { signal, detail }) => {
            return finalize_interrupted(
                ctx,
                "solve",
                canon,
                signal,
                detail,
                vec![BackendKind::RepairObs],
                inputs_doc,
            );
        }
        Err(e) => return Err(eval_err_to_ir(e)),
    };

    let checks = shigure_checks_to_ir(&sh_out.applicability);
    let mut certs = BTreeMap::new();
    let mut candidates = Vec::new();
    let mut findings = Vec::new();
    let mut internal_ok = true;
    let mut pareto_scope_edges: Vec<(String, Vec<String>)> = Vec::new();

    if let Some(ro) = &sh_out.repair_obs {
        certs.insert("repair_obs".to_owned(), shigure_json_to_wire(&ro.to_json()));
        if let Some(cons) = &ro.conservation {
            let c_ok = cons.complex_condition_verified
                && cons.scopes.iter().all(|s| {
                    s.field_identity_verified != Some(false)
                        && s.group_identity_verified != Some(false)
                });
            if !c_ok {
                internal_ok = false;
            }
        }
        if let Some(isuf) = &ro.integer_sufficiency {
            if !isuf.snf_verified {
                internal_ok = false;
            }
            if !isuf.decidability_sufficient || !isuf.concrete_output_sufficient {
                findings.push(Finding {
                    id: "f_opt_int_suf".to_owned(),
                    kind: FindingKind::Obstruction,
                    severity: Severity::Warning,
                    code: "integer_observation_insufficient".to_owned(),
                    title: format!(
                        "整数観測十分性: 可解性判定={} / 具体出力={}",
                        isuf.decidability_sufficient, isuf.concrete_output_sufficient
                    ),
                    detail: shigure_json_to_wire(&isuf.to_json()),
                    locations: Vec::new(),
                });
            }
        }
        if let Some(pareto) = &ro.overwrite_pareto {
            if !pareto.linear_invertibility_verified
                || !pareto.face_linear_compatibility_verified
                || !pareto.scope_evaluations.iter().all(|s| s.reeval_verified)
            {
                internal_ok = false;
            }
            for (idx, pt) in pareto.pareto_front.iter().enumerate() {
                let s_edges = model
                    .pareto
                    .scopes
                    .iter()
                    .find(|s| s.id == pt.scope_id)
                    .map(|s| s.edges.clone())
                    .unwrap_or_default();
                pareto_scope_edges.push((pt.scope_id.clone(), s_edges));
                let query_set: Vec<WireJson> = pt
                    .optimal_query_set
                    .iter()
                    .cloned()
                    .map(WireJson::Str)
                    .collect();
                candidates.push(CandidateEntry {
                    index: idx,
                    kind: "pareto_point".to_owned(),
                    label: format!(
                        "{} (scope_cost={}, obs_cost={})",
                        pt.scope_id, pt.scope_cost, pt.min_observation_cost
                    ),
                    cost: Some(format!("{}+{}", pt.scope_cost, pt.min_observation_cost)),
                    payload: WireJson::obj([
                        ("scope_id", WireJson::Str(pt.scope_id.clone())),
                        ("scope_cost", WireJson::Str(pt.scope_cost.clone())),
                        (
                            "min_observation_cost",
                            WireJson::Str(pt.min_observation_cost.clone()),
                        ),
                        (
                            "supported_by_positive_weights",
                            WireJson::Bool(pt.supported_by_positive_weights),
                        ),
                        ("optimal_query_set", WireJson::Arr(query_set)),
                    ]),
                });
            }
        }
    }

    let (concrete_ok, reeval_doc) =
        verify_pareto_front_at_v0(ctx, &prob, &model, &pareto_scope_edges);
    let reeval_verified = internal_ok && concrete_ok;

    match &sh_out.verdict {
        ShVerdict::Established => finalize_compute_outcome(
            ctx,
            cache_key,
            ComputeOutcomeArgs {
                command: "solve",
                canonical_args: canon,
                verdict: Verdict::Established,
                interrupt_kind: None,
                summary: format!(
                    "{}: computed {} Pareto-optimal repair scope(s) × observation plan(s)",
                    ch.qname,
                    candidates.len()
                ),
                findings,
                candidates,
                missing_slots: Vec::new(),
                next_actions: Vec::new(),
                scope_kind: ProofScopeKind::ExactAlgebraicModel,
                backends_used: vec![BackendKind::RepairObs],
                applicability_satisfied: true,
                bounded: false,
                vacuously_true_empty_fiber: false,
                reevaluation_verified: reeval_verified,
                caveat:
                    "exact scope × observation cost Pareto frontier (conservation/SNF/overwrite)"
                        .to_owned(),
                applicability_checks: checks,
                certificates: certs,
                reevaluation_doc: reeval_doc,
                inputs_doc,
            },
        ),
        ShVerdict::Refuted => finalize_compute_outcome(
            ctx,
            cache_key,
            ComputeOutcomeArgs {
                command: "solve",
                canonical_args: canon,
                verdict: Verdict::Refuted,
                interrupt_kind: None,
                summary: format!(
                    "{}: provided observations are insufficient for concrete repair optimization",
                    ch.qname
                ),
                findings,
                candidates,
                missing_slots: Vec::new(),
                next_actions: vec![NextAction::AskHuman {
                    gate: HumanGate::ReviewConstraintsOrScope,
                    options: vec!["add_observe_cost".to_owned(), "widen_allow".to_owned()],
                    reason: "add integer/linear observation queries or widen allowed repair scope"
                        .to_owned(),
                }],
                scope_kind: ProofScopeKind::ExactAlgebraicModel,
                backends_used: vec![BackendKind::RepairObs],
                applicability_satisfied: true,
                bounded: false,
                vacuously_true_empty_fiber: false,
                reevaluation_verified: reeval_verified,
                caveat: "verified observation-sufficiency refutation pair extracted".to_owned(),
                applicability_checks: checks,
                certificates: certs,
                reevaluation_doc: reeval_doc,
                inputs_doc,
            },
        ),
        ShVerdict::Undetermined(reason) => {
            let (code, detail, acts) = map_silence_reason(reason);
            finalize_opt_undet(OptUndetArgs {
                ctx,
                snap_id,
                canon,
                cache_key,
                ch,
                code,
                detail,
                missing_slots: BTreeSet::new(),
                acts,
                inputs_doc,
            })
        }
    }
}

struct QueryCollectCtx<'a> {
    ctx: &'a CompileCtx<'a>,
    ch: &'a IrChange,
    prob: &'a LoweredSolveProblem,
    input_slots: &'a [(String, String)],
    input_idx_map: &'a BTreeMap<(String, String), usize>,
    input_vars: &'a [String],
    default_origin: &'a SourceRef,
    zero: &'a ScalarLit,
    one: &'a ScalarLit,
}

fn collect_optimize_queries(
    qc: &QueryCollectCtx<'_>,
) -> Result<Vec<OverwriteQuerySpec>, OptimizeLowerErr> {
    let snap = &qc.ctx.ir.object_model.snapshots[&qc.prob.snapshot_id];
    let n = qc.input_slots.len();
    let mut queries = Vec::new();
    let mut seen_ids = BTreeSet::new();

    enum ObsQuerySource<'a> {
        Expr(
            &'a Expr,
            Vec<(String, archsig_lang::check::schema::ResolvedType)>,
        ),
        View(&'a archsig_ir::IrView),
    }

    let mut raw_obs: Vec<(ObsQuerySource<'_>, IrRat, String)> = Vec::new();
    for cl in &qc.ch.raw_ast.clauses {
        if let ChangeClause::ObserveCost { expr, cost, .. } = cl {
            raw_obs.push((
                ObsQuerySource::Expr(expr, qc.ch.params.clone()),
                lower_rat_or_int(cost),
                qc.ch.module.clone(),
            ));
        }
    }
    for ex in qc.ctx.ir.visibility_cover.exposes.values() {
        if ex.module != qc.ch.module {
            continue;
        }
        for ec in &ex.raw_ast.clauses {
            if let ExposeClause::ObserveCost { expr, cost, .. } = ec {
                raw_obs.push((
                    ObsQuerySource::Expr(expr, ex.params.clone()),
                    lower_rat_or_int(cost),
                    ex.module.clone(),
                ));
            }
        }
    }
    for vw in qc.ctx.ir.visibility_cover.views.values() {
        if vw.module == qc.ch.module
            && let Some(cost) = &vw.observe_cost
        {
            raw_obs.push((ObsQuerySource::View(vw), cost.clone(), vw.module.clone()));
        }
    }

    let mut covered_single_slots = BTreeSet::new();
    for (qi, (src, cost_rat, mod_name)) in raw_obs.into_iter().enumerate() {
        let rat_cost =
            Rat::new(cost_rat.num, cost_rat.den).unwrap_or_else(|| Rat::from_int(BigInt::from(1)));
        let (body_expr, params, qkind_prefix) = match src {
            ObsQuerySource::Expr(e, ps) => (e, ps, "obs"),
            ObsQuerySource::View(vw) => (&vw.raw_ast.body, vw.params.clone(), "obs_view"),
        };
        let ent_params: Vec<_> = params
            .into_iter()
            .filter(|(_, ty)| crate::solve_lower_expr::entity_or_arrow_qname(ty).is_some())
            .collect();
        let tuples = match crate::solve_lower::resolve_entity_tuples(
            &qc.prob.snapshot_id,
            snap,
            &ent_params,
            &qc.prob.explicit_bindings,
            qc.ctx.ir.limits.max_enum_points,
        ) {
            Ok(t) => t,
            Err(EntityTupleError::LimitExceeded { max_pts, actual }) => {
                return Err(OptimizeLowerErr {
                    code: UndeterminedCode::ResourceLimitExceeded,
                    detail: format!(
                        "observation query entity tuple count {actual} exceeds max_enum_points={max_pts}"
                    ),
                    missing_slots: BTreeSet::new(),
                    limit_hint: Some(("max_enum_points", max_pts as u64, actual as u64)),
                });
            }
            Err(EntityTupleError::Usage(_)) => continue,
        };

        for (ti, tup) in tuples.iter().enumerate() {
            let mut field_vars = BTreeMap::new();
            for (pname, sid) in tup {
                let Some(subj) = snap.subjects.get(sid) else {
                    continue;
                };
                for fname in subj.fields.keys() {
                    if let Some(&idx) = qc.input_idx_map.get(&(sid.clone(), fname.clone())) {
                        field_vars.insert(
                            (pname.clone(), fname.clone()),
                            PolyExpr::param(&qc.input_vars[idx]),
                        );
                    }
                }
            }
            let env = PolyLowerEnv {
                ir: qc.ctx.ir,
                snapshot_id: Some(&qc.prob.snapshot_id),
                module_name: &mod_name,
                domain: qc.prob.domain.clone(),
                var_polys: BTreeMap::new(),
                entity_params: tup.keys().cloned().collect(),
                field_vars,
                post_field_vars: BTreeMap::new(),
                arg_vars: BTreeMap::new(),
            };
            if let ExprKind::Rem {
                expr: inner,
                modulus,
            } = &body_expr.kind
            {
                if !matches!(qc.prob.domain, CoeffDomain::Z) {
                    return Err((
                        UndeterminedCode::UnsupportedCoeffRing,
                        "`rem(...)` observation query requires integer domain Z".to_owned(),
                    )
                        .into());
                }
                if let Ok(poly) = expr_to_poly(inner, &env, 0)
                    && let Ok((row_lits, _)) =
                        poly_to_affine_row(&poly, qc.input_vars, &qc.prob.domain)
                {
                    let coeffs: Vec<BigInt> = row_lits.iter().map(lit_to_z_lossless).collect();
                    if coeffs.iter().any(|c| c != &BigInt::zero()) {
                        let qid = format!("{qkind_prefix}_rem_{qi}_t{ti}");
                        if seen_ids.insert(qid.clone()) {
                            queries.push(OverwriteQuerySpec {
                                id: qid,
                                kind: OverwriteQueryKind::Residue {
                                    coeffs,
                                    modulus: BigInt::from(modulus.clone()),
                                },
                                cost: rat_cost.clone(),
                                origin: qc.default_origin.clone(),
                            });
                        }
                        continue;
                    }
                }
            }
            if let Ok(poly) = expr_to_poly(body_expr, &env, 0)
                && let Ok((row_lits, _)) = poly_to_affine_row(&poly, qc.input_vars, &qc.prob.domain)
                && row_lits.iter().any(|c| !is_zero_lit(c))
            {
                let qid = format!("{qkind_prefix}_lin_{qi}_t{ti}");
                if seen_ids.insert(qid.clone()) {
                    let nz: Vec<usize> = row_lits
                        .iter()
                        .enumerate()
                        .filter_map(|(idx, c)| (!is_zero_lit(c)).then_some(idx))
                        .collect();
                    if let [only_idx] = nz.as_slice() {
                        covered_single_slots.insert(*only_idx);
                    }
                    queries.push(OverwriteQuerySpec {
                        id: qid,
                        kind: OverwriteQueryKind::Linear { coeffs: row_lits },
                        cost: rat_cost.clone(),
                        origin: qc.default_origin.clone(),
                    });
                }
            }
        }
    }

    for (idx, (sid, fname)) in qc.input_slots.iter().enumerate() {
        if covered_single_slots.contains(&idx) {
            continue;
        }
        let mut coeffs = vec![qc.zero.clone(); n];
        coeffs[idx] = qc.one.clone();
        let qid = format!("obs_{}_{}", sanitize_ident(sid), sanitize_ident(fname));
        if seen_ids.insert(qid.clone()) {
            queries.push(OverwriteQuerySpec {
                id: qid,
                kind: OverwriteQueryKind::Linear { coeffs },
                cost: Rat::from_int(BigInt::from(1)),
                origin: qc.default_origin.clone(),
            });
        }
    }

    Ok(queries)
}

fn verify_pareto_front_at_v0(
    ctx: &CompileCtx<'_>,
    prob: &LoweredSolveProblem,
    model: &SymbolicOptimizeModel,
    pareto_scope_edges: &[(String, Vec<String>)],
) -> (bool, WireJson) {
    let domain = &prob.domain;
    let k = prob.allow_slots.len();
    let n = model.input_slots.len();
    let input_vars: Vec<String> = (0..n).map(|c| format!("__opt_in_{c}")).collect();
    let in_param_map: BTreeMap<String, ScalarLit> = input_vars
        .into_iter()
        .zip(model.v0_lits.iter().cloned())
        .collect();

    let mut checked_scopes = Vec::new();
    let mut all_ok = true;

    for (scope_id, active_edges) in pareto_scope_edges {
        let active_set: BTreeSet<&str> = active_edges.iter().map(String::as_str).collect();
        let active_indices: Vec<usize> = (0..k)
            .filter(|&j| active_set.contains(model.edge_ids[j].as_str()))
            .collect();
        let active_w_names: Vec<String> = active_indices
            .iter()
            .map(|&j| model.w_vars[j].clone())
            .collect();
        let mut fixed_map = in_param_map.clone();
        for j in 0..k {
            if !active_set.contains(model.edge_ids[j].as_str()) {
                let slot = &prob.allow_slots[j];
                let slot_key = (slot.subject_id.clone(), slot.field_name.clone());
                let v_lit = model
                    .input_slots
                    .iter()
                    .position(|s| s == &slot_key)
                    .map_or_else(
                        || zero_lit(domain).unwrap_or_else(|_| ScalarLit::int(0)),
                        |c| model.v0_lits[c].clone(),
                    );
                fixed_map.insert(model.w_vars[j].clone(), v_lit);
            }
        }

        match solve_concrete_slot_point(
            ctx,
            prob,
            model,
            &active_indices,
            &active_w_names,
            &fixed_map,
        ) {
            Ok(Some(full_w)) => {
                let Some(param_lits) = recover_search_params_from_w(prob, model, &full_w) else {
                    all_ok = false;
                    checked_scopes.push(WireJson::obj([
                        ("scope_id", WireJson::Str(scope_id.clone())),
                        ("v0_solvable", WireJson::Bool(true)),
                        ("reevaluation_verified", WireJson::Bool(false)),
                        (
                            "detail",
                            WireJson::Str(
                                "failed to invert slot point back to search parameters".to_owned(),
                            ),
                        ),
                    ]));
                    continue;
                };
                match restore_and_reeval_candidate(ctx, prob, 0, &param_lits) {
                    Ok(cand) if cand.reeval_ok => {
                        checked_scopes.push(WireJson::obj([
                            ("scope_id", WireJson::Str(scope_id.clone())),
                            ("v0_solvable", WireJson::Bool(true)),
                            ("reevaluation_verified", WireJson::Bool(true)),
                        ]));
                    }
                    Ok(cand) => {
                        all_ok = false;
                        checked_scopes.push(WireJson::obj([
                            ("scope_id", WireJson::Str(scope_id.clone())),
                            ("v0_solvable", WireJson::Bool(true)),
                            ("reevaluation_verified", WireJson::Bool(false)),
                            ("detail", WireJson::Str(cand.detail_msg)),
                        ]));
                    }
                    Err(e) => {
                        all_ok = false;
                        checked_scopes.push(WireJson::obj([
                            ("scope_id", WireJson::Str(scope_id.clone())),
                            ("reevaluation_verified", WireJson::Bool(false)),
                            ("detail", WireJson::Str(eval_err_to_ir(e).message)),
                        ]));
                    }
                }
            }
            Ok(None) => {
                checked_scopes.push(WireJson::obj([
                    ("scope_id", WireJson::Str(scope_id.clone())),
                    ("v0_solvable", WireJson::Bool(false)),
                    ("reevaluation_verified", WireJson::Bool(true)),
                ]));
            }
            Err(_) => {
                all_ok = false;
                checked_scopes.push(WireJson::obj([
                    ("scope_id", WireJson::Str(scope_id.clone())),
                    ("reevaluation_verified", WireJson::Bool(false)),
                ]));
            }
        }
    }

    (
        all_ok,
        WireJson::obj([
            ("checked", WireJson::Bool(all_ok)),
            ("scopes", WireJson::Arr(checked_scopes)),
        ]),
    )
}

fn solve_concrete_slot_point(
    ctx: &CompileCtx<'_>,
    prob: &LoweredSolveProblem,
    model: &SymbolicOptimizeModel,
    active_indices: &[usize],
    active_w_names: &[String],
    fixed_map: &BTreeMap<String, ScalarLit>,
) -> Result<Option<Vec<ScalarLit>>, String> {
    let k = prob.allow_slots.len();
    let domain = &prob.domain;
    let mut full_w = vec![zero_lit(domain).map_err(|(_, d)| d)?; k];
    for (j, slot_w) in full_w.iter_mut().enumerate().take(k) {
        if let Some(v) = fixed_map.get(&model.w_vars[j]) {
            *slot_w = v.clone();
        }
    }
    let subst_eqs: Vec<PolyExpr> = model
        .eqs_w
        .iter()
        .map(|p| subst_map_lits(p, fixed_map))
        .collect();

    if active_indices.is_empty() {
        for eq in &subst_eqs {
            let val = crate::solve_restore::eval_poly_expr_at(eq, &BTreeMap::new(), domain)?;
            if !is_zero_lit(&val) {
                return Ok(None);
            }
        }
        return Ok(Some(full_w));
    }

    let m = subst_eqs.len();
    let active_k = active_indices.len();
    match domain {
        CoeffDomain::Z => {
            let mut mat = Vec::with_capacity(m);
            let mut rhs = Vec::with_capacity(m);
            for eq in &subst_eqs {
                let (r, b) =
                    poly_to_affine_row(eq, active_w_names, domain).map_err(|e| e.message())?;
                mat.push(r.iter().map(lit_to_z_lossless).collect());
                rhs.push(lit_to_z_lossless(&b));
            }
            if let Ok(Ok(AffineSolutionZ::Consistent { particular, .. })) =
                run_shigure_guarded(ctx.ir, ctx.control, || solve_affine_z(&mat, &rhs, active_k))
            {
                for (&orig_j, val) in active_indices.iter().zip(particular) {
                    full_w[orig_j] = ScalarLit::int(val);
                }
                return Ok(Some(full_w));
            }
            Ok(None)
        }
        CoeffDomain::Q => {
            let mut mat = Vec::with_capacity(m);
            let mut rhs = Vec::with_capacity(m);
            for eq in &subst_eqs {
                let (r, b) =
                    poly_to_affine_row(eq, active_w_names, domain).map_err(|e| e.message())?;
                mat.push(r.iter().map(lit_to_rat_lossless).collect());
                rhs.push(lit_to_rat_lossless(&b));
            }
            if let Ok(Ok(AffineSolutionQ::Consistent { particular, .. })) =
                run_shigure_guarded(ctx.ir, ctx.control, || solve_affine_q(&mat, &rhs, active_k))
            {
                for (&orig_j, val) in active_indices.iter().zip(particular) {
                    full_w[orig_j] = ScalarLit::rat(val.num().clone(), val.den().clone())
                        .ok_or_else(|| "invalid rat".to_owned())?;
                }
                return Ok(Some(full_w));
            }
            Ok(None)
        }
        CoeffDomain::Fp(p) => {
            let Some(z) = FpElem::zero(p.clone()) else {
                return Err("invalid prime modulus".to_owned());
            };
            let mut mat = Vec::with_capacity(m);
            let mut rhs = Vec::with_capacity(m);
            for eq in &subst_eqs {
                let (r, b) =
                    poly_to_affine_row(eq, active_w_names, domain).map_err(|e| e.message())?;
                mat.push(
                    r.iter()
                        .map(|l| lit_to_fp_lossless(l, p))
                        .collect::<Result<Vec<_>, _>>()?,
                );
                rhs.push(lit_to_fp_lossless(&b, p)?);
            }
            if let Ok(Ok(AffineSolutionField::Consistent { particular, .. })) =
                run_shigure_guarded(ctx.ir, ctx.control, || {
                    solve_affine_field(&mat, &rhs, active_k, &z)
                })
            {
                for (&orig_j, val) in active_indices.iter().zip(particular) {
                    full_w[orig_j] = ScalarLit::fp(BigInt::from(val.value().clone()), p.clone())
                        .ok_or_else(|| "invalid fp".to_owned())?;
                }
                return Ok(Some(full_w));
            }
            Ok(None)
        }
    }
}

struct OptUndetArgs<'a> {
    ctx: &'a CompileCtx<'a>,
    snap_id: &'a str,
    canon: &'a str,
    cache_key: Option<&'a CommandCacheKey>,
    ch: &'a IrChange,
    code: UndeterminedCode,
    detail: String,
    missing_slots: BTreeSet<archsig_eval::SlotKey>,
    acts: Vec<NextAction>,
    inputs_doc: WireJson,
}

fn recover_search_params_from_w(
    prob: &LoweredSolveProblem,
    model: &SymbolicOptimizeModel,
    full_w: &[ScalarLit],
) -> Option<BTreeMap<String, ScalarLit>> {
    let domain = &prob.domain;
    let k = prob.allow_slots.len();
    let n = model.v0_lits.len();
    let mut param_lits = BTreeMap::new();
    for (j, fw) in full_w.iter().enumerate().take(k) {
        let mut u_val = model.u0_vec[j].clone();
        for c in 0..n {
            let prod = mul_lits_pub(&model.u_in_mat[j][c], &model.v0_lits[c], domain).ok()?;
            u_val = add_lits(&u_val, &prod, domain).ok()?;
        }
        let delta = sub_lit(fw, &u_val, domain).ok()?;
        let (pname, coeff_c) = &model.slot_param_scales[j];
        let z_val = div_lit(&delta, coeff_c, domain).ok()?;
        param_lits.insert(pname.clone(), z_val);
    }
    Some(param_lits)
}

fn undet_actions_for_opt(
    ir: &archsig_ir::UnifiedIr,
    snap_id: &str,
    code: UndeterminedCode,
    detail: &str,
    limit_hint: Option<(&'static str, u64, u64)>,
) -> Vec<NextAction> {
    if code == UndeterminedCode::UnobservedDependency {
        return vec![NextAction::RunCommand {
            command: format!("archsig plan-obs --snapshot {snap_id}"),
            reason: "unobserved slots block optimization".to_owned(),
        }];
    }
    if let Some((name, cur, obs)) = limit_hint {
        return vec![build_adjust_limit_action(name, cur, obs)];
    }
    build_limit_actions_from_code(ir, code, detail)
}

fn finalize_opt_undet(args: OptUndetArgs<'_>) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    let OptUndetArgs {
        ctx,
        snap_id,
        canon,
        cache_key,
        ch,
        code,
        detail,
        missing_slots,
        acts,
        inputs_doc,
    } = args;
    let mslots = slot_keys_to_missing_slots(ctx.ir, snap_id, &missing_slots);
    finalize_compute_outcome(
        ctx,
        cache_key,
        ComputeOutcomeArgs {
            command: "solve",
            canonical_args: canon,
            verdict: Verdict::Undetermined,
            interrupt_kind: None,
            summary: detail.clone(),
            findings: vec![Finding {
                id: "f_opt_undet".to_owned(),
                kind: FindingKind::UndeterminedReason,
                severity: Severity::Blocking,
                code: code.as_str().to_owned(),
                title: detail,
                detail: WireJson::obj([("change", WireJson::Str(ch.qname.clone()))]),
                locations: Vec::new(),
            }],
            candidates: Vec::new(),
            missing_slots: mslots,
            next_actions: acts,
            scope_kind: ProofScopeKind::ExactAlgebraicModel,
            backends_used: vec![BackendKind::RepairObs],
            applicability_satisfied: false,
            bounded: false,
            vacuously_true_empty_fiber: false,
            reevaluation_verified: false,
            caveat: "repair optimization applicability condition failed".to_owned(),
            applicability_checks: Vec::new(),
            certificates: BTreeMap::new(),
            reevaluation_doc: WireJson::obj([("checked", WireJson::Bool(false))]),
            inputs_doc,
        },
    )
}
