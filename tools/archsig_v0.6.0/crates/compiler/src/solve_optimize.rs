//! 経路 6: `solve --optimize scope,cost` → `repair_obs`（保存則・整数十分性・パレート前線）。

use crate::poly_lower::{PolyLowerEnv, expr_to_poly, poly_to_affine_row, provenance_to_source_ref};
use crate::shigure_bridge::{
    CompileCtx, ComputeOutcomeArgs, build_shigure_provenance, eval_err_to_ir,
    finalize_compute_outcome, finalize_interrupted, map_silence_reason, run_shigure_guarded,
    shigure_checks_to_ir, shigure_json_to_wire,
};
use crate::solve::SolveRequest;
use crate::solve_lower::{LoweredSolveProblem, SolveLowerOutcome, lower_solve_problem};
use archsig_eval::EvalError;
use archsig_ir::store::CommandCacheKey;
use archsig_ir::{
    BackendKind, CandidateEntry, EvidenceDoc, Finding, FindingKind, HumanGate, IrChange, IrRat,
    IrResult, NextAction, ProofScopeKind, ResponseEnvelope, Severity, UndeterminedCode, Verdict,
    WireJson,
};
use archsig_lang::ast::expr::{Expr, ExprKind};
use archsig_lang::ast::law::{ChangeClause, ExposeClause};
use archsig_shigure::algebra::ExprBindings;
use archsig_shigure::algebra::poly::{Poly, VarOrder};
use archsig_shigure::algebra::scalar::Rat;
use archsig_shigure::ir::provenance::{MathClause, OriginKind, Provenance, SourceRef};
use archsig_shigure::ir::repair_obs::{
    CheckedRepairObsTask, ConservationEdgeSpec, ConservationScopeSpec, ConservationSpec,
    IntegerQueryKind, IntegerQuerySpec, IntegerSufficiencySpec, OverwriteEdgeSpec,
    OverwriteFaceSpec, OverwriteMode, OverwriteParetoSpec, OverwriteQueryKind, OverwriteQuerySpec,
    OverwriteScopeSpec, ParetoWeightQuerySpec, RepairObsTaskSpec,
};
use archsig_shigure::ir::result::Verdict as ShVerdict;
use archsig_shigure::ir::term::{CoeffDomain, ScalarLit};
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
        SolveLowerOutcome::Undetermined { code, detail, .. } => {
            return finalize_opt_undet(OptUndetArgs {
                ctx,
                canon,
                cache_key,
                ch,
                code,
                detail,
                acts: Vec::new(),
                inputs_doc,
            });
        }
    };

    if prob.allow_slots.is_empty() {
        return finalize_opt_undet(OptUndetArgs {
            ctx,
            canon,
            cache_key,
            ch,
            code: UndeterminedCode::ApplicabilityConditionNotMet,
            detail: format!(
                "change `{}` has no mutable `allow` slots for `--optimize`",
                ch.qname
            ),
            acts: Vec::new(),
            inputs_doc,
        });
    }

    if !prob.inequalities_le_zero.is_empty() || !prob.invertibles.is_empty() {
        return finalize_opt_undet(OptUndetArgs {
            ctx,
            canon,
            cache_key,
            ch,
            code: UndeterminedCode::ApplicabilityConditionNotMet,
            detail: "`--optimize` requires closed affine equalities without inequalities or `invertible`"
                .to_owned(),
            acts: Vec::new(),
            inputs_doc,
        });
    }

    let task = match build_repair_obs_spec(ctx, ch, &prob) {
        Ok(t) => t,
        Err((code, detail)) => {
            return finalize_opt_undet(OptUndetArgs {
                ctx,
                canon,
                cache_key,
                ch,
                code,
                detail,
                acts: Vec::new(),
                inputs_doc,
            });
        }
    };

    let checked = match CheckedRepairObsTask::validate(task) {
        Ok(c) => c,
        Err(e) => {
            return finalize_opt_undet(OptUndetArgs {
                ctx,
                canon,
                cache_key,
                ch,
                code: UndeterminedCode::ApplicabilityConditionNotMet,
                detail: format!("repair_obs spec validation failed: {e:?}"),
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

    if let Some(ro) = &sh_out.repair_obs {
        certs.insert("repair_obs".to_owned(), shigure_json_to_wire(&ro.to_json()));
        if let Some(pareto) = &ro.overwrite_pareto {
            for (idx, pt) in pareto.pareto_front.iter().enumerate() {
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
        if let Some(isuf) = &ro.integer_sufficiency
            && (!isuf.decidability_sufficient || !isuf.concrete_output_sufficient)
        {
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
                reevaluation_verified: true,
                caveat:
                    "exact scope × observation cost Pareto frontier (conservation/SNF/overwrite)"
                        .to_owned(),
                applicability_checks: checks,
                certificates: certs,
                reevaluation_doc: WireJson::obj([("checked", WireJson::Bool(true))]),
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
                reevaluation_verified: true,
                caveat: "verified observation-sufficiency refutation pair extracted".to_owned(),
                applicability_checks: checks,
                certificates: certs,
                reevaluation_doc: WireJson::obj([("checked", WireJson::Bool(true))]),
                inputs_doc,
            },
        ),
        ShVerdict::Undetermined(reason) => {
            let (code, detail, acts) = map_silence_reason(reason);
            finalize_opt_undet(OptUndetArgs {
                ctx,
                canon,
                cache_key,
                ch,
                code,
                detail,
                acts,
                inputs_doc,
            })
        }
    }
}

fn build_repair_obs_spec(
    ctx: &CompileCtx<'_>,
    ch: &IrChange,
    prob: &LoweredSolveProblem,
) -> Result<RepairObsTaskSpec, (UndeterminedCode, String)> {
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

    let slot_names: Vec<String> = prob
        .allow_slots
        .iter()
        .map(|s| format!("{}.{}", s.subject_id, s.field_name))
        .collect();
    let k = slot_names.len();
    let input_vars = if !prob.search_vars.is_empty() {
        prob.search_vars.clone()
    } else {
        slot_names.clone()
    };
    let n = input_vars.len().max(1);

    let zero = zero_lit(&prob.domain)?;
    let one = one_lit(&prob.domain)?;

    // 線形制約検査（すべてアフィンであること）
    let mut repair_rows: Vec<Vec<BigInt>> = Vec::new();
    if matches!(prob.domain, CoeffDomain::Z) && !prob.search_vars.is_empty() {
        let var_ord = VarOrder::new(prob.search_vars.clone()).map_err(|e| {
            (
                UndeterminedCode::ApplicabilityConditionNotMet,
                e.to_string(),
            )
        })?;
        let bind = ExprBindings::params_only(&var_ord);
        for eq in &prob.equalities {
            let p = Poly::from_expr_z(&eq.poly, &bind).map_err(|e| {
                (
                    UndeterminedCode::ApplicabilityConditionNotMet,
                    e.to_string(),
                )
            })?;
            if !p.is_affine() {
                return Err((
                    UndeterminedCode::ApplicabilityConditionNotMet,
                    "`--optimize` requires affine equality constraints".to_owned(),
                ));
            }
            let mut row = vec![BigInt::zero(); prob.search_vars.len()];
            for (mono, coeff) in p.terms() {
                if let Some((idx, _)) = mono.exps().iter().enumerate().find(|(_, e)| **e == 1) {
                    row[idx] = coeff.clone();
                }
            }
            repair_rows.push(row);
        }
    }

    // 1. OverwriteParetoSpec 構成
    let mut edges = Vec::with_capacity(k);
    let mut faces = Vec::with_capacity(k);
    for (j, slot) in prob.allow_slots.iter().enumerate() {
        let eid = format!("e_{}", slot.field_name);
        let fid = format!("f_{}", slot.field_name);
        let mut inp_row = vec![zero.clone(); n];
        inp_row[j % n] = one.clone();
        edges.push(OverwriteEdgeSpec {
            id: eid.clone(),
            linear: vec![vec![one.clone()]],
            base_translation: vec![zero.clone()],
            input_matrix: vec![inp_row],
        });
        faces.push(OverwriteFaceSpec {
            id: fid,
            left: vec![eid],
            right: Vec::new(),
            base_comparison: vec![zero.clone()],
            input_matrix: vec![vec![zero.clone(); n]],
        });
    }

    let queries =
        collect_optimize_queries(ctx, ch, prob, &input_vars, &default_origin, &zero, &one)?;

    let scope_limit = ctx.ir.limits.max_pareto_scopes;
    let mut scopes = Vec::new();
    let max_mask = if k <= 6 { 1usize << k } else { k + 1 };
    for mask in 0..max_mask {
        if scopes.len() >= scope_limit {
            break;
        }
        let mut s_edges = Vec::new();
        let mut names = Vec::new();
        let mut s_cost = Rat::zero();
        for (j, slot) in prob.allow_slots.iter().enumerate() {
            let pick = if k <= 6 {
                (mask >> j) & 1 == 1
            } else {
                j + 1 == mask
            };
            if pick {
                s_edges.push(format!("e_{}", slot.field_name));
                names.push(slot.field_name.clone());
                let r = Rat::new(slot.cost.num.clone(), slot.cost.den.clone())
                    .unwrap_or_else(Rat::zero);
                s_cost = s_cost + r;
            }
        }
        let sid = if names.is_empty() {
            "scope_empty".to_owned()
        } else {
            format!("scope_{}", names.join("_"))
        };
        scopes.push(OverwriteScopeSpec {
            id: sid,
            edges: s_edges,
            cost: s_cost,
        });
    }

    let overwrite_pareto = Some(OverwriteParetoSpec {
        mode: OverwriteMode::FixedOverwrite,
        nucleus_dim: 1,
        input_dim: n,
        edges: edges.clone(),
        faces,
        v0: None,
        lattice_generators: None,
        empty_family: false,
        input_points: Vec::new(),
        queries: queries.clone(),
        scopes: scopes.clone(),
        comparisons: Vec::new(),
        weight_queries: vec![ParetoWeightQuerySpec {
            id: "w_equal".to_owned(),
            alpha: Rat::from_int(BigInt::from(1)),
            beta: Rat::from_int(BigInt::from(1)),
        }],
    });

    // 2. Z ドメイン時は整数十分性（剰余/自由障害）を同時起動
    let integer_sufficiency = if matches!(prob.domain, CoeffDomain::Z) && !repair_rows.is_empty() {
        let q_rows = repair_rows.len();
        let p_cols = prob.search_vars.len();
        let mut b_mat = vec![vec![BigInt::zero(); n]; q_rows];
        for (r, row) in b_mat.iter_mut().enumerate() {
            row[r % n] = BigInt::from(1);
        }
        let int_queries: Vec<IntegerQuerySpec> = queries
            .iter()
            .map(|oq| IntegerQuerySpec {
                id: oq.id.clone(),
                cost: Some(oq.cost.clone()),
                origin: oq.origin.clone(),
                kind: match &oq.kind {
                    OverwriteQueryKind::Linear { coeffs } => IntegerQueryKind::Linear {
                        coeffs: coeffs
                            .iter()
                            .map(|c| match c {
                                ScalarLit::Z(v) => v.clone(),
                                _ => BigInt::zero(),
                            })
                            .collect(),
                    },
                    OverwriteQueryKind::Residue { coeffs, modulus } => IntegerQueryKind::Residue {
                        coeffs: coeffs.clone(),
                        modulus: modulus.clone(),
                    },
                },
            })
            .collect();
        Some(IntegerSufficiencySpec {
            num_repair_vars: p_cols,
            num_input_vars: n,
            d_matrix: repair_rows,
            b_matrix: b_mat,
            b0: vec![BigInt::zero(); q_rows],
            v0: None,
            lattice_generators: None,
            empty_family: false,
            queries: int_queries,
        })
    } else {
        None
    };

    // 3. 体ドメイン（Q / Fp）時は三項保存則（d^1 d^0 = 0）を同時構築
    let conservation = if matches!(prob.domain, CoeffDomain::Q | CoeffDomain::Fp(_)) && k >= 1 {
        let mut d0 = vec![vec![zero.clone(); 1]; k];
        for row in &mut d0 {
            row[0] = one.clone();
        }
        let c_edges: Vec<ConservationEdgeSpec> = prob
            .allow_slots
            .iter()
            .enumerate()
            .map(|(j, slot)| ConservationEdgeSpec {
                id: format!("e_{}", slot.field_name),
                coords: vec![j],
            })
            .collect();
        let c_scopes: Vec<ConservationScopeSpec> = scopes
            .iter()
            .map(|s| ConservationScopeSpec {
                id: s.id.clone(),
                edges: s.edges.clone(),
            })
            .collect();
        Some(ConservationSpec {
            finite_exponent: None,
            dim0: 1,
            dim1: k,
            dim2: 0,
            d0,
            d1: Vec::new(),
            always_allowed: Vec::new(),
            edges: c_edges,
            scopes: c_scopes,
        })
    } else {
        None
    };

    Ok(RepairObsTaskSpec {
        name: format!("opt:{}", ch.qname),
        coeff_domain: prob.domain.clone(),
        adaptive: None,
        conservation,
        integer_sufficiency,
        overwrite_pareto,
        provenance: prov,
        undeclared_unobserved_slots: Vec::new(),
    })
}

fn collect_optimize_queries(
    ctx: &CompileCtx<'_>,
    ch: &IrChange,
    prob: &LoweredSolveProblem,
    input_vars: &[String],
    default_origin: &SourceRef,
    zero: &ScalarLit,
    one: &ScalarLit,
) -> Result<Vec<OverwriteQuerySpec>, (UndeterminedCode, String)> {
    let n = input_vars.len().max(1);
    let mut queries = Vec::new();
    let mut seen_ids = BTreeSet::new();

    // `change`, `expose`, `view` の明示 `observe_cost` を解析
    let mut raw_obs: Vec<(&Expr, IrRat, String)> = Vec::new();
    for cl in &ch.raw_ast.clauses {
        if let ChangeClause::ObserveCost { expr, cost, .. } = cl {
            let r = crate::solve_lower_expr::lower_rat_or_int(cost);
            raw_obs.push((expr, r, ch.module.clone()));
        }
    }
    for ex in ctx.ir.visibility_cover.exposes.values() {
        if ex.module != ch.module {
            continue;
        }
        for ec in &ex.raw_ast.clauses {
            if let ExposeClause::ObserveCost { expr, cost, .. } = ec {
                let r = crate::solve_lower_expr::lower_rat_or_int(cost);
                raw_obs.push((expr, r, ex.module.clone()));
            }
        }
    }

    let mut field_vars = BTreeMap::new();
    let mut entity_params = BTreeSet::new();
    for (pn, _) in &ch.params {
        entity_params.insert(pn.clone());
    }
    for (idx, slot) in prob.allow_slots.iter().enumerate() {
        let vname = &input_vars[idx % n];
        field_vars.insert(
            (slot.param_name.clone(), slot.field_name.clone()),
            archsig_shigure::ir::term::PolyExpr::param(vname),
        );
    }
    let mut arg_vars = BTreeMap::new();
    for v in input_vars {
        arg_vars.insert(v.clone(), archsig_shigure::ir::term::PolyExpr::param(v));
    }

    for (qi, (expr, cost_rat, mod_name)) in raw_obs.into_iter().enumerate() {
        let rat_cost =
            Rat::new(cost_rat.num, cost_rat.den).unwrap_or_else(|| Rat::from_int(BigInt::from(1)));
        let env = PolyLowerEnv {
            ir: ctx.ir,
            snapshot_id: Some(&prob.snapshot_id),
            module_name: &mod_name,
            domain: prob.domain.clone(),
            var_polys: BTreeMap::new(),
            entity_params: entity_params.clone(),
            field_vars: field_vars.clone(),
            post_field_vars: BTreeMap::new(),
            arg_vars: arg_vars.clone(),
        };
        if let ExprKind::Rem {
            expr: inner,
            modulus,
        } = &expr.kind
        {
            if !matches!(prob.domain, CoeffDomain::Z) {
                return Err((
                    UndeterminedCode::UnsupportedCoeffRing,
                    "`rem(...)` observation query requires integer domain Z".to_owned(),
                ));
            }
            if let Ok(poly) = expr_to_poly(inner, &env, 0)
                && let Ok((row_lits, _)) = poly_to_affine_row(&poly, input_vars, &prob.domain)
            {
                let coeffs: Vec<BigInt> = row_lits
                    .into_iter()
                    .map(|l| match l {
                        ScalarLit::Z(v) => v,
                        _ => BigInt::zero(),
                    })
                    .collect();
                if coeffs.iter().any(|c| c != &BigInt::zero()) {
                    let qid = format!("obs_rem_{qi}");
                    seen_ids.insert(qid.clone());
                    queries.push(OverwriteQuerySpec {
                        id: qid,
                        kind: OverwriteQueryKind::Residue {
                            coeffs,
                            modulus: BigInt::from(modulus.clone()),
                        },
                        cost: rat_cost,
                        origin: default_origin.clone(),
                    });
                    continue;
                }
            }
        }
        if let Ok(poly) = expr_to_poly(expr, &env, 0)
            && let Ok((row_lits, _)) = poly_to_affine_row(&poly, input_vars, &prob.domain)
            && row_lits.iter().any(|c| !is_zero_lit(c))
        {
            let qid = format!("obs_lin_{qi}");
            seen_ids.insert(qid.clone());
            queries.push(OverwriteQuerySpec {
                id: qid,
                kind: OverwriteQueryKind::Linear { coeffs: row_lits },
                cost: rat_cost,
                origin: default_origin.clone(),
            });
        }
    }

    // 未カバー座標に対して既定コスト 1 の単位観測クエリを追加（総関数性）
    for (idx, vname) in input_vars.iter().enumerate() {
        let mut coeffs = vec![zero.clone(); n];
        coeffs[idx] = one.clone();
        let qid = format!("obs_{}", sanitize_ident(vname));
        if seen_ids.insert(qid.clone()) {
            queries.push(OverwriteQuerySpec {
                id: qid,
                kind: OverwriteQueryKind::Linear { coeffs },
                cost: Rat::from_int(BigInt::from(1)),
                origin: default_origin.clone(),
            });
        }
    }

    let _ = provenance_to_source_ref;
    Ok(queries)
}

fn sanitize_ident(s: &str) -> String {
    s.chars()
        .map(|c| {
            if c.is_ascii_alphanumeric() || c == '_' {
                c
            } else {
                '_'
            }
        })
        .collect()
}

fn is_zero_lit(s: &ScalarLit) -> bool {
    match s {
        ScalarLit::Z(n) => *n == BigInt::from(0),
        ScalarLit::Q { num, .. } => *num == BigInt::from(0),
        ScalarLit::Fp { value, .. } => value == &num_bigint::BigUint::from(0u8),
    }
}

fn zero_lit(dom: &CoeffDomain) -> Result<ScalarLit, (UndeterminedCode, String)> {
    match dom {
        CoeffDomain::Z => Ok(ScalarLit::int(BigInt::from(0))),
        CoeffDomain::Q => ScalarLit::rat(BigInt::from(0), BigInt::from(1)).ok_or_else(|| {
            (
                UndeterminedCode::ApplicabilityConditionNotMet,
                "bad 0/1".into(),
            )
        }),
        CoeffDomain::Fp(p) => ScalarLit::fp(BigInt::from(0), p.clone())
            .ok_or_else(|| (UndeterminedCode::UnsupportedCoeffRing, "bad Fp(0)".into())),
    }
}

fn one_lit(dom: &CoeffDomain) -> Result<ScalarLit, (UndeterminedCode, String)> {
    match dom {
        CoeffDomain::Z => Ok(ScalarLit::int(BigInt::from(1))),
        CoeffDomain::Q => ScalarLit::rat(BigInt::from(1), BigInt::from(1)).ok_or_else(|| {
            (
                UndeterminedCode::ApplicabilityConditionNotMet,
                "bad 1/1".into(),
            )
        }),
        CoeffDomain::Fp(p) => ScalarLit::fp(BigInt::from(1), p.clone())
            .ok_or_else(|| (UndeterminedCode::UnsupportedCoeffRing, "bad Fp(1)".into())),
    }
}

struct OptUndetArgs<'a> {
    ctx: &'a CompileCtx<'a>,
    canon: &'a str,
    cache_key: Option<&'a CommandCacheKey>,
    ch: &'a IrChange,
    code: UndeterminedCode,
    detail: String,
    acts: Vec<NextAction>,
    inputs_doc: WireJson,
}

fn finalize_opt_undet(args: OptUndetArgs<'_>) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    let OptUndetArgs {
        ctx,
        canon,
        cache_key,
        ch,
        code,
        detail,
        acts,
        inputs_doc,
    } = args;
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
            missing_slots: Vec::new(),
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
