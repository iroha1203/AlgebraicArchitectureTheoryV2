//! `solve --optimize` の観測クエリ収集・具象点 `v0` 復元および元仕様再評価検算。

use crate::poly_lower::{PolyLowerEnv, PolyLowerError, expr_to_poly, poly_to_affine_row};
use crate::shigure_bridge::{CompileCtx, eval_err_to_ir, run_shigure_guarded};
use crate::solve::lower::{EntityTupleError, LoweredSolveProblem, resolve_entity_tuples};
use crate::solve::optimize_lower::{
    OptimizeLowerErr, SymbolicOptimizeModel, add_lits, div_lit, is_zero_lit, lit_to_rat_lossless,
    lit_to_z_lossless, lit_with_fp_ring, mul_lits_pub, sanitize_ident, sub_lit, subst_map_lits,
    zero_lit,
};
use crate::solve::restore::{eval_poly_expr_at_checked, restore_and_reeval_candidate};
use archsig_common::control::Signal;
use archsig_eval::{EvalError, SlotKey};
use archsig_ir::{
    IrChange, IrChangeClause, IrExposeClause, IrRat, ResourceLimitInfo, TypedExpr, TypedExprKind,
    UndeterminedCode, WireJson,
};
use archsig_shigure::algebra::artin::{AffineSolutionField, solve_affine_field};
use archsig_shigure::algebra::linear::{
    AffineSolutionQ, AffineSolutionZ, solve_affine_q, solve_affine_z,
};
use archsig_shigure::algebra::poly::AlgebraError;
use archsig_shigure::algebra::scalar::{FpElem, Rat};
use archsig_shigure::ir::provenance::SourceRef;
use archsig_shigure::ir::repair_obs::{OverwriteQueryKind, OverwriteQuerySpec};
use archsig_shigure::ir::term::{CoeffDomain, PolyExpr, ScalarLit};
use num_bigint::BigInt;
use num_traits::Zero;
use std::collections::{BTreeMap, BTreeSet};

pub(crate) struct QueryCollectCtx<'a> {
    pub(crate) ctx: &'a CompileCtx<'a>,
    pub(crate) ch: &'a IrChange,
    pub(crate) prob: &'a LoweredSolveProblem,
    pub(crate) input_slots: &'a [(String, String)],
    pub(crate) input_idx_map: &'a BTreeMap<(String, String), usize>,
    pub(crate) input_vars: &'a [String],
    pub(crate) default_origin: &'a SourceRef,
}

pub(crate) fn collect_optimize_queries(
    qc: &QueryCollectCtx<'_>,
) -> Result<Vec<OverwriteQuerySpec>, OptimizeLowerErr> {
    let snap = &qc.ctx.ir.object_model.snapshots[&qc.prob.snapshot_id];
    let n = qc.input_slots.len();
    let zero = zero_lit(&qc.prob.domain)?;
    let one = crate::solve::optimize_math::one_lit(&qc.prob.domain)?;
    let mut queries = Vec::new();
    let mut seen_ids = BTreeSet::new();

    enum ObsQuerySource<'a> {
        Expr(
            &'a TypedExpr,
            Vec<(String, archsig_lang::check::schema::ResolvedType)>,
        ),
        View(&'a archsig_ir::IrView),
    }

    let mut raw_obs: Vec<(ObsQuerySource<'_>, IrRat, String)> = Vec::new();
    for cl in &qc.ch.clauses {
        if let IrChangeClause::ObserveCost { expr, cost } = cl {
            raw_obs.push((
                ObsQuerySource::Expr(expr, qc.ch.params.clone()),
                cost.clone(),
                qc.ch.module.clone(),
            ));
        }
    }
    for ex in qc.ctx.ir.visibility_cover.exposes.values() {
        if ex.module != qc.ch.module {
            continue;
        }
        for ec in &ex.clauses {
            if let IrExposeClause::ObserveCost { expr, cost } = ec {
                raw_obs.push((
                    ObsQuerySource::Expr(expr, ex.params.clone()),
                    cost.clone(),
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
    for (qi, (src, cost_rat, _mod_name)) in raw_obs.into_iter().enumerate() {
        let (cost_num, cost_den) = cost_rat.into_parts();
        let rat_cost =
            Rat::new(cost_num, cost_den).unwrap_or_else(|| Rat::from_int(BigInt::from(1)));
        let (body_expr, params, qkind_prefix) = match src {
            ObsQuerySource::Expr(e, ps) => (e, ps, "obs"),
            ObsQuerySource::View(vw) => (&vw.body, vw.params.clone(), "obs_view"),
        };
        let ent_params: Vec<_> = params
            .into_iter()
            .filter(|(_, ty)| ty.target_qname().is_some())
            .collect();
        let tuples = match resolve_entity_tuples(
            &qc.prob.snapshot_id,
            snap,
            &ent_params,
            &qc.prob.explicit_bindings,
            qc.ctx.ir.limits.max_enum_points,
        ) {
            Ok(t) => t,
            Err(EntityTupleError::LimitExceeded { max_pts, actual }) => {
                return Err(OptimizeLowerErr::Undetermined {
                    code: UndeterminedCode::ResourceLimitExceeded,
                    detail: format!(
                        "observation query entity tuple count {actual} exceeds max_enum_points={max_pts}"
                    ),
                    missing_slots: BTreeSet::new(),
                    limit_info: Some(ResourceLimitInfo::new(
                        "max_enum_points",
                        max_pts as u64,
                        actual as u64,
                    )),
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
                domain: qc.prob.domain.clone(),
                var_polys: BTreeMap::new(),
                entity_params: tup.keys().cloned().collect(),
                field_vars,
                post_field_vars: BTreeMap::new(),
                arg_vars: BTreeMap::new(),
            };
            if let TypedExprKind::Rem {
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
                let poly_opt = match expr_to_poly(inner, &env, 0) {
                    Ok(poly) => match run_shigure_guarded(qc.ctx.ir, qc.ctx.control, || {
                        poly_to_affine_row(&poly, qc.input_vars, &qc.prob.domain)
                    }) {
                        Ok(Ok((row_lits, _))) => Some(row_lits),
                        Ok(Err(e)) => {
                            opt_poly_lower_err(&qc.prob.snapshot_id, e)?;
                            None
                        }
                        Err(e) => return Err(eval_err_to_opt_lower(e)),
                    },
                    Err(e) => {
                        opt_poly_lower_err(&qc.prob.snapshot_id, e)?;
                        None
                    }
                };
                if let Some(row_lits) = poly_opt {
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
            let lin_opt = match expr_to_poly(body_expr, &env, 0) {
                Ok(poly) => match run_shigure_guarded(qc.ctx.ir, qc.ctx.control, || {
                    poly_to_affine_row(&poly, qc.input_vars, &qc.prob.domain)
                }) {
                    Ok(Ok((row_lits, _))) => Some(row_lits),
                    Ok(Err(e)) => {
                        opt_poly_lower_err(&qc.prob.snapshot_id, e)?;
                        None
                    }
                    Err(e) => return Err(eval_err_to_opt_lower(e)),
                },
                Err(e) => {
                    opt_poly_lower_err(&qc.prob.snapshot_id, e)?;
                    None
                }
            };
            if let Some(row_lits) = lin_opt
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
        let mut coeffs = vec![zero.clone(); n];
        coeffs[idx] = one.clone();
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

fn eval_err_to_opt_lower(err: EvalError) -> OptimizeLowerErr {
    match err {
        EvalError::Interrupted { signal, detail } => {
            OptimizeLowerErr::Interrupted { signal, detail }
        }
        EvalError::Undetermined {
            code,
            limit_info,
            detail,
            missing_slots,
            ..
        } => OptimizeLowerErr::Undetermined {
            code,
            detail,
            missing_slots,
            limit_info,
        },
        other => OptimizeLowerErr::Undetermined {
            code: UndeterminedCode::ApplicabilityConditionNotMet,
            detail: other.to_string(),
            missing_slots: BTreeSet::new(),
            limit_info: None,
        },
    }
}

fn opt_poly_lower_err(snap_id: &str, err: PolyLowerError) -> Result<(), OptimizeLowerErr> {
    match err {
        PolyLowerError::Cancelled { signal, detail } => {
            Err(OptimizeLowerErr::Interrupted { signal, detail })
        }
        PolyLowerError::ResourceLimitExceeded { info, detail } => {
            Err(OptimizeLowerErr::Undetermined {
                code: UndeterminedCode::ResourceLimitExceeded,
                detail,
                missing_slots: BTreeSet::new(),
                limit_info: Some(info),
            })
        }
        PolyLowerError::Unobserved(raw) => {
            let missing_slots = crate::shigure_bridge::raw_slots_to_keys(Some(snap_id), &raw);
            Err(OptimizeLowerErr::Undetermined {
                code: UndeterminedCode::UnobservedDependency,
                detail: format!(
                    "unobserved slot(s) in optimize query: {}",
                    raw.into_iter().collect::<Vec<_>>().join(", ")
                ),
                missing_slots,
                limit_info: None,
            })
        }
        PolyLowerError::UnsupportedCoeffDomain(detail) => Err(OptimizeLowerErr::Undetermined {
            code: UndeterminedCode::UnsupportedCoeffRing,
            detail,
            missing_slots: BTreeSet::new(),
            limit_info: None,
        }),
        PolyLowerError::NonPolynomial(_)
        | PolyLowerError::EqualityExpected(_)
        | PolyLowerError::Nonlinear(_) => Ok(()),
    }
}

pub(crate) enum ParetoVerifyOutcome {
    Done {
        all_ok: bool,
        solvable_scopes: BTreeSet<String>,
        doc: WireJson,
    },
    Interrupted {
        signal: Signal,
        detail: String,
    },
    Undetermined {
        code: UndeterminedCode,
        limit_info: Option<ResourceLimitInfo>,
        detail: String,
        missing_slots: BTreeSet<SlotKey>,
    },
}

enum SlotPointResult {
    Solved(Vec<ScalarLit>),
    Infeasible,
    Interrupted {
        signal: Signal,
        detail: String,
    },
    Undetermined {
        code: UndeterminedCode,
        limit_info: Option<ResourceLimitInfo>,
        detail: String,
    },
    Error(String),
}

pub(crate) fn verify_pareto_front_at_v0(
    ctx: &CompileCtx<'_>,
    prob: &LoweredSolveProblem,
    model: &SymbolicOptimizeModel,
    pareto_scope_edges: &[(String, Vec<String>)],
) -> ParetoVerifyOutcome {
    let k = prob.allow_slots.len();
    let n = model.input_slots.len();
    let input_vars: Vec<String> = (0..n).map(|c| format!("__opt_in_{c}")).collect();
    let in_param_map: BTreeMap<String, ScalarLit> = input_vars
        .into_iter()
        .zip(model.v0_lits.iter().cloned())
        .collect();

    let mut checked_scopes = Vec::new();
    let mut solvable_scopes = BTreeSet::new();
    let mut all_ok = true;

    'scope_loop: for (scope_id, active_edges) in pareto_scope_edges {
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
                let Some(pos) = model.input_slots.iter().position(|s| s == &slot_key) else {
                    all_ok = false;
                    checked_scopes.push(WireJson::obj([
                        ("scope_id", WireJson::Str(scope_id.clone())),
                        ("reevaluation_verified", WireJson::Bool(false)),
                        (
                            "detail",
                            WireJson::Str(format!(
                                "missing initial value for frozen allow slot `{}.{}`",
                                slot.subject_id, slot.field_name
                            )),
                        ),
                    ]));
                    continue 'scope_loop;
                };
                fixed_map.insert(model.w_vars[j].clone(), model.v0_lits[pos].clone());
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
            SlotPointResult::Solved(full_w) => {
                let param_lits = match recover_search_params_from_w(ctx, prob, model, &full_w) {
                    Ok(Some(p)) => p,
                    Ok(None) => {
                        all_ok = false;
                        checked_scopes.push(WireJson::obj([
                            ("scope_id", WireJson::Str(scope_id.clone())),
                            ("v0_solvable", WireJson::Bool(true)),
                            ("reevaluation_verified", WireJson::Bool(false)),
                            (
                                "detail",
                                WireJson::Str(
                                    "failed to invert slot point back to search parameters"
                                        .to_owned(),
                                ),
                            ),
                        ]));
                        continue;
                    }
                    Err(EvalError::Interrupted { signal, detail }) => {
                        return ParetoVerifyOutcome::Interrupted { signal, detail };
                    }
                    Err(EvalError::Undetermined {
                        code,
                        limit_info,
                        detail,
                        missing_slots,
                        ..
                    }) => {
                        return ParetoVerifyOutcome::Undetermined {
                            code,
                            limit_info,
                            detail,
                            missing_slots,
                        };
                    }
                    Err(e) => {
                        all_ok = false;
                        checked_scopes.push(WireJson::obj([
                            ("scope_id", WireJson::Str(scope_id.clone())),
                            ("v0_solvable", WireJson::Bool(true)),
                            ("reevaluation_verified", WireJson::Bool(false)),
                            ("detail", WireJson::Str(eval_err_to_ir(e).message)),
                        ]));
                        continue;
                    }
                };
                match restore_and_reeval_candidate(ctx, prob, 0, &param_lits) {
                    Ok(cand) if cand.reeval_ok => {
                        solvable_scopes.insert(scope_id.clone());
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
                    Err(EvalError::Interrupted { signal, detail }) => {
                        return ParetoVerifyOutcome::Interrupted { signal, detail };
                    }
                    Err(EvalError::Undetermined {
                        code,
                        limit_info,
                        detail,
                        missing_slots,
                        ..
                    }) => {
                        return ParetoVerifyOutcome::Undetermined {
                            code,
                            limit_info,
                            detail,
                            missing_slots,
                        };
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
            SlotPointResult::Infeasible => {
                checked_scopes.push(WireJson::obj([
                    ("scope_id", WireJson::Str(scope_id.clone())),
                    ("v0_solvable", WireJson::Bool(false)),
                    ("reevaluation_verified", WireJson::Bool(true)),
                ]));
            }
            SlotPointResult::Interrupted { signal, detail } => {
                return ParetoVerifyOutcome::Interrupted { signal, detail };
            }
            SlotPointResult::Undetermined {
                code,
                limit_info,
                detail,
            } => {
                return ParetoVerifyOutcome::Undetermined {
                    code,
                    limit_info,
                    detail,
                    missing_slots: BTreeSet::new(),
                };
            }
            SlotPointResult::Error(msg) => {
                all_ok = false;
                checked_scopes.push(WireJson::obj([
                    ("scope_id", WireJson::Str(scope_id.clone())),
                    ("reevaluation_verified", WireJson::Bool(false)),
                    ("detail", WireJson::Str(msg)),
                ]));
            }
        }
    }

    let all_unsolvable = !pareto_scope_edges.is_empty() && solvable_scopes.is_empty();
    ParetoVerifyOutcome::Done {
        all_ok,
        solvable_scopes,
        doc: WireJson::obj([
            ("checked", WireJson::Bool(all_ok)),
            ("all_unsolvable", WireJson::Bool(all_unsolvable)),
            ("scopes", WireJson::Arr(checked_scopes)),
        ]),
    }
}

fn recover_search_params_from_w(
    ctx: &CompileCtx<'_>,
    prob: &LoweredSolveProblem,
    model: &SymbolicOptimizeModel,
    full_w: &[ScalarLit],
) -> Result<Option<BTreeMap<String, ScalarLit>>, EvalError> {
    let domain = &prob.domain;
    let k = prob.allow_slots.len();
    let n = model.v0_lits.len();
    let mut param_lits = BTreeMap::new();
    for (j, fw) in full_w.iter().enumerate().take(k) {
        let mut u_val = model.u0_vec[j].clone();
        for c in 0..n {
            let Ok(prod) = mul_lits_pub(&model.u_in_mat[j][c], &model.v0_lits[c], domain) else {
                return Ok(None);
            };
            let Ok(sum) = add_lits(&u_val, &prod, domain) else {
                return Ok(None);
            };
            u_val = sum;
        }
        let Ok(delta) = sub_lit(fw, &u_val, domain) else {
            return Ok(None);
        };
        let (pname, coeff_c) = &model.slot_param_scales[j];
        let z_val =
            match run_shigure_guarded(ctx.ir, ctx.control, || div_lit(&delta, coeff_c, domain))? {
                Ok(v) => v,
                Err(
                    e @ (EvalError::Interrupted { .. }
                    | EvalError::Undetermined {
                        code: UndeterminedCode::ResourceLimitExceeded,
                        ..
                    }),
                ) => return Err(e),
                Err(_) => return Ok(None),
            };
        param_lits.insert(pname.clone(), z_val);
    }
    Ok(Some(param_lits))
}

fn map_slot_solve_res<T, F>(
    res: Result<Result<T, AlgebraError>, EvalError>,
    on_ok: F,
) -> SlotPointResult
where
    F: FnOnce(T) -> SlotPointResult,
{
    match res {
        Ok(Ok(v)) => on_ok(v),
        Ok(Err(AlgebraError::Cancelled { signal, detail })) => {
            SlotPointResult::Interrupted { signal, detail }
        }
        Ok(Err(AlgebraError::ResourceLimitExceeded {
            limit_name,
            limit,
            observed,
            detail,
        })) => SlotPointResult::Undetermined {
            code: UndeterminedCode::ResourceLimitExceeded,
            limit_info: Some(ResourceLimitInfo::new(limit_name, limit, observed)),
            detail,
        },
        Ok(Err(e)) => SlotPointResult::Error(e.to_string()),
        Err(EvalError::Interrupted { signal, detail }) => {
            SlotPointResult::Interrupted { signal, detail }
        }
        Err(EvalError::Undetermined {
            code,
            limit_info,
            detail,
            ..
        }) => SlotPointResult::Undetermined {
            code,
            limit_info,
            detail,
        },
        Err(e) => SlotPointResult::Error(eval_err_to_ir(e).message),
    }
}

fn solve_concrete_slot_point(
    ctx: &CompileCtx<'_>,
    prob: &LoweredSolveProblem,
    model: &SymbolicOptimizeModel,
    active_indices: &[usize],
    active_w_names: &[String],
    fixed_map: &BTreeMap<String, ScalarLit>,
) -> SlotPointResult {
    let k = prob.allow_slots.len();
    let domain = &prob.domain;
    let Ok(z_lit) = zero_lit(domain) else {
        return SlotPointResult::Error("invalid domain zero".to_owned());
    };
    let mut full_w = vec![z_lit; k];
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
            let val = match eval_poly_expr_at_checked(
                eq,
                &BTreeMap::new(),
                domain,
                ctx.ir.limits.max_bigint_bits,
                ctx.control,
            ) {
                Ok(v) => v,
                Err(EvalError::Interrupted { signal, detail }) => {
                    return SlotPointResult::Interrupted { signal, detail };
                }
                Err(EvalError::Undetermined {
                    code,
                    limit_info,
                    detail,
                    ..
                }) => {
                    return SlotPointResult::Undetermined {
                        code,
                        limit_info,
                        detail,
                    };
                }
                Err(e) => return SlotPointResult::Error(eval_err_to_ir(e).message),
            };
            if !is_zero_lit(&val) {
                return SlotPointResult::Infeasible;
            }
        }
        return SlotPointResult::Solved(full_w);
    }

    let m = subst_eqs.len();
    let active_k = active_indices.len();
    let rows = match lower_slot_point_rows(ctx, &subst_eqs, active_w_names, domain) {
        Ok(r) => r,
        Err(res) => return res,
    };
    match domain {
        CoeffDomain::Z => {
            let mut mat = Vec::with_capacity(m);
            let mut rhs = Vec::with_capacity(m);
            for (r, b) in &rows {
                mat.push(r.iter().map(lit_to_z_lossless).collect());
                rhs.push(lit_to_z_lossless(b));
            }
            map_slot_solve_res(
                run_shigure_guarded(ctx.ir, ctx.control, || solve_affine_z(&mat, &rhs, active_k)),
                |sol| match sol {
                    AffineSolutionZ::Consistent { particular, .. } => {
                        for (&orig_j, val) in active_indices.iter().zip(particular) {
                            full_w[orig_j] = ScalarLit::int(val);
                        }
                        SlotPointResult::Solved(full_w)
                    }
                    AffineSolutionZ::Inconsistent { .. } => SlotPointResult::Infeasible,
                },
            )
        }
        CoeffDomain::Q => {
            let mut mat = Vec::with_capacity(m);
            let mut rhs = Vec::with_capacity(m);
            for (r, b) in &rows {
                mat.push(r.iter().map(lit_to_rat_lossless).collect());
                rhs.push(lit_to_rat_lossless(b));
            }
            map_slot_solve_res(
                run_shigure_guarded(ctx.ir, ctx.control, || solve_affine_q(&mat, &rhs, active_k)),
                |sol| match sol {
                    AffineSolutionQ::Consistent { particular, .. } => {
                        for (&orig_j, val) in active_indices.iter().zip(particular) {
                            let Some(lit) = ScalarLit::rat(val.num().clone(), val.den().clone())
                            else {
                                return SlotPointResult::Error("invalid rat".to_owned());
                            };
                            full_w[orig_j] = lit;
                        }
                        SlotPointResult::Solved(full_w)
                    }
                    AffineSolutionQ::Inconsistent { .. } => SlotPointResult::Infeasible,
                },
            )
        }
        CoeffDomain::Fp(p) => {
            let z = match run_shigure_guarded(ctx.ir, ctx.control, || FpElem::try_zero(p.clone())) {
                Ok(Ok(z)) => z,
                Ok(Err(AlgebraError::Cancelled { signal, detail }))
                | Err(EvalError::Interrupted { signal, detail }) => {
                    return SlotPointResult::Interrupted { signal, detail };
                }
                Ok(Err(AlgebraError::ResourceLimitExceeded {
                    limit_name,
                    limit,
                    observed,
                    detail,
                })) => {
                    return SlotPointResult::Undetermined {
                        code: UndeterminedCode::ResourceLimitExceeded,
                        limit_info: Some(ResourceLimitInfo::new(limit_name, limit, observed)),
                        detail,
                    };
                }
                Ok(Err(e)) => return SlotPointResult::Error(e.to_string()),
                Err(EvalError::Undetermined {
                    code,
                    limit_info,
                    detail,
                    ..
                }) => {
                    return SlotPointResult::Undetermined {
                        code,
                        limit_info,
                        detail,
                    };
                }
                Err(e) => return SlotPointResult::Error(eval_err_to_ir(e).message),
            };
            let mut mat = Vec::with_capacity(m);
            let mut rhs = Vec::with_capacity(m);
            for (r, b) in &rows {
                mat.push(r.iter().map(|l| lit_with_fp_ring(l, &z)).collect());
                rhs.push(lit_with_fp_ring(b, &z));
            }
            map_slot_solve_res(
                run_shigure_guarded(ctx.ir, ctx.control, || {
                    solve_affine_field(&mat, &rhs, active_k, &z)
                }),
                |sol| match sol {
                    AffineSolutionField::Consistent { particular, .. } => {
                        for (&orig_j, val) in active_indices.iter().zip(particular) {
                            let Some(lit) =
                                ScalarLit::fp(BigInt::from(val.value().clone()), p.clone())
                            else {
                                return SlotPointResult::Error("invalid fp".to_owned());
                            };
                            full_w[orig_j] = lit;
                        }
                        SlotPointResult::Solved(full_w)
                    }
                    AffineSolutionField::Inconsistent { .. } => SlotPointResult::Infeasible,
                },
            )
        }
    }
}

fn lower_slot_point_rows(
    ctx: &CompileCtx<'_>,
    subst_eqs: &[PolyExpr],
    active_w_names: &[String],
    domain: &CoeffDomain,
) -> Result<Vec<(Vec<ScalarLit>, ScalarLit)>, SlotPointResult> {
    let mut out = Vec::with_capacity(subst_eqs.len());
    for eq in subst_eqs {
        let pair = match run_shigure_guarded(ctx.ir, ctx.control, || {
            poly_to_affine_row(eq, active_w_names, domain)
        }) {
            Ok(Ok(v)) => v,
            Ok(Err(e)) => return Err(SlotPointResult::Error(e.message())),
            Err(EvalError::Interrupted { signal, detail }) => {
                return Err(SlotPointResult::Interrupted { signal, detail });
            }
            Err(EvalError::Undetermined {
                code,
                limit_info,
                detail,
                ..
            }) => {
                return Err(SlotPointResult::Undetermined {
                    code,
                    limit_info,
                    detail,
                });
            }
            Err(e) => return Err(SlotPointResult::Error(eval_err_to_ir(e).message)),
        };
        out.push(pair);
    }
    Ok(out)
}
