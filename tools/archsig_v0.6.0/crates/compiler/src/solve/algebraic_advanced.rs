//! `solve_algebraic` 高度カーネル統合（付録 C.9 補題 C.12 Hensel-Newton 持ち上げ/局所反証、`Fp`-Gröbner）。

use crate::poly_lower::scalar_from_typed_ir_value;
use crate::shigure_bridge::{
    actions_for_undetermined, finalize_interrupted, map_silence_reason, run_shigure_guarded,
};
use crate::solve::algebraic_finalize::{
    DomainDispatchCtx, EstablishedArgs, RefutedDiagArgs, SilenceArgs, expand_fp_polys,
    finalize_candidates_established, finalize_refuted_with_diagnosis, finalize_silence,
    handle_alg_error,
};
use crate::solve::lower::LoweredSolveProblem;
use crate::solve::restore::{
    bigint_slice_to_param_map, fp_elems_to_param_map, rat_slice_to_param_map,
};
use archsig_eval::EvalError;
use archsig_ir::{
    BackendKind, EvidenceDoc, Finding, FindingCode, FindingKind, IrResult, IrValue,
    ResponseEnvelope, Severity, WireJson,
};
use archsig_shigure::algebra::fp_solve::{FpAlgebraicOutcome, solve_fp_algebraic};
use archsig_shigure::algebra::hensel::{
    try_hensel_newton_root_q, try_hensel_newton_root_z, try_prime_power_refutation_z,
};
use archsig_shigure::algebra::poly::{Poly, VarOrder};
use archsig_shigure::algebra::scalar::Rat;
use archsig_shigure::ir::term::{CoeffDomain, PolyExpr, ScalarLit};
use num_bigint::{BigInt, BigUint};
use num_traits::{One, Zero};
use std::collections::BTreeMap;

type IrOut = IrResult<(ResponseEnvelope, EvidenceDoc)>;

pub(crate) type ZPolySlicePair<'a> = (&'a [Poly<BigInt>], &'a [Poly<BigInt>]);

/// 付録 C.9 補題 C.12：非線形 `Z` / `Q` に対して素数冪局所反証（整数専用）および Newton 持ち上げを試行する。
pub(crate) fn try_hensel_newton_solve(
    dctx: &DomainDispatchCtx<'_>,
    eqs_q: &[Poly<Rat>],
    invs_q: &[Poly<Rat>],
    z_polys_opt: Option<ZPolySlicePair<'_>>,
) -> IrResult<Option<(ResponseEnvelope, EvidenceDoc)>> {
    let ctx = dctx.ctx;
    let prob = dctx.prob;
    let num_vars = dctx.var_order.len();
    let limits = ctx.ir.limits.clone();

    if let Some((eqs_z, invs_z)) = z_polys_opt {
        match run_shigure_guarded(ctx.ir, ctx.control, || {
            try_prime_power_refutation_z(eqs_z, invs_z, num_vars, &limits)
        }) {
            Ok(Ok(Some(obs))) if obs.verified => {
                let obs_wire = WireJson::obj([
                    ("kind", WireJson::Str("hensel_local_obstruction".to_owned())),
                    (
                        "math_clause",
                        WireJson::Str("aat:appendix_c:C.12".to_owned()),
                    ),
                    ("prime", WireJson::Nat(obs.prime)),
                    ("exponent", WireJson::Nat(obs.exponent as u64)),
                    ("modulus", WireJson::Str(obs.modulus.to_string())),
                    ("nodes_explored", WireJson::Nat(obs.nodes_explored as u64)),
                    ("verified", WireJson::Bool(true)),
                ]);
                let mut certs = BTreeMap::new();
                certs.insert("empty_witness".to_owned(), obs_wire.clone());
                let finding = Finding {
                    id: "f_hensel_obstruction".to_owned(),
                    kind: FindingKind::Obstruction,
                    severity: Severity::Blocking,
                    code: FindingCode::Domain(archsig_ir::DomainFindingCode::HenselLocalObstruction),
                    title: format!(
                        "整数解は mod {}^{} (= {}) 上に局所解を持ちません",
                        obs.prime, obs.exponent, obs.modulus
                    ),
                    detail: obs_wire,
                    locations: Vec::new(),
                };
                return Ok(Some(finalize_refuted_with_diagnosis(
                    dctx,
                    RefutedDiagArgs {
                        backends: vec![BackendKind::ShigureSolve, BackendKind::Preservation],
                        eqs_q,
                        z_affine: None,
                        has_open_conditions: !invs_q.is_empty(),
                        has_ineq: false,
                        certs,
                        findings: vec![finding],
                        summary: format!(
                            "{}: no integer solution exists by mod {}^{} Hensel obstruction",
                            prob.change_qname, obs.prime, obs.exponent
                        ),
                    },
                )?));
            }
            Ok(Ok(_)) => {}
            Ok(Err(e)) => return Ok(Some(handle_alg_error(dctx, BackendKind::ShigureSolve, e)?)),
            Err(EvalError::Interrupted { signal, detail }) => {
                return Ok(Some(finalize_interrupted(
                    ctx,
                    "solve",
                    dctx.canon,
                    signal,
                    detail,
                    vec![BackendKind::ShigureSolve],
                    dctx.inputs_doc.clone(),
                )?));
            }
            Err(e) => return Err(crate::shigure_bridge::eval_err_to_ir(e)),
        }

        let hint_z = extract_baseline_hint_z(prob, dctx.var_order);
        match run_shigure_guarded(ctx.ir, ctx.control, || {
            try_hensel_newton_root_z(eqs_z, invs_z, num_vars, hint_z.as_deref(), &limits)
        }) {
            Ok(Ok(Some(w))) if w.verified => {
                let param_sets = vec![bigint_slice_to_param_map(dctx.var_order.vars(), &w.point)];
                let mut certs = BTreeMap::new();
                certs.insert(
                    "hensel_newton_lift".to_owned(),
                    hensel_cert_wire(w.prime, w.steps),
                );
                return Ok(Some(finalize_candidates_established(
                    dctx,
                    EstablishedArgs {
                        backends: vec![BackendKind::ShigureSolve, BackendKind::Preservation],
                        param_sets,
                        has_freedom: false,
                        certs,
                        findings: Vec::new(),
                        summary: format!(
                            "{}: exact integer solution restored by Hensel-Newton lift",
                            prob.change_qname
                        ),
                    },
                )?));
            }
            Ok(Ok(_)) => return Ok(None),
            Ok(Err(e)) => return Ok(Some(handle_alg_error(dctx, BackendKind::ShigureSolve, e)?)),
            Err(EvalError::Interrupted { signal, detail }) => {
                return Ok(Some(finalize_interrupted(
                    ctx,
                    "solve",
                    dctx.canon,
                    signal,
                    detail,
                    vec![BackendKind::ShigureSolve],
                    dctx.inputs_doc.clone(),
                )?));
            }
            Err(e) => return Err(crate::shigure_bridge::eval_err_to_ir(e)),
        }
    }

    // Q ドメインでは絶対に Z 素数冪反証を行わない（4x^2 - 1 = 0 等で不健全になるため）。
    let hint_q = extract_baseline_hint_q(prob, dctx.var_order);
    match run_shigure_guarded(ctx.ir, ctx.control, || {
        try_hensel_newton_root_q(eqs_q, invs_q, num_vars, hint_q.as_deref(), &limits)
    }) {
        Ok(Ok(Some(w))) if w.verified => {
            let param_sets = vec![rat_slice_to_param_map(dctx.var_order.vars(), &w.point)];
            let mut certs = BTreeMap::new();
            certs.insert(
                "hensel_newton_lift".to_owned(),
                hensel_cert_wire(w.prime, w.steps),
            );
            Ok(Some(finalize_candidates_established(
                dctx,
                EstablishedArgs {
                    backends: vec![BackendKind::ShigureSolve, BackendKind::Preservation],
                    param_sets,
                    has_freedom: false,
                    certs,
                    findings: Vec::new(),
                    summary: format!(
                        "{}: exact rational solution restored by Hensel-Newton lift",
                        prob.change_qname
                    ),
                },
            )?))
        }
        Ok(Ok(_)) => Ok(None),
        Ok(Err(e)) => Ok(Some(handle_alg_error(dctx, BackendKind::ShigureSolve, e)?)),
        Err(EvalError::Interrupted { signal, detail }) => Ok(Some(finalize_interrupted(
            ctx,
            "solve",
            dctx.canon,
            signal,
            detail,
            vec![BackendKind::ShigureSolve],
            dctx.inputs_doc.clone(),
        )?)),
        Err(e) => Err(crate::shigure_bridge::eval_err_to_ir(e)),
    }
}

/// `Fp(p)` 領域に対して `Fp`-Gröbner + Rabinowitsch + Cantor-Zassenhaus 代数ソルバを実行する。
pub(crate) fn dispatch_fp_algebraic(dctx: &DomainDispatchCtx<'_>, modulus: &BigUint) -> IrOut {
    let ctx = dctx.ctx;
    let prob = dctx.prob;
    let (eqs_fp, invs_fp) = match expand_fp_polys(ctx, prob, dctx.bindings, modulus) {
        Ok(p) => p,
        Err(EvalError::Interrupted { signal, detail }) => {
            return finalize_interrupted(
                ctx,
                "solve",
                dctx.canon,
                signal,
                detail,
                vec![BackendKind::ShigureSolve],
                dctx.inputs_doc.clone(),
            );
        }
        Err(EvalError::Undetermined {
            code,
            limit_info,
            detail,
            ..
        }) => {
            let acts = actions_for_undetermined(code, limit_info.as_ref(), &detail);
            return finalize_silence(SilenceArgs {
                ctx,
                change_qname: &prob.change_qname,
                canon: dctx.canon,
                cache_key: dctx.cache_key,
                backends: vec![BackendKind::ShigureSolve],
                code,
                limit_info,
                detail,
                acts,
                inputs_doc: dctx.inputs_doc.clone(),
            });
        }
        Err(e) => return Err(crate::shigure_bridge::eval_err_to_ir(e)),
    };

    if invs_fp.is_empty() && eqs_fp.iter().all(Poly::is_affine) {
        let zero_fp = match run_shigure_guarded(ctx.ir, ctx.control, || {
            archsig_shigure::algebra::scalar::FpElem::try_zero(modulus.clone())
        }) {
            Ok(Ok(z)) => z,
            Ok(Err(e)) => return handle_alg_error(dctx, BackendKind::ShigureSolve, e),
            Err(e) => {
                return crate::solve::ariadne_finalize::handle_diag_eval_error(
                    dctx,
                    vec![BackendKind::ShigureSolve],
                    e,
                );
            }
        };
        if let Some((env, ev, _)) =
            crate::solve::ariadne_solve::try_ariadne_solve(dctx, &eqs_fp, &zero_fp, false, &[])?
        {
            return Ok((env, ev));
        }
    }

    let limits = ctx.ir.limits.clone();
    let res = match run_shigure_guarded(ctx.ir, ctx.control, || {
        solve_fp_algebraic(
            &eqs_fp,
            &invs_fp,
            dctx.var_order,
            modulus,
            dctx.max_cands,
            &limits,
        )
    }) {
        Ok(Ok(r)) => r,
        Ok(Err(reason)) => {
            let (code, detail, acts) = map_silence_reason(&reason);
            return finalize_silence(SilenceArgs {
                ctx,
                change_qname: &prob.change_qname,
                canon: dctx.canon,
                cache_key: dctx.cache_key,
                backends: vec![BackendKind::ShigureSolve],
                code,
                limit_info: crate::shigure_silence::silence_reason_limit_info(&reason),
                detail,
                acts,
                inputs_doc: dctx.inputs_doc.clone(),
            });
        }
        Err(EvalError::Interrupted { signal, detail }) => {
            return finalize_interrupted(
                ctx,
                "solve",
                dctx.canon,
                signal,
                detail,
                vec![BackendKind::ShigureSolve],
                dctx.inputs_doc.clone(),
            );
        }
        Err(e) => return Err(crate::shigure_bridge::eval_err_to_ir(e)),
    };

    match res {
        FpAlgebraicOutcome::Empty { witness } => {
            let mut certs = BTreeMap::new();
            let kind = if witness.is_some() {
                "fp_groebner"
            } else {
                "fp_algebraic_empty"
            };
            let mut fields = vec![
                ("kind", WireJson::Str(kind.to_owned())),
                ("modulus", WireJson::Str(modulus.to_string())),
                ("verified", WireJson::Bool(true)),
            ];
            if let Some(ew) = witness {
                fields.push(("witness", ew.to_json()));
            }
            certs.insert("empty_witness".to_owned(), WireJson::obj(fields));
            finalize_refuted_with_diagnosis(
                dctx,
                RefutedDiagArgs {
                    backends: vec![BackendKind::ShigureSolve],
                    eqs_q: &[],
                    z_affine: None,
                    has_open_conditions: !invs_fp.is_empty(),
                    has_ineq: false,
                    certs,
                    findings: Vec::new(),
                    summary: format!(
                        "{}: Fp({modulus}) algebraic locus is empty",
                        prob.change_qname
                    ),
                },
            )
        }
        FpAlgebraicOutcome::Solutions(sols) => {
            let param_sets: Vec<_> = sols
                .iter()
                .take(dctx.max_cands)
                .map(|vals| fp_elems_to_param_map(dctx.var_order.vars(), vals))
                .collect();
            let mut certs = BTreeMap::new();
            certs.insert(
                "fp_groebner".to_owned(),
                WireJson::obj([
                    ("modulus", WireJson::Str(modulus.to_string())),
                    ("solutions_found", WireJson::Nat(sols.len() as u64)),
                    ("verified", WireJson::Bool(true)),
                ]),
            );
            finalize_candidates_established(
                dctx,
                EstablishedArgs {
                    backends: vec![BackendKind::ShigureSolve],
                    has_freedom: sols.len() > 1,
                    param_sets,
                    certs,
                    findings: Vec::new(),
                    summary: format!(
                        "{}: Fp({modulus}) algebraic solver found {} solution(s)",
                        prob.change_qname,
                        sols.len()
                    ),
                },
            )
        }
    }
}

fn hensel_cert_wire(prime: Option<u64>, steps: usize) -> WireJson {
    WireJson::obj([
        (
            "math_clause",
            WireJson::Str("aat:appendix_c:C.12".to_owned()),
        ),
        ("prime", prime.map_or(WireJson::Null, WireJson::Nat)),
        ("steps", WireJson::Nat(steps as u64)),
        ("verified", WireJson::Bool(true)),
    ])
}

fn scalar_lit_to_rat(lit: &ScalarLit) -> Option<Rat> {
    match lit {
        ScalarLit::Z(n) => Some(Rat::from_int(n.clone())),
        ScalarLit::Q { num, den } => Rat::new(num.clone(), den.clone()),
        ScalarLit::Fp { .. } => None,
    }
}

/// 1 変数以下・1 次以下の `PolyExpr` を有理数係数 `(var, coeff, offset)`（`coeff * var + offset`）へ正規化する。
fn eval_affine_q_form(expr: &PolyExpr) -> Option<(Option<String>, Rat, Rat)> {
    match expr {
        PolyExpr::Const(lit) => Some((None, Rat::zero(), scalar_lit_to_rat(lit)?)),
        PolyExpr::ParamVar(v) => Some((Some(v.clone()), Rat::one(), Rat::zero())),
        PolyExpr::Neg(inner) => {
            let (v, a, b) = eval_affine_q_form(inner)?;
            Some((v, -a, -b))
        }
        PolyExpr::Add(lhs, rhs) | PolyExpr::Sub(lhs, rhs) => {
            let is_sub = matches!(expr, PolyExpr::Sub(_, _));
            let (v1, a1, b1) = eval_affine_q_form(lhs)?;
            let (v2, a2_raw, b2_raw) = eval_affine_q_form(rhs)?;
            let (a2, b2) = if is_sub {
                (-a2_raw, -b2_raw)
            } else {
                (a2_raw, b2_raw)
            };
            let v = match (v1, v2) {
                (None, None) => None,
                (Some(v), None) | (None, Some(v)) => Some(v),
                (Some(l), Some(r)) if l == r => Some(l),
                (Some(_), Some(_)) => return None,
            };
            let a = a1 + a2;
            let b = b1 + b2;
            Some((if a.is_zero() { None } else { v }, a, b))
        }
        PolyExpr::Mul(lhs, rhs) => {
            let (v1, a1, b1) = eval_affine_q_form(lhs)?;
            let (v2, a2, b2) = eval_affine_q_form(rhs)?;
            match (v1, v2) {
                (None, v) => {
                    let a = b1.clone() * a2;
                    let b = b1 * b2;
                    Some((if a.is_zero() { None } else { v }, a, b))
                }
                (v, None) => {
                    let a = a1 * b2.clone();
                    let b = b1 * b2;
                    Some((if a.is_zero() { None } else { v }, a, b))
                }
                (Some(_), Some(_)) => None,
            }
        }
        PolyExpr::Pow(base, exp) => {
            if *exp == 0 {
                return Some((None, Rat::zero(), Rat::one()));
            }
            if *exp == 1 {
                return eval_affine_q_form(base);
            }
            let (v, _a, b) = eval_affine_q_form(base)?;
            if v.is_some() || *exp > 64 {
                return None;
            }
            let mut acc = Rat::one();
            for _ in 0..*exp {
                acc = acc * b.clone();
            }
            Some((None, Rat::zero(), acc))
        }
        PolyExpr::StateVar(_) | PolyExpr::ArgVar(_) | PolyExpr::Unobserved { .. } => None,
    }
}

fn extract_univariate_affine_q(expr: &PolyExpr) -> Option<(String, Rat, Rat)> {
    let (v_opt, a, b) = eval_affine_q_form(expr)?;
    let v = v_opt?;
    (!a.is_zero()).then_some((v, a, b))
}

fn extract_baseline_hint_z(
    prob: &LoweredSolveProblem,
    var_order: &VarOrder,
) -> Option<Vec<BigInt>> {
    let mut hint = vec![BigInt::zero(); var_order.len()];
    let mut matched = vec![false; var_order.len()];
    for slot in &prob.allow_slots {
        if let Some((v, a, b)) = extract_univariate_affine_q(&slot.post_poly)
            && let Some(pos) = var_order.vars().iter().position(|n| n == &v)
            && let Some(IrValue::Int(val)) = &slot.baseline
            && let Some(a_inv) = a.inv()
        {
            let x = (Rat::from_int(val.clone()) - b) * a_inv;
            if x.den().is_one() {
                let x_int = x.num().clone();
                if matched[pos] && hint[pos] != x_int {
                    return None;
                }
                hint[pos] = x_int;
                matched[pos] = true;
            }
        }
    }
    (!var_order.is_empty() && matched.into_iter().all(|m| m)).then_some(hint)
}

fn extract_baseline_hint_q(prob: &LoweredSolveProblem, var_order: &VarOrder) -> Option<Vec<Rat>> {
    let mut hint = vec![Rat::zero(); var_order.len()];
    let mut matched = vec![false; var_order.len()];
    for slot in &prob.allow_slots {
        if let Some((v, a, b)) = extract_univariate_affine_q(&slot.post_poly)
            && let Some(pos) = var_order.vars().iter().position(|n| n == &v)
            && let Some(base) = &slot.baseline
            && let Some(ScalarLit::Q { num, den }) =
                scalar_from_typed_ir_value(base, &slot.field_ty, &CoeffDomain::Q)
            && let Some(r) = Rat::new(num, den)
            && let Some(a_inv) = a.inv()
        {
            let x = (r - b) * a_inv;
            if matched[pos] && hint[pos] != x {
                return None;
            }
            hint[pos] = x;
            matched[pos] = true;
        }
    }
    (!var_order.is_empty() && matched.into_iter().all(|m| m)).then_some(hint)
}
