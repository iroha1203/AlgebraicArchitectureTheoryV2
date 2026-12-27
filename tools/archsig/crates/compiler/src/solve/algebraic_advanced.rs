//! `solve_algebraic` 高度カーネル統合（付録 C.9 補題 C.12 Hensel-Newton 持ち上げ/局所反証、`Fp`-Gröbner）。

use crate::poly_lower::scalar_from_typed_ir_value;
use crate::shigure_bridge::{finalize_interrupted, run_shigure_guarded};
use crate::solve::algebraic_finalize::{
    DomainDispatchCtx, EstablishedArgs, EvalUndetArgs, RefutedDiagArgs, expand_fp_polys,
    finalize_candidates_established, finalize_eval_undetermined, finalize_refuted_with_diagnosis,
    finalize_solve_silence_reason, handle_alg_error, snf_empty_witness_json,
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
use archsig_shigure::algebra::poly::{Poly, VarOrder};
use archsig_shigure::algebra::scalar::Rat;
use archsig_shigure::algebra::system_solve::{
    FpSolveMode, SystemCascadeOptions, SystemCascadeOutcome, SystemEmptyWitness,
    SystemQSuccessWitness, SystemZSuccessWitness, solve_fp_system_cascade,
};
use archsig_shigure::ir::term::{CoeffDomain, PolyExpr, ScalarLit};
use num_bigint::{BigInt, BigUint};
use num_traits::{One, Zero};
use std::collections::BTreeMap;

type IrOut = IrResult<(ResponseEnvelope, EvidenceDoc)>;

pub(crate) struct CascadeFinalizeCtx<'a> {
    pub eqs_q: &'a [Poly<Rat>],
    pub eqs_fp: Option<&'a [Poly<archsig_shigure::algebra::scalar::FpElem>]>,
    pub z_affine: Option<(Vec<Vec<BigInt>>, Vec<BigInt>)>,
    pub has_open_conditions: bool,
    pub modulus: Option<&'a BigUint>,
}

/// 統一 3 係数域ソルバカスケードの結果を `ResponseEnvelope` / `EvidenceDoc` へ確定変換する。
pub(crate) fn finalize_system_cascade_outcome(
    dctx: &DomainDispatchCtx<'_>,
    outcome: SystemCascadeOutcome,
    fctx: CascadeFinalizeCtx<'_>,
) -> IrOut {
    let prob = dctx.prob;
    match outcome {
        SystemCascadeOutcome::SolutionsZ {
            points,
            has_freedom,
            witness,
        } => {
            let param_sets: Vec<_> = points
                .iter()
                .map(|p| bigint_slice_to_param_map(dctx.var_order.vars(), p))
                .collect();
            let (backends, certs, summary) = match witness {
                SystemZSuccessWitness::AffineUniqueUnit => (
                    vec![BackendKind::Snf, BackendKind::ShigureSolve],
                    BTreeMap::new(),
                    format!("{}: unique Z unit solution verified", prob.change_qname),
                ),
                SystemZSuccessWitness::AffineWithFreedom {
                    kernel_dim,
                    verified,
                } => {
                    let mut certs = BTreeMap::new();
                    certs.insert(
                        "affine_z".to_owned(),
                        WireJson::obj([
                            ("kernel_dim", WireJson::Nat(kernel_dim as u64)),
                            ("verified", WireJson::Bool(verified)),
                        ]),
                    );
                    (
                        vec![BackendKind::Snf, BackendKind::ShigureSolve],
                        certs,
                        format!("{}: Z SNF system solved", prob.change_qname),
                    )
                }
                SystemZSuccessWitness::HenselLift { prime, steps } => {
                    let mut certs = BTreeMap::new();
                    certs.insert(
                        "hensel_newton_lift".to_owned(),
                        hensel_cert_wire(prime, steps),
                    );
                    (
                        vec![BackendKind::ShigureSolve, BackendKind::Preservation],
                        certs,
                        format!(
                            "{}: exact integer solution restored by Hensel-Newton lift",
                            prob.change_qname
                        ),
                    )
                }
            };
            finalize_candidates_established(
                dctx,
                EstablishedArgs {
                    backends,
                    param_sets,
                    has_freedom,
                    certs,
                    findings: Vec::new(),
                    summary,
                },
            )
        }
        SystemCascadeOutcome::SolutionsQ {
            points,
            has_freedom,
            witness,
        } => {
            let param_sets: Vec<_> = points
                .iter()
                .map(|p| rat_slice_to_param_map(dctx.var_order.vars(), p))
                .collect();
            let (mut certs, summary) = match witness {
                SystemQSuccessWitness::AffineQ {
                    kernel_dim,
                    verified,
                } => {
                    let mut certs = BTreeMap::new();
                    certs.insert(
                        "affine_q".to_owned(),
                        WireJson::obj([
                            ("kernel_dim", WireJson::Nat(kernel_dim as u64)),
                            ("verified", WireJson::Bool(verified)),
                        ]),
                    );
                    (
                        certs,
                        format!("{}: exact Q affine solution(s) found", prob.change_qname),
                    )
                }
                SystemQSuccessWitness::RabinowitschAffineQ { .. } => (
                    BTreeMap::new(),
                    format!(
                        "{}: Gröbner reduction produced constructive Q solution(s)",
                        prob.change_qname
                    ),
                ),
                SystemQSuccessWitness::HenselLift { prime, steps } => {
                    let mut certs = BTreeMap::new();
                    certs.insert(
                        "hensel_newton_lift".to_owned(),
                        hensel_cert_wire(prime, steps),
                    );
                    (
                        certs,
                        format!(
                            "{}: exact rational solution restored by Hensel-Newton lift",
                            prob.change_qname
                        ),
                    )
                }
            };
            if fctx.z_affine.is_none()
                && !fctx.has_open_conditions
                && !fctx.eqs_q.is_empty()
                && fctx.eqs_q.iter().all(Poly::is_affine)
                && let Err(e) = crate::solve::part7_groupoid::insert_reidentification_groupoid_cert(
                    &mut certs,
                    dctx.ctx,
                    dctx.prob,
                    dctx.var_order,
                    fctx.eqs_q,
                    &Rat::zero(),
                    true,
                )
            {
                return crate::solve::ariadne_finalize::handle_diag_eval_error(
                    dctx,
                    vec![BackendKind::ShigureSolve, BackendKind::Preservation],
                    e,
                );
            }
            finalize_candidates_established(
                dctx,
                EstablishedArgs {
                    backends: vec![BackendKind::ShigureSolve, BackendKind::Preservation],
                    param_sets,
                    has_freedom,
                    certs,
                    findings: Vec::new(),
                    summary,
                },
            )
        }
        SystemCascadeOutcome::SolutionsFp {
            solutions,
            has_freedom,
            total_found,
            ..
        } => {
            let mod_str = fctx.modulus.map_or_else(String::new, ToString::to_string);
            let param_sets: Vec<_> = solutions
                .iter()
                .map(|vals| fp_elems_to_param_map(dctx.var_order.vars(), vals))
                .collect();
            let mut certs = BTreeMap::new();
            certs.insert(
                "fp_groebner".to_owned(),
                WireJson::obj([
                    ("modulus", WireJson::Str(mod_str.clone())),
                    ("solutions_found", WireJson::Nat(total_found as u64)),
                    ("verified", WireJson::Bool(true)),
                ]),
            );
            if fctx.z_affine.is_none()
                && !fctx.has_open_conditions
                && let (Some(eqs_fp), Some(modulus)) = (fctx.eqs_fp, fctx.modulus)
                && eqs_fp.iter().all(Poly::is_affine)
                && let Ok(zero_fp) =
                    archsig_shigure::algebra::scalar::FpElem::try_zero(modulus.clone())
                && let Err(e) = crate::solve::part7_groupoid::insert_reidentification_groupoid_cert(
                    &mut certs,
                    dctx.ctx,
                    dctx.prob,
                    dctx.var_order,
                    eqs_fp,
                    &zero_fp,
                    true,
                )
            {
                return crate::solve::ariadne_finalize::handle_diag_eval_error(
                    dctx,
                    vec![BackendKind::ShigureSolve],
                    e,
                );
            }
            finalize_candidates_established(
                dctx,
                EstablishedArgs {
                    backends: vec![BackendKind::ShigureSolve],
                    has_freedom,
                    param_sets,
                    certs,
                    findings: Vec::new(),
                    summary: format!(
                        "{}: Fp({mod_str}) algebraic solver found {total_found} solution(s)",
                        prob.change_qname
                    ),
                },
            )
        }
        SystemCascadeOutcome::Inconsistent(empty) => {
            let mut certs = BTreeMap::new();
            if fctx.z_affine.is_none() && !fctx.has_open_conditions {
                if !fctx.eqs_q.is_empty() && fctx.eqs_q.iter().all(Poly::is_affine) {
                    if let Err(e) =
                        crate::solve::part7_groupoid::insert_reidentification_groupoid_cert(
                            &mut certs,
                            dctx.ctx,
                            dctx.prob,
                            dctx.var_order,
                            fctx.eqs_q,
                            &Rat::zero(),
                            false,
                        )
                    {
                        return crate::solve::ariadne_finalize::handle_diag_eval_error(
                            dctx,
                            vec![BackendKind::ShigureSolve],
                            e,
                        );
                    }
                } else if let (Some(eqs_fp), Some(modulus)) = (fctx.eqs_fp, fctx.modulus)
                    && eqs_fp.iter().all(Poly::is_affine)
                    && let Ok(zero_fp) =
                        archsig_shigure::algebra::scalar::FpElem::try_zero(modulus.clone())
                    && let Err(e) =
                        crate::solve::part7_groupoid::insert_reidentification_groupoid_cert(
                            &mut certs,
                            dctx.ctx,
                            dctx.prob,
                            dctx.var_order,
                            eqs_fp,
                            &zero_fp,
                            false,
                        )
                {
                    return crate::solve::ariadne_finalize::handle_diag_eval_error(
                        dctx,
                        vec![BackendKind::ShigureSolve],
                        e,
                    );
                }
            }
            let mut findings = Vec::new();
            let mut has_open = fctx.has_open_conditions;
            let mut backends = vec![BackendKind::ShigureSolve, BackendKind::Preservation];
            let summary = match empty {
                SystemEmptyWitness::Snf {
                    row_certificate,
                    divisor,
                    rhs_value,
                    verified,
                } => {
                    backends = vec![BackendKind::Snf];
                    certs.insert(
                        "empty_witness".to_owned(),
                        snf_empty_witness_json(
                            &row_certificate,
                            divisor.as_ref(),
                            &rhs_value,
                            verified,
                        ),
                    );
                    format!(
                        "{}: integer SNF system has no Z solution before invertibility check",
                        prob.change_qname
                    )
                }
                SystemEmptyWitness::UniqueZNonUnit { candidate } => {
                    backends = vec![BackendKind::Snf, BackendKind::ShigureSolve];
                    has_open = true;
                    let param_map = bigint_slice_to_param_map(dctx.var_order.vars(), &candidate);
                    certs.insert(
                        "empty_witness".to_owned(),
                        WireJson::obj([
                            (
                                "kind",
                                WireJson::Str("unique_z_non_unit_invertible".to_owned()),
                            ),
                            (
                                "candidate",
                                WireJson::Obj(
                                    param_map
                                        .iter()
                                        .map(|(k, v)| (k.clone(), WireJson::Str(v.to_string())))
                                        .collect(),
                                ),
                            ),
                            ("verified", WireJson::Bool(true)),
                        ]),
                    );
                    format!(
                        "{}: unique integer candidate violates Z unit (`+/-1`) invertibility",
                        prob.change_qname
                    )
                }
                SystemEmptyWitness::AffineQ {
                    certificate,
                    verified,
                } => {
                    certs.insert(
                        "empty_witness".to_owned(),
                        WireJson::obj([
                            ("kind", WireJson::Str("rational_row_certificate".to_owned())),
                            (
                                "certificate",
                                WireJson::Arr(
                                    certificate
                                        .iter()
                                        .map(|r| WireJson::Str(r.to_string()))
                                        .collect(),
                                ),
                            ),
                            ("verified", WireJson::Bool(verified)),
                        ]),
                    );
                    format!("{}: no rational solution exists", prob.change_qname)
                }
                SystemEmptyWitness::Nullstellensatz { empty_witness } => {
                    if let Some(ew) = &empty_witness {
                        certs.insert("empty_witness".to_owned(), ew.to_json());
                    }
                    format!(
                        "{}: system has empty Nullstellensatz locus (1 in ideal)",
                        prob.change_qname
                    )
                }
                SystemEmptyWitness::HenselObstruction(obs) => {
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
                    certs.insert("empty_witness".to_owned(), obs_wire.clone());
                    findings.push(Finding {
                        id: "f_hensel_obstruction".to_owned(),
                        kind: FindingKind::Obstruction,
                        severity: Severity::Blocking,
                        code: FindingCode::Domain(
                            archsig_ir::DomainFindingCode::HenselLocalObstruction,
                        ),
                        title: format!(
                            "整数解は mod {}^{} (= {}) 上に局所解を持ちません",
                            obs.prime, obs.exponent, obs.modulus
                        ),
                        detail: obs_wire,
                        locations: Vec::new(),
                    });
                    format!(
                        "{}: no integer solution exists by mod {}^{} Hensel obstruction",
                        prob.change_qname, obs.prime, obs.exponent
                    )
                }
                SystemEmptyWitness::FpEmpty { witness } => {
                    backends = vec![BackendKind::ShigureSolve];
                    let mod_str = fctx.modulus.map_or_else(String::new, ToString::to_string);
                    let kind = if witness.is_some() {
                        "fp_groebner"
                    } else {
                        "fp_algebraic_empty"
                    };
                    let mut fields = vec![
                        ("kind", WireJson::Str(kind.to_owned())),
                        ("modulus", WireJson::Str(mod_str.clone())),
                        ("verified", WireJson::Bool(true)),
                    ];
                    if let Some(ew) = witness {
                        fields.push(("witness", ew.to_json()));
                    }
                    certs.insert("empty_witness".to_owned(), WireJson::obj(fields));
                    format!(
                        "{}: Fp({mod_str}) algebraic locus is empty",
                        prob.change_qname
                    )
                }
                SystemEmptyWitness::AffineQInvertibleVanishes {
                    invertible_index,
                    kernel_dim,
                    verified,
                } => {
                    certs.insert(
                        "empty_witness".to_owned(),
                        WireJson::obj([
                            (
                                "kind",
                                WireJson::Str("affine_q_invertible_vanishes".to_owned()),
                            ),
                            ("invertible_index", WireJson::Nat(invertible_index as u64)),
                            ("kernel_dim", WireJson::Nat(kernel_dim as u64)),
                            ("verified", WireJson::Bool(verified)),
                        ]),
                    );
                    format!(
                        "{}: invertible constraint #{invertible_index} vanishes identically on Q affine solution subspace (kernel_dim={kernel_dim})",
                        prob.change_qname
                    )
                }
                SystemEmptyWitness::Generic => {
                    format!("{}: algebraic system has no solution", prob.change_qname)
                }
            };
            finalize_refuted_with_diagnosis(
                dctx,
                RefutedDiagArgs {
                    backends,
                    eqs_q: fctx.eqs_q,
                    z_affine: fctx.z_affine,
                    has_open_conditions: has_open,
                    has_ineq: false,
                    certs,
                    findings,
                    summary,
                },
            )
        }
        SystemCascadeOutcome::Undetermined(reason) => {
            finalize_solve_silence_reason(dctx, BackendKind::ShigureSolve, &reason)
        }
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
            missing_slots,
            guarded_operations,
        }) => {
            return finalize_eval_undetermined(
                dctx,
                vec![BackendKind::ShigureSolve],
                EvalUndetArgs {
                    code,
                    limit_info,
                    detail,
                    missing_slots: &missing_slots,
                    guarded_operations,
                },
            );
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
    let opts = SystemCascadeOptions {
        max_candidates: dctx.max_cands,
        max_enum_points: limits.max_enum_points,
        max_fp_points: limits.max_fp_points,
        fp_mode: FpSolveMode::Algebraic,
        ..SystemCascadeOptions::default()
    };
    let outcome = match run_shigure_guarded(ctx.ir, ctx.control, || {
        solve_fp_system_cascade(&eqs_fp, &invs_fp, dctx.var_order, modulus, &opts, &limits)
    }) {
        Ok(Ok(o)) => o,
        Ok(Err(e)) => return handle_alg_error(dctx, BackendKind::ShigureSolve, e),
        Err(e) => {
            return crate::solve::ariadne_finalize::handle_diag_eval_error(
                dctx,
                vec![BackendKind::ShigureSolve],
                e,
            );
        }
    };
    finalize_system_cascade_outcome(
        dctx,
        outcome,
        CascadeFinalizeCtx {
            eqs_q: &[],
            eqs_fp: Some(&eqs_fp),
            z_affine: None,
            has_open_conditions: !invs_fp.is_empty(),
            modulus: Some(modulus),
        },
    )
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

fn rat_within_bits(r: &Rat, max_bits: u64) -> bool {
    r.num().bits() <= max_bits && r.den().bits() <= max_bits
}

fn checked_rat_mul_opt(a: &Rat, b: &Rat, max_bits: u64) -> Option<Rat> {
    if a.is_zero() || b.is_zero() {
        return Some(Rat::zero());
    }
    let guard = max_bits.saturating_mul(2);
    if a.num().bits().saturating_add(b.num().bits()) > guard
        || a.den().bits().saturating_add(b.den().bits()) > guard
    {
        return None;
    }
    let prod = a.clone() * b.clone();
    rat_within_bits(&prod, max_bits).then_some(prod)
}

/// 1 変数以下・1 次以下の `PolyExpr` を有理数係数 `(var, coeff, offset)`（`coeff * var + offset`）へ正規化する（共有 DAG メモ化反復走査＋ビット長・中断ガード付き）。
fn eval_affine_q_form(expr: &PolyExpr) -> Option<(Option<String>, Rat, Rat)> {
    enum Frame<'a> {
        Visit(&'a PolyExpr),
        Memoize(usize),
        Neg,
        AddSub { is_sub: bool },
        Mul,
        Pow(u32),
    }

    let max_bits = archsig_shigure::control::limit_get(|l| l.max_bigint_bits);
    let mut work = vec![Frame::Visit(expr)];
    let mut vals: Vec<(Option<String>, Rat, Rat)> = Vec::new();
    let mut memo: std::collections::HashMap<usize, (Option<String>, Rat, Rat)> =
        std::collections::HashMap::new();
    while let Some(frame) = work.pop() {
        if archsig_shigure::control::is_cancelled().is_some() {
            return None;
        }
        match frame {
            Frame::Visit(node) => match node {
                PolyExpr::Const(lit) => {
                    let r = lit.to_rat_non_fp()?;
                    if !rat_within_bits(&r, max_bits) {
                        return None;
                    }
                    vals.push((None, Rat::zero(), r));
                }
                PolyExpr::ParamVar(v) => vals.push((Some(v.clone()), Rat::one(), Rat::zero())),
                PolyExpr::Neg(inner) => {
                    let ptr = node as *const PolyExpr as usize;
                    if let Some(c) = memo.get(&ptr) {
                        vals.push(c.clone());
                    } else {
                        work.push(Frame::Memoize(ptr));
                        work.push(Frame::Neg);
                        work.push(Frame::Visit(inner));
                    }
                }
                PolyExpr::Add(lhs, rhs) | PolyExpr::Sub(lhs, rhs) => {
                    let ptr = node as *const PolyExpr as usize;
                    if let Some(c) = memo.get(&ptr) {
                        vals.push(c.clone());
                    } else {
                        work.push(Frame::Memoize(ptr));
                        work.push(Frame::AddSub {
                            is_sub: matches!(node, PolyExpr::Sub(_, _)),
                        });
                        work.push(Frame::Visit(rhs));
                        work.push(Frame::Visit(lhs));
                    }
                }
                PolyExpr::Mul(lhs, rhs) => {
                    let ptr = node as *const PolyExpr as usize;
                    if let Some(c) = memo.get(&ptr) {
                        vals.push(c.clone());
                    } else {
                        work.push(Frame::Memoize(ptr));
                        work.push(Frame::Mul);
                        work.push(Frame::Visit(rhs));
                        work.push(Frame::Visit(lhs));
                    }
                }
                PolyExpr::Pow(base, exp) => {
                    if *exp == 0 {
                        vals.push((None, Rat::zero(), Rat::one()));
                    } else if *exp == 1 {
                        work.push(Frame::Visit(base));
                    } else if *exp > 64 {
                        return None;
                    } else {
                        let ptr = node as *const PolyExpr as usize;
                        if let Some(c) = memo.get(&ptr) {
                            vals.push(c.clone());
                        } else {
                            work.push(Frame::Memoize(ptr));
                            work.push(Frame::Pow(*exp));
                            work.push(Frame::Visit(base));
                        }
                    }
                }
                PolyExpr::StateVar(_) | PolyExpr::ArgVar(_) | PolyExpr::Unobserved { .. } => {
                    return None;
                }
            },
            Frame::Memoize(ptr) => {
                if let Some(top) = vals.last() {
                    memo.insert(ptr, top.clone());
                }
            }
            Frame::Neg => {
                let (v, a, b) = vals.pop()?;
                vals.push((v, -a, -b));
            }
            Frame::AddSub { is_sub } => {
                let (v2, a2_raw, b2_raw) = vals.pop()?;
                let (v1, a1, b1) = vals.pop()?;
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
                if !rat_within_bits(&a, max_bits) || !rat_within_bits(&b, max_bits) {
                    return None;
                }
                vals.push((if a.is_zero() { None } else { v }, a, b));
            }
            Frame::Mul => {
                let (v2, a2, b2) = vals.pop()?;
                let (v1, a1, b1) = vals.pop()?;
                match (v1, v2) {
                    (None, v) => {
                        let a = checked_rat_mul_opt(&b1, &a2, max_bits)?;
                        let b = checked_rat_mul_opt(&b1, &b2, max_bits)?;
                        vals.push((if a.is_zero() { None } else { v }, a, b));
                    }
                    (v, None) => {
                        let a = checked_rat_mul_opt(&a1, &b2, max_bits)?;
                        let b = checked_rat_mul_opt(&b1, &b2, max_bits)?;
                        vals.push((if a.is_zero() { None } else { v }, a, b));
                    }
                    (Some(_), Some(_)) => return None,
                }
            }
            Frame::Pow(exp) => {
                let (v, _a, b) = vals.pop()?;
                if v.is_some() {
                    return None;
                }
                let mut acc = Rat::one();
                let mut cur = b;
                let mut k = exp;
                while k > 0 {
                    if archsig_shigure::control::is_cancelled().is_some() {
                        return None;
                    }
                    if k & 1 == 1 {
                        acc = checked_rat_mul_opt(&acc, &cur, max_bits)?;
                    }
                    k >>= 1;
                    if k > 0 {
                        cur = checked_rat_mul_opt(&cur, &cur, max_bits)?;
                    }
                }
                vals.push((None, Rat::zero(), acc));
            }
        }
    }
    vals.pop()
}

fn extract_univariate_affine_q(expr: &PolyExpr) -> Option<(String, Rat, Rat)> {
    let (v_opt, a, b) = eval_affine_q_form(expr)?;
    let v = v_opt?;
    (!a.is_zero()).then_some((v, a, b))
}

pub(crate) fn extract_baseline_hint_z(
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

pub(crate) fn extract_baseline_hint_q(
    prob: &LoweredSolveProblem,
    var_order: &VarOrder,
) -> Option<Vec<Rat>> {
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

#[cfg(test)]
mod issue7086_affine_q_tests {
    use super::*;
    use std::sync::Arc;

    #[test]
    fn eval_affine_q_form_bounds_cancelled_param_squaring_dag_without_oom() {
        // c_0 = (p - p) + 2, c_k = c_{k-1} * c_{k-1} (25 steps) + p
        let p = PolyExpr::param("p");
        let zero_p = PolyExpr::diff(p.clone(), p.clone());
        let mut cur = Arc::new(PolyExpr::sum(zero_p, PolyExpr::int(2)));
        for _ in 0..25 {
            cur = Arc::new(PolyExpr::Mul(Arc::clone(&cur), Arc::clone(&cur)));
        }
        let expr = PolyExpr::Add(cur, Arc::new(p));
        assert!(eval_affine_q_form(&expr).is_none());
    }
}
