//! `solve --diagnose` 用：複数ルール族の非横断・退化交差 $\mathrm{Tor}_1^B(B/I_1, B/I_2) \cong (I_1 \cap I_2)/(I_1 I_2)$ 診断
//! （AAT 第12章 §12.5 定理12.9・例12.10・付録C §C.3）。

use crate::shigure_bridge::{CompileCtx, raw_slots_to_keys, run_shigure_guarded};
use crate::solve::algebraic_finalize::algebra_err_to_eval_err_in_snapshot;
use crate::solve::lower::{LoweredConstraint, LoweredSolveProblem};
use archsig_eval::EvalError;
use archsig_ir::{
    BackendKind, Finding, FindingCode, FindingKind, Severity, SourceLocation, UndeterminedCode,
    WireJson,
};
use archsig_shigure::algebra::derived_tor1::{
    DerivedTor1Report, analyze_derived_intersection_tor1,
};
use archsig_shigure::algebra::poly::{AlgebraError, ExprBindings, Poly, VarOrder};
use archsig_shigure::algebra::scalar::{FpElem, Rat};
use archsig_shigure::ir::provenance::MathClause;
use archsig_shigure::ir::term::{CoeffDomain, PolyExpr, ScalarLit};
use num_bigint::BigInt;
use std::collections::BTreeMap;

const MAX_TOR1_GROUPS: usize = 6;

type LoweredGroupPolys<'a, F> = Vec<(&'a str, Vec<Poly<F>>, Vec<SourceLocation>)>;

/// `solve --diagnose` において複数の `invariant` ルール群が存在するとき、
/// イデアル交差商 $(I_1 \cap I_2)/(I_1 I_2)$ の非零元（退化交差・冗長重複）を自動診断する。
pub(crate) fn append_derived_tor1_diagnostics(
    ctx: &CompileCtx<'_>,
    prob: &LoweredSolveProblem,
    backends: &mut Vec<BackendKind>,
    findings: &mut Vec<Finding>,
    certs: &mut BTreeMap<String, WireJson>,
) -> Result<(), EvalError> {
    if !prob.discrete_params.is_empty() || prob.search_vars.is_empty() || prob.equalities.len() < 2
    {
        return Ok(());
    }
    let groups = partition_invariant_groups(&prob.equalities);
    if groups.len() < 2 {
        return Ok(());
    }
    let capped: Vec<(&str, &Vec<&LoweredConstraint>)> = groups
        .iter()
        .take(MAX_TOR1_GROUPS)
        .map(|(k, v)| (k.as_str(), v))
        .collect();

    let Ok(var_order) = VarOrder::new(prob.search_vars.clone()) else {
        return Ok(());
    };
    let bindings = ExprBindings::params_only(&var_order);
    let mut reports_json = Vec::new();
    let mut witness_findings = Vec::new();

    match &prob.domain {
        CoeffDomain::Z | CoeffDomain::Q => {
            let group_polys =
                lower_group_polys_q(ctx, &prob.snapshot_id, &capped, &prob.domain, &bindings)?;
            if group_polys.len() < 2 {
                return Ok(());
            }
            for i in 0..group_polys.len() {
                for j in (i + 1)..group_polys.len() {
                    let (g1_name, p1, locs1) = &group_polys[i];
                    let (g2_name, p2, locs2) = &group_polys[j];
                    let rep =
                        run_tor1_pair(ctx, &prob.snapshot_id, &var_order, p1, p2, Rat::zero())?;
                    record_tor1_pair(
                        g1_name,
                        g2_name,
                        locs1,
                        locs2,
                        &rep,
                        &mut reports_json,
                        &mut witness_findings,
                    );
                }
            }
        }
        CoeffDomain::Fp(p) => {
            let zero_fp =
                match run_shigure_guarded(ctx.ir, ctx.control, || FpElem::try_zero(p.clone())) {
                    Ok(Ok(z)) => z,
                    Ok(Err(AlgebraError::InvalidPrimeModulus { .. })) => {
                        return Err(EvalError::undetermined(
                            UndeterminedCode::UnsupportedCoeffRing,
                            format!("invalid prime modulus {p} for derived Tor1 diagnostic"),
                        ));
                    }
                    Ok(Err(e)) => {
                        return Err(algebra_err_to_eval_err_in_snapshot(
                            Some(&prob.snapshot_id),
                            e,
                        ));
                    }
                    Err(e) => return Err(e),
                };
            let group_polys = lower_group_polys_fp(ctx, &prob.snapshot_id, &capped, p, &bindings)?;
            if group_polys.len() < 2 {
                return Ok(());
            }
            for i in 0..group_polys.len() {
                for j in (i + 1)..group_polys.len() {
                    let (g1_name, p1, locs1) = &group_polys[i];
                    let (g2_name, p2, locs2) = &group_polys[j];
                    let rep =
                        run_tor1_pair(ctx, &prob.snapshot_id, &var_order, p1, p2, zero_fp.clone())?;
                    record_tor1_pair(
                        g1_name,
                        g2_name,
                        locs1,
                        locs2,
                        &rep,
                        &mut reports_json,
                        &mut witness_findings,
                    );
                }
            }
        }
    }

    if !backends.contains(&BackendKind::Diagnostics) {
        backends.push(BackendKind::Diagnostics);
    }
    certs.insert("derived_tor1".to_owned(), WireJson::Arr(reports_json));
    findings.extend(witness_findings);
    Ok(())
}

fn partition_invariant_groups(
    equalities: &[LoweredConstraint],
) -> Vec<(String, Vec<&LoweredConstraint>)> {
    let mut by_qname: BTreeMap<String, Vec<&LoweredConstraint>> = BTreeMap::new();
    let mut by_module: BTreeMap<String, Vec<&LoweredConstraint>> = BTreeMap::new();
    for c in equalities {
        if c.label.starts_with("goal_") || c.label.starts_with("fix_view_") {
            continue;
        }
        let Some((qname_part, _)) = c.label.rsplit_once("_t") else {
            continue;
        };
        let inv_qname = qname_part
            .split_once('.')
            .map_or(qname_part.to_owned(), |_| qname_part.to_owned());
        by_qname.entry(inv_qname.clone()).or_default().push(c);
        if let Some((mod_name, _)) = inv_qname.split_once('.') {
            by_module.entry(mod_name.to_owned()).or_default().push(c);
        }
    }
    if by_module.len() >= 2 {
        by_module.into_iter().collect()
    } else {
        by_qname.into_iter().collect()
    }
}

fn lower_group_polys_q<'a>(
    ctx: &CompileCtx<'_>,
    snap_id: &str,
    groups: &[(&'a str, &Vec<&LoweredConstraint>)],
    domain: &CoeffDomain,
    bindings: &ExprBindings,
) -> Result<LoweredGroupPolys<'a, Rat>, EvalError> {
    let inner = run_shigure_guarded(ctx.ir, ctx.control, || {
        let mut out = Vec::with_capacity(groups.len());
        for (name, cs) in groups {
            let mut polys = Vec::with_capacity(cs.len());
            let mut locs = Vec::new();
            for c in *cs {
                let pe = if matches!(domain, CoeffDomain::Z) {
                    lift_z_poly_to_q(&c.poly)
                } else {
                    c.poly.clone()
                };
                let poly = Poly::from_expr_q(&pe, bindings).map_err(|e| match e {
                    AlgebraError::UnobservedDependency { slots } => {
                        EvalError::undetermined_with_missing(
                            UndeterminedCode::UnobservedDependency,
                            format!("unobserved slots in derived Tor1: {}", slots.join(", ")),
                            raw_slots_to_keys(Some(snap_id), &slots),
                        )
                    }
                    other => algebra_err_to_eval_err_in_snapshot(Some(snap_id), other),
                })?;
                polys.push(poly);
                locs.extend(c.locations.iter().cloned());
            }
            out.push((*name, polys, locs));
        }
        Ok(out)
    });
    match inner {
        Ok(r) => r,
        Err(e) => Err(e),
    }
}

fn lower_group_polys_fp<'a>(
    ctx: &CompileCtx<'_>,
    snap_id: &str,
    groups: &[(&'a str, &Vec<&LoweredConstraint>)],
    p: &num_bigint::BigUint,
    bindings: &ExprBindings,
) -> Result<LoweredGroupPolys<'a, FpElem>, EvalError> {
    let inner = run_shigure_guarded(ctx.ir, ctx.control, || {
        let mut out = Vec::with_capacity(groups.len());
        for (name, cs) in groups {
            let mut polys = Vec::with_capacity(cs.len());
            let mut locs = Vec::new();
            for c in *cs {
                let poly = Poly::from_expr_fp(&c.poly, bindings, p).map_err(|e| match e {
                    AlgebraError::UnobservedDependency { slots } => {
                        EvalError::undetermined_with_missing(
                            UndeterminedCode::UnobservedDependency,
                            format!("unobserved slots in derived Tor1: {}", slots.join(", ")),
                            raw_slots_to_keys(Some(snap_id), &slots),
                        )
                    }
                    other => algebra_err_to_eval_err_in_snapshot(Some(snap_id), other),
                })?;
                polys.push(poly);
                locs.extend(c.locations.iter().cloned());
            }
            out.push((*name, polys, locs));
        }
        Ok(out)
    });
    match inner {
        Ok(r) => r,
        Err(e) => Err(e),
    }
}

fn lift_z_poly_to_q(expr: &PolyExpr) -> PolyExpr {
    enum Frame<'a> {
        Visit(&'a PolyExpr),
        Memoize(usize),
        Neg,
        Add,
        Sub,
        Mul,
        Pow(u32),
    }

    let mut work = vec![Frame::Visit(expr)];
    let mut vals: Vec<PolyExpr> = Vec::new();
    let mut memo: std::collections::HashMap<usize, PolyExpr> = std::collections::HashMap::new();
    while let Some(frame) = work.pop() {
        match frame {
            Frame::Visit(node) => match node {
                PolyExpr::Const(ScalarLit::Z(n)) => vals.push(PolyExpr::Const(ScalarLit::Q {
                    num: n.clone(),
                    den: BigInt::from(1u8),
                })),
                PolyExpr::Neg(a) => {
                    let ptr = node as *const PolyExpr as usize;
                    if let Some(c) = memo.get(&ptr) {
                        vals.push(c.clone());
                    } else {
                        work.push(Frame::Memoize(ptr));
                        work.push(Frame::Neg);
                        work.push(Frame::Visit(a));
                    }
                }
                PolyExpr::Add(a, b) => {
                    let ptr = node as *const PolyExpr as usize;
                    if let Some(c) = memo.get(&ptr) {
                        vals.push(c.clone());
                    } else {
                        work.push(Frame::Memoize(ptr));
                        work.push(Frame::Add);
                        work.push(Frame::Visit(b));
                        work.push(Frame::Visit(a));
                    }
                }
                PolyExpr::Sub(a, b) => {
                    let ptr = node as *const PolyExpr as usize;
                    if let Some(c) = memo.get(&ptr) {
                        vals.push(c.clone());
                    } else {
                        work.push(Frame::Memoize(ptr));
                        work.push(Frame::Sub);
                        work.push(Frame::Visit(b));
                        work.push(Frame::Visit(a));
                    }
                }
                PolyExpr::Mul(a, b) => {
                    let ptr = node as *const PolyExpr as usize;
                    if let Some(c) = memo.get(&ptr) {
                        vals.push(c.clone());
                    } else {
                        work.push(Frame::Memoize(ptr));
                        work.push(Frame::Mul);
                        work.push(Frame::Visit(b));
                        work.push(Frame::Visit(a));
                    }
                }
                PolyExpr::Pow(a, e) => {
                    let ptr = node as *const PolyExpr as usize;
                    if let Some(c) = memo.get(&ptr) {
                        vals.push(c.clone());
                    } else {
                        work.push(Frame::Memoize(ptr));
                        work.push(Frame::Pow(*e));
                        work.push(Frame::Visit(a));
                    }
                }
                other => vals.push(other.clone()),
            },
            Frame::Memoize(ptr) => {
                if let Some(top) = vals.last() {
                    memo.insert(ptr, top.clone());
                }
            }
            Frame::Neg => {
                let a = vals.pop().expect("lift neg");
                vals.push(PolyExpr::negate(a));
            }
            Frame::Add => {
                let b = vals.pop().expect("lift add rhs");
                let a = vals.pop().expect("lift add lhs");
                vals.push(PolyExpr::sum(a, b));
            }
            Frame::Sub => {
                let b = vals.pop().expect("lift sub rhs");
                let a = vals.pop().expect("lift sub lhs");
                vals.push(PolyExpr::diff(a, b));
            }
            Frame::Mul => {
                let b = vals.pop().expect("lift mul rhs");
                let a = vals.pop().expect("lift mul lhs");
                vals.push(PolyExpr::prod(a, b));
            }
            Frame::Pow(e) => {
                let a = vals.pop().expect("lift pow");
                vals.push(PolyExpr::pow(a, e));
            }
        }
    }
    vals.pop().unwrap_or_else(|| expr.clone())
}

fn run_tor1_pair<F: archsig_shigure::algebra::syzygy::FieldCoeff>(
    ctx: &CompileCtx<'_>,
    snap_id: &str,
    vars: &VarOrder,
    i1_gens: &[Poly<F>],
    i2_gens: &[Poly<F>],
    zero_coeff: F,
) -> Result<DerivedTor1Report, EvalError> {
    let limits = ctx.ir.limits.clone();
    let rep = match run_shigure_guarded(ctx.ir, ctx.control, || {
        analyze_derived_intersection_tor1(vars, i1_gens, i2_gens, zero_coeff.clone(), &limits)
    }) {
        Ok(Ok(r)) => r,
        Ok(Err(e)) => return Err(algebra_err_to_eval_err_in_snapshot(Some(snap_id), e)),
        Err(e) => return Err(e),
    };
    if !rep.verified {
        return Err(EvalError::undetermined(
            UndeterminedCode::ApplicabilityConditionNotMet,
            "derived intersection Tor1 independent verification failed".to_owned(),
        ));
    }
    Ok(rep)
}

fn record_tor1_pair(
    g1_name: &str,
    g2_name: &str,
    locs1: &[SourceLocation],
    locs2: &[SourceLocation],
    rep: &DerivedTor1Report,
    reports_json: &mut Vec<WireJson>,
    findings: &mut Vec<Finding>,
) {
    let mut entry = rep.to_json();
    if let WireJson::Obj(ref mut map) = entry {
        map.insert("group_1".to_owned(), WireJson::Str(g1_name.to_owned()));
        map.insert("group_2".to_owned(), WireJson::Str(g2_name.to_owned()));
    }
    reports_json.push(entry);

    if !rep.tor1_nonzero {
        return;
    }
    let mut locs = locs1.to_vec();
    for l in locs2 {
        if !locs.contains(l) {
            locs.push(l.clone());
        }
    }
    let clause = rep
        .math_clauses
        .first()
        .copied()
        .unwrap_or(MathClause::AatCh12Thm12Dot9)
        .stable_id()
        .to_owned();
    let detail = WireJson::obj([
        ("math_clause", WireJson::Str(clause)),
        (
            "vars",
            WireJson::Arr(rep.vars.iter().cloned().map(WireJson::Str).collect()),
        ),
        (
            "common_solution_exists",
            WireJson::Bool(rep.common_solution_exists),
        ),
        (
            "intersection_gb_len",
            WireJson::Nat(rep.intersection_gb_len as u64),
        ),
        ("product_gb_len", WireJson::Nat(rep.product_gb_len as u64)),
        (
            "witness_polys",
            WireJson::Arr(
                rep.tor1_witness_polys
                    .iter()
                    .cloned()
                    .map(WireJson::Str)
                    .collect(),
            ),
        ),
        ("verified", WireJson::Bool(rep.verified)),
    ]);
    findings.push(Finding {
        id: format!("f_diag_tor1_{}", findings.len()),
        kind: FindingKind::Obstruction,
        severity: Severity::Warning,
        code: FindingCode::Domain(
            archsig_ir::DomainFindingCode::DerivedIntersectionTor1Nonzero,
        ),
        title: format!(
            "ルール群 `{g1_name}` と `{g2_name}` が冗長・退化交差しており、微小な仕様変更で不整合が生じやすい構造です（共通因子の例: {}）",
            rep.tor1_witness_polys.join(", ")
        ),
        detail,
        locations: locs,
    });
}
