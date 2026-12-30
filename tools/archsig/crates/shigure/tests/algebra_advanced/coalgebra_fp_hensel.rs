//! Issue #6930: Z-Strong Gröbner・Fp-Gröbner・複製余代数(Thm 4.3)・Hensel-Newton(Lem C.12) 単体回帰テスト。

use archsig_shigure::algebra::MonomialOrder;
use archsig_shigure::algebra::coalgebra::{
    IdempotentChoiceSpec, build_idempotent_constraints_polyexpr,
    check_coalgebra_global_emptiness_fp, check_coalgebra_global_emptiness_q,
    linearize_branch_polyexpr, verify_idempotent_point,
};
use archsig_shigure::algebra::fp_solve::{
    FpAlgebraicOutcome, decide_fp_ideal_membership, quotient_membership_locus_fp,
    solve_fp_algebraic,
};
use archsig_shigure::algebra::groebner_z::StrongGroebnerBasisZ;
use archsig_shigure::algebra::hensel::{
    try_hensel_newton_root_q, try_hensel_newton_root_z, try_prime_power_refutation_z,
};
use archsig_shigure::algebra::poly::{AlgebraError, Poly, VarOrder};
use archsig_shigure::algebra::poly_expr::ExprBindings;
use archsig_shigure::algebra::scalar::{FpElem, Rat, RingCoeff};
use archsig_shigure::ir::term::{CoeffDomain, PolyExpr, ScalarLit};
use archsig_shigure::limits::{ShigureLimits, with_active_limits};
use num_bigint::{BigInt, BigUint};
use std::collections::BTreeSet;

fn pv(s: &str) -> PolyExpr {
    PolyExpr::param(s)
}

fn sv(s: &str) -> PolyExpr {
    PolyExpr::state(s)
}

fn cz(n: i64) -> PolyExpr {
    PolyExpr::int(n)
}

fn fp_const(v: i64, p: u64) -> PolyExpr {
    PolyExpr::Const(ScalarLit::fp(BigInt::from(v), BigUint::from(p)).unwrap())
}

#[test]
fn issue6930_z_strong_groebner_non_principal_torsion_and_limits() {
    let vars = VarOrder::new(vec!["x".into(), "y".into()]).unwrap();
    let bind = ExprBindings::params_only(&vars);
    let limits = ShigureLimits::default();

    // (2x, y) in Z[x,y]
    let g1 = Poly::from_expr_z(&(cz(2) * pv("x")), &bind).unwrap();
    let g2 = Poly::from_expr_z(&pv("y"), &bind).unwrap();
    let origs = vec![g1.clone(), g2.clone()];
    let sgb = StrongGroebnerBasisZ::compute_with_limits(
        &origs,
        vars.clone(),
        MonomialOrder::Grevlex,
        &limits,
    )
    .unwrap();

    // x + y^2 is in Q*(2x, y) ONLY, NOT in Z[x,y]*(2x, y)
    let out_f = Poly::from_expr_z(&(pv("x") + PolyExpr::pow(pv("y"), 2)), &bind).unwrap();
    let mem_res = sgb.membership_with_limits(&out_f, &limits).unwrap();
    assert!(!mem_res.is_member);
    assert!(
        !mem_res.remainder.is_zero(),
        "x+y^2 must not reduce to 0 over Z"
    );

    // 2x + 3*y^2 ∈ Z[x,y]*(2x, y) with verified cofactors
    let in_f = Poly::from_expr_z(
        &(cz(2) * pv("x") + cz(3) * PolyExpr::pow(pv("y"), 2)),
        &bind,
    )
    .unwrap();
    let ok_mem = sgb.membership_with_limits(&in_f, &limits).unwrap();
    assert!(ok_mem.is_member);
    assert!(ok_mem.verified);
    let mut recon = Poly::zero(2, BigInt::from(0));
    for (c, g) in ok_mem.cofactors.iter().zip(&origs) {
        recon = recon.add(&c.mul(g));
    }
    assert_eq!(recon, in_f);

    // Torsion / unit test: (2, 3) = (1) in Z[x, y]
    let two = Poly::from_expr_z(&cz(2), &bind).unwrap();
    let three = Poly::from_expr_z(&cz(3), &bind).unwrap();
    let unit_sgb = StrongGroebnerBasisZ::compute_with_limits(
        &[two, three],
        vars.clone(),
        MonomialOrder::Grevlex,
        &limits,
    )
    .unwrap();
    let ew = unit_sgb
        .empty_witness_with_limits(&limits)
        .unwrap()
        .unwrap();
    assert!(ew.verified);

    // Limit check: max_buchberger_pairs = 0 stops cleanly
    let tight = ShigureLimits {
        max_buchberger_pairs: 0,
        ..ShigureLimits::default()
    };
    let res =
        StrongGroebnerBasisZ::compute_with_limits(&[g1, g2], vars, MonomialOrder::Grevlex, &tight);
    assert!(matches!(
        res,
        Err(AlgebraError::ResourceLimitExceeded { .. })
    ));
}

#[test]
fn issue6930_fp_groebner_large_prime_cantor_zassenhaus_and_quotient() {
    let p_big = BigUint::from(1_000_003u64);
    let limits = ShigureLimits::default();

    // 1. Large prime Fp(1000003): k^2 - 4 = 0, invertible k - 2 != 0 => unique k = -2 = 1000001
    let vars = VarOrder::new(vec!["k".into()]).unwrap();
    let bind = ExprBindings::params_only(&vars);
    let eq = Poly::from_expr_fp(
        &(PolyExpr::pow(pv("k"), 2) - fp_const(4, 1_000_003)),
        &bind,
        &p_big,
    )
    .unwrap();
    let inv = Poly::from_expr_fp(&(pv("k") - fp_const(2, 1_000_003)), &bind, &p_big).unwrap();
    let out =
        solve_fp_algebraic(std::slice::from_ref(&eq), &[inv], &vars, &p_big, 8, &limits).unwrap();
    match out {
        FpAlgebraicOutcome::Solutions(sols) => {
            assert_eq!(sols.len(), 1);
            assert_eq!(
                sols[0][0],
                FpElem::new(BigInt::from(1_000_001), p_big.clone()).unwrap()
            );
        }
        other => panic!("expected unique solution -2 mod 1000003, got {other:?}"),
    }

    // 2. k^2 + 1 = 0 over Fp(1000003) (p ≡ 3 mod 4 => no solution)
    let eq_empty = Poly::from_expr_fp(
        &(PolyExpr::pow(pv("k"), 2) + fp_const(1, 1_000_003)),
        &bind,
        &p_big,
    )
    .unwrap();
    let empty_out = solve_fp_algebraic(&[eq_empty], &[], &vars, &p_big, 8, &limits).unwrap();
    assert!(matches!(empty_out, FpAlgebraicOutcome::Empty { .. }));

    // 3. Fp-Gröbner ideal membership
    let p5 = BigUint::from(5u64);
    let z5 = FpElem::zero(p5.clone()).unwrap();
    let xy = VarOrder::new(vec!["x".into(), "y".into()]).unwrap();
    let bxy = ExprBindings::params_only(&xy);
    let px2 = Poly::from_expr_fp(&PolyExpr::pow(pv("x"), 2), &bxy, &p5).unwrap();
    let py2 = Poly::from_expr_fp(&PolyExpr::pow(pv("y"), 2), &bxy, &p5).unwrap();
    let px = Poly::from_expr_fp(&pv("x"), &bxy, &p5).unwrap();
    assert!(!decide_fp_ideal_membership(&px, &[px2, py2], &xy, &z5, &limits).unwrap());

    // 4. Parametric multi-generator Fp quotient requiring y-direction S-poly completion:
    // state_vars=[y1, y2], param_vars=[c], gens=[y1 - c*y2, y1 - y2^2], target=c*y2 - y2^2
    let param_order = VarOrder::new(vec!["c".into()]).unwrap();
    let (_, sp_bind) =
        ExprBindings::from_slices(&["y1".into(), "y2".into()], &[], &["c".into()]).unwrap();
    let g_a = Poly::from_expr_fp(
        &PolyExpr::Sub(
            std::sync::Arc::new(sv("y1")),
            std::sync::Arc::new(PolyExpr::Mul(
                std::sync::Arc::new(pv("c")),
                std::sync::Arc::new(sv("y2")),
            )),
        ),
        &sp_bind,
        &p5,
    )
    .unwrap();
    let g_b = Poly::from_expr_fp(
        &PolyExpr::Sub(
            std::sync::Arc::new(sv("y1")),
            std::sync::Arc::new(PolyExpr::pow(sv("y2"), 2)),
        ),
        &sp_bind,
        &p5,
    )
    .unwrap();
    let tgt_ok = Poly::from_expr_fp(
        &PolyExpr::Sub(
            std::sync::Arc::new(PolyExpr::Mul(
                std::sync::Arc::new(pv("c")),
                std::sync::Arc::new(sv("y2")),
            )),
            std::sync::Arc::new(PolyExpr::pow(sv("y2"), 2)),
        ),
        &sp_bind,
        &p5,
    )
    .unwrap();
    let tgt_y1 = Poly::from_expr_fp(&sv("y1"), &sp_bind, &p5).unwrap();
    let tgt_y2 = Poly::from_expr_fp(&sv("y2"), &sp_bind, &p5).unwrap();
    let strata_ok = quotient_membership_locus_fp(
        &tgt_ok,
        &[g_a.clone(), g_b.clone()],
        2,
        &param_order,
        &z5,
        &limits,
    )
    .unwrap();
    assert!(
        !strata_ok.is_empty(),
        "y-S-poly makes c*y2 - y2^2 ∈ (y1 - c*y2, y1 - y2^2)"
    );

    // On V(c) (c = 0), g_a = y1, so y1 ∈ (y1 - c*y2, y1 - y2^2) holds on the stratum c = 0
    let strata_y1 = quotient_membership_locus_fp(
        &tgt_y1,
        &[g_a.clone(), g_b.clone()],
        2,
        &param_order,
        &z5,
        &limits,
    )
    .unwrap();
    assert_eq!(strata_y1.len(), 1);
    let c_zero =
        Poly::from_expr_fp(&pv("c"), &ExprBindings::params_only(&param_order), &p5).unwrap();
    assert!(strata_y1[0].equations.iter().any(|eq| {
        eq == &c_zero
            || eq
                .eval_at(std::slice::from_ref(&z5))
                .is_ok_and(|v| v.coeff_is_zero())
    }));
    assert!(strata_y1[0].equations.iter().any(|eq| {
        !eq.eval_at(&[FpElem::new(BigInt::from(1), p5.clone()).unwrap()])
            .unwrap()
            .coeff_is_zero()
    }));

    // Whereas y2 ∉ (y1 - c*y2, y1 - y2^2) for ALL c ∈ Fp(5)
    let strata_bad =
        quotient_membership_locus_fp(&tgt_y2, &[g_a, g_b], 2, &param_order, &z5, &limits).unwrap();
    assert!(
        strata_bad.is_empty(),
        "y2 ∉ (y1 - c*y2, y1 - y2^2) over Fp(5)[c]"
    );

    // Regression (Finding #3): y - x^2 = 0 with invertible x and max_solutions = 1
    // must skip (0, 0) on the Zariski closure without consuming max_solutions.
    let p_big = BigUint::from(1_000_003u64);
    let xy_vars = VarOrder::new(vec!["x".into(), "y".into()]).unwrap();
    let xy_bind = ExprBindings::params_only(&xy_vars);
    let eq_parabola =
        Poly::from_expr_fp(&(pv("y") - PolyExpr::pow(pv("x"), 2)), &xy_bind, &p_big).unwrap();
    let inv_x = Poly::from_expr_fp(&pv("x"), &xy_bind, &p_big).unwrap();
    let fp_res =
        solve_fp_algebraic(&[eq_parabola], &[inv_x], &xy_vars, &p_big, 1, &limits).unwrap();
    match fp_res {
        FpAlgebraicOutcome::Solutions(pts) => {
            assert_eq!(pts.len(), 1);
            assert!(
                !pts[0][0].is_zero(),
                "(0, 0) violates invertible x and must be skipped"
            );
        }
        other => panic!("expected 1 open point on parabola with x != 0, got {other:?}"),
    }
}

#[test]
fn issue6930_coalgebra_theorem_4_3_emptiness_and_idempotents() {
    let spec = IdempotentChoiceSpec {
        choice_name: "mode".into(),
        indicator_vars: vec!["a0".into(), "a1".into()],
    };
    let c_q = build_idempotent_constraints_polyexpr(&spec, &CoeffDomain::Q);
    assert_eq!(c_q.len(), 4);
    let lin = linearize_branch_polyexpr(
        &spec.indicator_vars,
        &[
            pv("x") - PolyExpr::rat(1, 1).unwrap(),
            pv("x") - PolyExpr::rat(2, 1).unwrap(),
        ],
        &ScalarLit::rat(0, 1).unwrap(),
    );
    let vars = VarOrder::new(vec!["a0".into(), "a1".into(), "x".into()]).unwrap();
    let bind = ExprBindings::params_only(&vars);
    let limits = ShigureLimits::default();

    let mut eqs: Vec<_> = c_q
        .iter()
        .map(|e| Poly::from_expr_q(e, &bind).unwrap())
        .collect();
    eqs.push(Poly::from_expr_q(&lin, &bind).unwrap());

    // Add x - 3 = 0 => empty across ALL branches
    let mut eqs_empty = eqs.clone();
    eqs_empty.push(Poly::from_expr_q(&(pv("x") - PolyExpr::rat(3, 1).unwrap()), &bind).unwrap());
    let empty_res =
        check_coalgebra_global_emptiness_q(&eqs_empty, &[], &[vec![0, 1]], &vars, &limits).unwrap();
    assert!(empty_res.is_empty);
    assert!(empty_res.empty_witness.unwrap().verified);

    // Without x - 3 = 0 => nonempty
    let non_empty =
        check_coalgebra_global_emptiness_q(&eqs, &[], &[vec![0, 1]], &vars, &limits).unwrap();
    assert!(!non_empty.is_empty);

    // Same global emptiness over Fp(7)
    let p7 = BigUint::from(7u64);
    let z7 = FpElem::zero(p7.clone()).unwrap();
    let c_fp = build_idempotent_constraints_polyexpr(&spec, &CoeffDomain::Fp(p7.clone()));
    let lin_fp = linearize_branch_polyexpr(
        &spec.indicator_vars,
        &[pv("x") - fp_const(1, 7), pv("x") - fp_const(2, 7)],
        &ScalarLit::fp(BigInt::from(0), p7.clone()).unwrap(),
    );
    let mut fp_eqs: Vec<_> = c_fp
        .iter()
        .map(|e| Poly::from_expr_fp(e, &bind, &p7).unwrap())
        .collect();
    fp_eqs.push(Poly::from_expr_fp(&lin_fp, &bind, &p7).unwrap());
    fp_eqs.push(Poly::from_expr_fp(&(pv("x") - fp_const(3, 7)), &bind, &p7).unwrap());
    let fp_empty =
        check_coalgebra_global_emptiness_fp(&fp_eqs, &[], &[vec![0, 1]], &vars, &z7, &limits)
            .unwrap();
    assert!(fp_empty.is_empty);

    // verify_idempotent_point checks
    assert_eq!(
        verify_idempotent_point(&[Rat::from_int(0), Rat::from_int(1)]),
        Some(1)
    );
    assert_eq!(
        verify_idempotent_point(&[Rat::from_int(1), Rat::from_int(1)]),
        None
    );
    assert_eq!(
        verify_idempotent_point(&[Rat::from_int(2), Rat::from_int(-1)]),
        None
    );

    // unique_indicator_names avoids collisions
    let existing = BTreeSet::from(["__idem_0_0".to_owned()]);
    let names = archsig_shigure::algebra::unique_indicator_names(&existing, 0, 2);
    assert!(!names.iter().any(|n| n == "__idem_0_0"));
    assert_eq!(names.len(), 2);
}

#[test]
fn issue6930_hensel_lemma_c12_refutation_and_newton_lifting() {
    let limits = ShigureLimits::default();
    let vars = VarOrder::new(vec!["k".into()]).unwrap();
    let bind = ExprBindings::params_only(&vars);

    // k^2 - 2 = 0 has mod 4 local obstruction in Z
    let k2m2 = Poly::from_expr_z(&(PolyExpr::pow(pv("k"), 2) - cz(2)), &bind).unwrap();
    let obs = try_prime_power_refutation_z(&[k2m2], &[], 1, &limits)
        .unwrap()
        .unwrap();
    assert!(obs.verified);

    // Hasse counterexample: (k^2 - 17)(k^2 - 13)(k^2 - 221) = 0 passes mod p^k for all p^k -> returns None
    let hasse = Poly::from_expr_z(
        &((PolyExpr::pow(pv("k"), 2) - cz(17))
            * (PolyExpr::pow(pv("k"), 2) - cz(13))
            * (PolyExpr::pow(pv("k"), 2) - cz(221))),
        &bind,
    )
    .unwrap();
    assert!(
        try_prime_power_refutation_z(std::slice::from_ref(&hasse), &[], 1, &limits)
            .unwrap()
            .is_none()
    );
    assert!(
        try_hensel_newton_root_z(&[hasse], &[], 1, None, &limits)
            .unwrap()
            .is_none()
    );

    // Large simple Z root via quadratic Hensel-Newton lift: k^2 - 123454321 = 0 (roots ±11111)
    let big_sq = Poly::from_expr_z(&(PolyExpr::pow(pv("k"), 2) - cz(123_454_321)), &bind).unwrap();
    let w_z = try_hensel_newton_root_z(std::slice::from_ref(&big_sq), &[], 1, None, &limits)
        .unwrap()
        .expect("must lift ±11111 via quadratic Hensel-Newton");
    assert!(w_z.verified);
    assert!(big_sq.eval_at(&w_z.point).unwrap().coeff_is_zero());

    // Q soundness separation: 4*k^2 - 1 = 0 has rational root ±1/2 despite mod 2 integer obstruction
    let q_vars = VarOrder::new(vec!["k".into()]).unwrap();
    let q_bind = ExprBindings::params_only(&q_vars);
    let q_poly = Poly::from_expr_q(
        &(PolyExpr::rat(4, 1).unwrap() * PolyExpr::pow(pv("k"), 2) - PolyExpr::rat(1, 1).unwrap()),
        &q_bind,
    )
    .unwrap();
    let w_q = try_hensel_newton_root_q(std::slice::from_ref(&q_poly), &[], 1, None, &limits)
        .unwrap()
        .expect("must reconstruct ±1/2 in Q");
    assert!(w_q.verified);
    assert!(q_poly.eval_at(&w_q.point).unwrap().coeff_is_zero());

    // Multivariable with baseline hint
    let xy = VarOrder::new(vec!["x".into(), "y".into()]).unwrap();
    let bxy = ExprBindings::params_only(&xy);
    let e1 = Poly::from_expr_z(
        &(PolyExpr::pow(pv("x"), 2) + PolyExpr::pow(pv("y"), 2) - cz(25)),
        &bxy,
    )
    .unwrap();
    let e2 = Poly::from_expr_z(&(pv("x") - pv("y") - cz(1)), &bxy).unwrap();
    let hint = vec![BigInt::from(3), BigInt::from(2)];
    let w_xy = with_active_limits(&limits, || {
        try_hensel_newton_root_z(&[e1.clone(), e2.clone()], &[], 2, Some(&hint), &limits)
    })
    .unwrap()
    .expect("must solve multivariable Pythagorean system");
    assert!(w_xy.verified);
    assert!(e1.eval_at(&w_xy.point).unwrap().coeff_is_zero());
    assert!(e2.eval_at(&w_xy.point).unwrap().coeff_is_zero());

    // Regression (Finding #2): mismatched num_vars on invs_z must return ArityMismatch, not false obstruction
    let bad_inv = Poly::from_expr_z(&pv("x"), &bxy).unwrap();
    let err = try_prime_power_refutation_z(&[], &[bad_inv], 1, &limits);
    assert!(
        matches!(
            err,
            Err(AlgebraError::ArityMismatch {
                expected: 1,
                actual: 2
            })
        ),
        "expected ArityMismatch for invs_z, got {err:?}"
    );
}
