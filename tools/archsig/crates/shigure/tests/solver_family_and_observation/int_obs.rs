//! AAT 第16章 §16.12・付録 C §C.5–C.7 `integer_obstruction` 単体テスト。

use archsig_shigure::ShigureLimits;
use archsig_shigure::ir::int_obs::{
    IntObsComplexSpec, IntObsPeriodBoundSpec, IntObsRepairCheckSpec, IntObsTaskSpec,
    IntObsZeroReflectionSpec, validate_int_obs_task,
};
use archsig_shigure::ir::provenance::{OriginKind, Provenance, SourceRef};
use archsig_shigure::ir::result::{SilenceReason, Verdict};
use archsig_shigure::ir::term::{CoeffDomain, ScalarLit};
use archsig_shigure::limits::with_active_limits;
use archsig_shigure::solver::solve_integer_obstruction_task;
use std::collections::BTreeMap;

fn test_provenance() -> Provenance {
    Provenance::new(
        vec![
            SourceRef::new("o1", OriginKind::StaticAnalysis).with_location(
                "s1",
                "src/mod.rs",
                None,
            ),
        ],
        Vec::new(),
    )
}

fn lit_for(domain: &CoeffDomain, n: i64) -> ScalarLit {
    match domain {
        CoeffDomain::Z => ScalarLit::int(n),
        CoeffDomain::Q => ScalarLit::rat(n, 1).unwrap(),
        CoeffDomain::Fp(p) => ScalarLit::fp(n.into(), p.clone()).unwrap(),
    }
}

fn vec_for(domain: &CoeffDomain, vals: &[i64]) -> Vec<ScalarLit> {
    vals.iter().map(|&v| lit_for(domain, v)).collect()
}

fn mat_for(domain: &CoeffDomain, rows: &[&[i64]]) -> Vec<Vec<ScalarLit>> {
    rows.iter().map(|r| vec_for(domain, r)).collect()
}

fn run_task(spec: IntObsTaskSpec) -> archsig_shigure::ir::result::SolverOutcome {
    let checked = validate_int_obs_task(spec, test_provenance()).expect("valid int_obs task");
    solve_integer_obstruction_task(&checked)
}

#[test]
fn ex_16_30_repair_unsolvable_mod_4_and_cone_non_reflection_witness() {
    let z = CoeffDomain::Z;
    let out = run_task(IntObsTaskSpec {
        name: "Ex1630".to_owned(),
        coeff_domain: z.clone(),
        unobserved_slots: Vec::new(),
        complex: IntObsComplexSpec {
            name: "S".into(),
            dims: vec![0, 1, 1],
            diffs: BTreeMap::from([(1, mat_for(&z, &[&[-2]]))]),
        },
        target_complex: Some(IntObsComplexSpec {
            name: "T".into(),
            dims: vec![0, 1, 1],
            diffs: BTreeMap::from([(1, mat_for(&z, &[&[-2]]))]),
        }),
        repair_check: Some(IntObsRepairCheckSpec {
            degree: 2,
            cocycle: vec_for(&z, &[1]),
        }),
        zero_reflection: Some(IntObsZeroReflectionSpec {
            degree: 2,
            maps: BTreeMap::from([(1, mat_for(&z, &[&[2]])), (2, mat_for(&z, &[&[2]]))]),
        }),
        period_bound: None,
    });
    assert_eq!(out.verdict, Verdict::Refuted);
    let det = out.integer_obstruction().cloned().unwrap();
    assert!(det.all_reeval_verified);
    let rc = det.repair_check.as_ref().unwrap();
    assert_eq!(rc.g_n, "4");
    assert_eq!(
        rc.rational_repair.as_ref().unwrap(),
        &vec!["-1/2".to_owned()]
    );
    assert_eq!(rc.harmonic_norm_sq, "0");
    assert_eq!(rc.prime_power_checks.len(), 1);
    assert_eq!(rc.prime_power_checks[0].prime, "2");
    assert_eq!(rc.prime_power_checks[0].exponent, 2);
    assert!(!rc.prime_power_checks[0].solvable);
    assert!(rc.prime_power_checks[0].residue_verified);
    assert!(rc.integer_repair.is_none());
    assert!(!rc.snf_solvable);
    assert!(rc.crt_agrees_with_snf);

    let zr = det.zero_reflection.as_ref().unwrap();
    assert!(!zr.zero_reflecting);
    let w = zr.non_reflection_witness.as_ref().unwrap();
    assert!(w.c_cocycle_verified);
    assert!(w.cone_relation_verified);
    assert!(w.not_coboundary_verified);
}

#[test]
fn crt_solvable_and_torsion_free_g_2_cases() {
    let z = CoeffDomain::Z;
    let out = run_task(IntObsTaskSpec {
        name: "CrtOk".to_owned(),
        coeff_domain: z.clone(),
        unobserved_slots: Vec::new(),
        complex: IntObsComplexSpec {
            name: "C".into(),
            dims: vec![2, 2],
            diffs: BTreeMap::from([(0, mat_for(&z, &[&[2, 0], &[0, 3]]))]),
        },
        target_complex: None,
        repair_check: Some(IntObsRepairCheckSpec {
            degree: 1,
            cocycle: vec_for(&z, &[4, -9]),
        }),
        zero_reflection: None,
        period_bound: None,
    });
    assert_eq!(out.verdict, Verdict::Established);
    let rc = out
        .integer_obstruction()
        .as_ref()
        .unwrap()
        .repair_check
        .as_ref()
        .unwrap();
    assert_eq!(rc.g_n, "36");
    assert_eq!(rc.prime_power_checks.len(), 2);
    assert_eq!(
        rc.integer_repair.as_ref().unwrap(),
        &vec!["2".to_owned(), "-3".to_owned()]
    );
    assert!(rc.crt_agrees_with_snf);

    // A = (1, 1)^T has g_1 = 2 yet torsion-free cokernel
    let out_tf = run_task(IntObsTaskSpec {
        name: "TorsionFreeG2".to_owned(),
        coeff_domain: z.clone(),
        unobserved_slots: Vec::new(),
        complex: IntObsComplexSpec {
            name: "C".into(),
            dims: vec![1, 2],
            diffs: BTreeMap::from([(0, mat_for(&z, &[&[1], &[1]]))]),
        },
        target_complex: None,
        repair_check: Some(IntObsRepairCheckSpec {
            degree: 1,
            cocycle: vec_for(&z, &[3, 3]),
        }),
        zero_reflection: None,
        period_bound: None,
    });
    assert_eq!(out_tf.verdict, Verdict::Established);
    let rc_tf = out_tf
        .integer_obstruction()
        .as_ref()
        .unwrap()
        .repair_check
        .as_ref()
        .unwrap();
    assert_eq!(rc_tf.g_n, "2");
    assert_eq!(
        rc_tf.integer_repair.as_ref().unwrap(),
        &vec!["3".to_owned()]
    );
    assert!(rc_tf.crt_agrees_with_snf);
}

#[test]
fn ex_c8_two_term_and_oriented_triangle_plus_prop_c9() {
    let z = CoeffDomain::Z;
    let out_two = run_task(IntObsTaskSpec {
        name: "TwoTermM5".to_owned(),
        coeff_domain: z.clone(),
        unobserved_slots: Vec::new(),
        complex: IntObsComplexSpec {
            name: "C".into(),
            dims: vec![1, 1],
            diffs: BTreeMap::from([(0, mat_for(&z, &[&[5]]))]),
        },
        target_complex: None,
        repair_check: None,
        zero_reflection: None,
        period_bound: Some(IntObsPeriodBoundSpec {
            degree: 1,
            cocycle: Some(vec_for(&z, &[1])),
            cycle_basis: None,
        }),
    });
    assert_eq!(out_two.verdict, Verdict::Established);
    let pb2 = out_two
        .integer_obstruction()
        .as_ref()
        .unwrap()
        .period_bound
        .as_ref()
        .unwrap();
    assert!(pb2.alternating_product_verified);
    assert_eq!(pb2.alternating_product_lhs, "25");
    assert_eq!(pb2.torsion_order, "5");
    assert_eq!(pb2.betti_number, 0);
    assert_eq!(pb2.harmonic_norm_sq.as_deref(), Some("0"));
    assert_eq!(
        pb2.degree_invariants[1].g_k_divisibility_verified,
        Some(true)
    );

    let out_tri = run_task(IntObsTaskSpec {
        name: "OrientedTriangle".to_owned(),
        coeff_domain: z.clone(),
        unobserved_slots: Vec::new(),
        complex: IntObsComplexSpec {
            name: "C".into(),
            dims: vec![3, 3],
            diffs: BTreeMap::from([(0, mat_for(&z, &[&[-1, 1, 0], &[0, -1, 1], &[1, 0, -1]]))]),
        },
        target_complex: None,
        repair_check: None,
        zero_reflection: None,
        period_bound: Some(IntObsPeriodBoundSpec {
            degree: 1,
            cocycle: Some(vec_for(&z, &[1, 0, 0])),
            cycle_basis: None,
        }),
    });
    assert_eq!(out_tri.verdict, Verdict::Established);
    let pbt = out_tri
        .integer_obstruction()
        .as_ref()
        .unwrap()
        .period_bound
        .as_ref()
        .unwrap();
    assert!(pbt.alternating_product_verified);
    assert_eq!(pbt.alternating_product_lhs, "9");
    assert_eq!(pbt.degree_invariants[0].eta_k, "9");
    assert_eq!(
        pbt.degree_invariants[0].harmonic_regulator_sq.as_deref(),
        Some("3")
    );
    assert_eq!(
        pbt.degree_invariants[1].harmonic_regulator_sq.as_deref(),
        Some("1/3")
    );
    assert_eq!(pbt.betti_number, 1);
    assert_eq!(pbt.period_lower_bound_sq.as_deref(), Some("1/3"));
    assert_eq!(pbt.harmonic_norm_sq.as_deref(), Some("1/3"));
    assert_eq!(pbt.lower_bound_satisfied, Some(true));
}

#[test]
fn fail_closed_on_missing_obs_non_z_and_dim_limit() {
    let z = CoeffDomain::Z;
    let out_missing = run_task(IntObsTaskSpec {
        name: "MissingObs".to_owned(),
        coeff_domain: z.clone(),
        unobserved_slots: vec!["Ch16T.Mod.missing_u".to_owned()],
        complex: IntObsComplexSpec {
            name: "C".into(),
            dims: vec![1, 1],
            diffs: BTreeMap::from([(0, mat_for(&z, &[&[2]]))]),
        },
        target_complex: None,
        repair_check: Some(IntObsRepairCheckSpec {
            degree: 1,
            cocycle: vec_for(&z, &[0]),
        }),
        zero_reflection: None,
        period_bound: None,
    });
    assert!(matches!(out_missing.verdict, Verdict::Undetermined(_)));

    let q = CoeffDomain::Q;
    let out_q = run_task(IntObsTaskSpec {
        name: "NonZ".to_owned(),
        coeff_domain: q.clone(),
        unobserved_slots: Vec::new(),
        complex: IntObsComplexSpec {
            name: "C".into(),
            dims: vec![1, 1],
            diffs: BTreeMap::from([(0, mat_for(&q, &[&[2]]))]),
        },
        target_complex: None,
        repair_check: Some(IntObsRepairCheckSpec {
            degree: 1,
            cocycle: vec_for(&q, &[1]),
        }),
        zero_reflection: None,
        period_bound: None,
    });
    assert!(matches!(out_q.verdict, Verdict::Undetermined(_)));

    let task_dim = validate_int_obs_task(
        IntObsTaskSpec {
            name: "DimTest".to_owned(),
            coeff_domain: z.clone(),
            unobserved_slots: Vec::new(),
            complex: IntObsComplexSpec {
                name: "C".into(),
                dims: vec![2, 2],
                diffs: BTreeMap::from([(0, mat_for(&z, &[&[2, 0], &[0, 3]]))]),
            },
            target_complex: None,
            repair_check: Some(IntObsRepairCheckSpec {
                degree: 1,
                cocycle: vec_for(&z, &[4, -9]),
            }),
            zero_reflection: None,
            period_bound: None,
        },
        test_provenance(),
    )
    .expect("valid DimTest task");
    let lim = ShigureLimits {
        max_int_obs_dim: 1,
        ..ShigureLimits::default()
    };
    let out_lim = with_active_limits(&lim, || solve_integer_obstruction_task(&task_dim));
    assert!(matches!(out_lim.verdict, Verdict::Undetermined(_)));

    // max_prime_factor_steps limit exceedance
    let task_ps = validate_int_obs_task(
        IntObsTaskSpec {
            name: "PrimeStepsLim".to_owned(),
            coeff_domain: z.clone(),
            unobserved_slots: Vec::new(),
            complex: IntObsComplexSpec {
                name: "C".into(),
                dims: vec![1, 1],
                diffs: BTreeMap::from([(0, mat_for(&z, &[&[323]]))]),
            },
            target_complex: None,
            repair_check: Some(IntObsRepairCheckSpec {
                degree: 1,
                cocycle: vec_for(&z, &[1]),
            }),
            zero_reflection: None,
            period_bound: None,
        },
        test_provenance(),
    )
    .expect("valid PrimeStepsLim task");
    let lim_ps = ShigureLimits {
        max_prime_factor_steps: 2,
        ..ShigureLimits::default()
    };
    let out_ps = with_active_limits(&lim_ps, || solve_integer_obstruction_task(&task_ps));
    assert!(matches!(
        out_ps.verdict,
        Verdict::Undetermined(SilenceReason::ResourceLimitExceeded {
            ref limit_name,
            ..
        }) if limit_name == "max_prime_factor_steps"
    ));
}

#[test]
fn explicit_cycle_basis_nonzero_harmonic_and_degree_zero_edge_cases() {
    let z = CoeffDomain::Z;
    // 1. Valid explicit Z-basis [1, 1, 1] vs non-primitive [2, 2, 2] vs wrong count vs non-cycle
    let build_cb_task = |basis: Vec<Vec<ScalarLit>>| IntObsTaskSpec {
        name: "CycleBasisOk".to_owned(),
        coeff_domain: z.clone(),
        unobserved_slots: Vec::new(),
        complex: IntObsComplexSpec {
            name: "Tri".into(),
            dims: vec![3, 3],
            diffs: BTreeMap::from([(0, mat_for(&z, &[&[-1, 1, 0], &[0, -1, 1], &[1, 0, -1]]))]),
        },
        target_complex: None,
        repair_check: None,
        zero_reflection: None,
        period_bound: Some(IntObsPeriodBoundSpec {
            degree: 1,
            cocycle: Some(vec_for(&z, &[1, 0, 0])),
            cycle_basis: Some(basis),
        }),
    };

    let out_cb_ok = run_task(build_cb_task(mat_for(&z, &[&[1, 1, 1]])));
    assert_eq!(out_cb_ok.verdict, Verdict::Established);
    let pb_ok = out_cb_ok
        .integer_obstruction()
        .as_ref()
        .unwrap()
        .period_bound
        .as_ref()
        .unwrap();
    assert_eq!(pb_ok.cycle_basis, vec![vec!["1", "1", "1"]]);
    assert_eq!(pb_ok.period_lower_bound_sq.as_deref(), Some("1/3"));

    let out_np = run_task(build_cb_task(mat_for(&z, &[&[2, 2, 2]])));
    assert!(matches!(out_np.verdict, Verdict::Undetermined(_)));

    let out_wc = run_task(build_cb_task(Vec::new()));
    assert!(matches!(out_wc.verdict, Verdict::Undetermined(_)));

    // 2. Nonzero harmonic projection h_1(z) != 0 in repair_check
    let out_h = run_task(IntObsTaskSpec {
        name: "NonzeroHarmonic".to_owned(),
        coeff_domain: z.clone(),
        unobserved_slots: Vec::new(),
        complex: IntObsComplexSpec {
            name: "C".into(),
            dims: vec![1, 2],
            diffs: BTreeMap::from([(0, mat_for(&z, &[&[1], &[1]]))]),
        },
        target_complex: None,
        repair_check: Some(IntObsRepairCheckSpec {
            degree: 1,
            cocycle: vec_for(&z, &[1, 0]),
        }),
        zero_reflection: None,
        period_bound: None,
    });
    assert_eq!(out_h.verdict, Verdict::Refuted);
    let rc_h = out_h
        .integer_obstruction()
        .as_ref()
        .unwrap()
        .repair_check
        .as_ref()
        .unwrap();
    assert_eq!(rc_h.harmonic_projection, vec!["1/2", "-1/2"]);
    assert_eq!(rc_h.harmonic_norm_sq, "1/2");
    assert!(rc_h.rational_repair.is_none());
    assert!(!rc_h.snf_solvable);
    assert!(rc_h.crt_agrees_with_snf);

    // 3. Degree 0 edge cases in repair_check and zero_reflection
    let out_d0 = run_task(IntObsTaskSpec {
        name: "DegZero".to_owned(),
        coeff_domain: z.clone(),
        unobserved_slots: Vec::new(),
        complex: IntObsComplexSpec {
            name: "C".into(),
            dims: vec![1, 1],
            diffs: BTreeMap::from([(0, mat_for(&z, &[&[0]]))]),
        },
        target_complex: Some(IntObsComplexSpec {
            name: "D".into(),
            dims: vec![1, 1],
            diffs: BTreeMap::from([(0, mat_for(&z, &[&[0]]))]),
        }),
        repair_check: Some(IntObsRepairCheckSpec {
            degree: 0,
            cocycle: vec_for(&z, &[0]),
        }),
        zero_reflection: Some(IntObsZeroReflectionSpec {
            degree: 0,
            maps: BTreeMap::from([(0, mat_for(&z, &[&[2]])), (1, mat_for(&z, &[&[1]]))]),
        }),
        period_bound: None,
    });
    assert_eq!(out_d0.verdict, Verdict::Established);
    let det_d0 = out_d0.integer_obstruction().cloned().unwrap();
    assert!(det_d0.all_reeval_verified);
    assert!(det_d0.zero_reflection.as_ref().unwrap().zero_reflecting);
}
