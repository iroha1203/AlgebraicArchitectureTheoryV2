//! AAT 第23章 §23.4（有限ハンケル表からの最小線形実現復元・有界長同型比較）単体テスト。

use archsig_shigure::ir::hankel::{
    HankelCompareSpec, HankelLawKind, HankelLawSpec, HankelLawTermSpec, HankelOpSpec,
    HankelRealizationBodySpec, HankelSortSpec, HankelTableEntrySpec, HankelTaskSpec,
    validate_hankel_task,
};
use archsig_shigure::ir::provenance::{MathClause, OriginKind, Provenance, SourceRef};
use archsig_shigure::ir::result::{SilenceReason, Verdict};
use archsig_shigure::ir::term::{CoeffDomain, ScalarLit};
use archsig_shigure::limits::{ShigureLimits, with_active_limits};
use archsig_shigure::solver::solve_hankel_realization_task;
use num_bigint::BigUint;
use std::collections::BTreeMap;

fn test_provenance() -> Provenance {
    Provenance::new(
        vec![
            SourceRef::new("o1", OriginKind::StaticAnalysis).with_location("s1", "src/h.rs", None),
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

fn mat_for(domain: &CoeffDomain, rows: &[&[i64]]) -> Vec<Vec<ScalarLit>> {
    rows.iter()
        .map(|row| row.iter().map(|&v| lit_for(domain, v)).collect())
        .collect()
}

fn entry(
    domain: &CoeffDomain,
    path: &[&str],
    src: &str,
    dst: &str,
    rows: &[&[i64]],
) -> HankelTableEntrySpec {
    HankelTableEntrySpec {
        path: path.iter().map(|s| (*s).to_owned()).collect(),
        src: src.to_owned(),
        dst: dst.to_owned(),
        matrix: mat_for(domain, rows),
    }
}

fn run_task(spec: HankelTaskSpec) -> archsig_shigure::ir::result::SolverOutcome {
    let checked = validate_hankel_task(spec, test_provenance()).expect("valid hankel task");
    solve_hankel_realization_task(&checked)
}

#[test]
fn thm_23_10_positive_q_fp3_z_and_two_sort_with_gcd() {
    // 1. Q two-sort cyclic realization (N=2, 2N-1=3)
    let out = run_task(HankelTaskSpec {
        name: "TwoSortQ".to_owned(),
        coeff_domain: CoeffDomain::Q,
        unobserved_slots: Vec::new(),
        nonlinear_out_of_scope: false,
        sorts: vec![
            HankelSortSpec {
                name: "A".into(),
                state_dim: 1,
                input_dim: 1,
                output_dim: 1,
            },
            HankelSortSpec {
                name: "B".into(),
                state_dim: 1,
                input_dim: 1,
                output_dim: 1,
            },
        ],
        ops: vec![
            HankelOpSpec {
                name: "f".into(),
                src: "A".into(),
                dst: "B".into(),
            },
            HankelOpSpec {
                name: "g".into(),
                src: "B".into(),
                dst: "A".into(),
            },
        ],
        laws: vec![HankelLawSpec {
            name: "gf_id".into(),
            kind: HankelLawKind::State,
            src: "A".into(),
            dst: "A".into(),
            terms: vec![
                HankelLawTermSpec {
                    negated: false,
                    coeff: lit_for(&CoeffDomain::Q, 1),
                    path: vec!["g".into(), "f".into()],
                },
                HankelLawTermSpec {
                    negated: true,
                    coeff: lit_for(&CoeffDomain::Q, 1),
                    path: Vec::new(),
                },
            ],
        }],
        hankel_table: Some(vec![
            entry(&CoeffDomain::Q, &[], "A", "A", &[&[2]]),
            entry(&CoeffDomain::Q, &[], "B", "B", &[&[3]]),
            entry(&CoeffDomain::Q, &["f"], "A", "B", &[&[6]]),
            entry(&CoeffDomain::Q, &["g"], "B", "A", &[&[1]]),
            entry(&CoeffDomain::Q, &["g", "f"], "A", "A", &[&[2]]),
            entry(&CoeffDomain::Q, &["f", "g"], "B", "B", &[&[3]]),
            entry(&CoeffDomain::Q, &["f", "g", "f"], "A", "B", &[&[6]]),
            entry(&CoeffDomain::Q, &["g", "f", "g"], "B", "A", &[&[1]]),
        ]),
        minimality_check: None,
        compare_realizations: None,
    });
    assert_eq!(out.verdict, Verdict::Established, "{out:?}");
    let syn = out
        .hankel_realization()
        .cloned()
        .unwrap()
        .synthesis
        .unwrap();
    assert!(syn.condition1_satisfied);
    assert!(syn.condition2_satisfied);
    assert!(syn.condition3_satisfied);
    assert!(syn.reevaluation.matched);
    assert_eq!(syn.table_entries_checked, 8);

    // 2. Z synthesis where no single minor is +-1, only gcd(2, 3) = 1
    let out_z = run_task(HankelTaskSpec {
        name: "ZGcd".to_owned(),
        coeff_domain: CoeffDomain::Z,
        unobserved_slots: Vec::new(),
        nonlinear_out_of_scope: false,
        sorts: vec![HankelSortSpec {
            name: "S".into(),
            state_dim: 1,
            input_dim: 2,
            output_dim: 1,
        }],
        ops: vec![HankelOpSpec {
            name: "e".into(),
            src: "S".into(),
            dst: "S".into(),
        }],
        laws: vec![HankelLawSpec {
            name: "scale2".into(),
            kind: HankelLawKind::State,
            src: "S".into(),
            dst: "S".into(),
            terms: vec![
                HankelLawTermSpec {
                    negated: false,
                    coeff: ScalarLit::int(1),
                    path: vec!["e".into()],
                },
                HankelLawTermSpec {
                    negated: true,
                    coeff: ScalarLit::int(2),
                    path: Vec::new(),
                },
            ],
        }],
        hankel_table: Some(vec![
            entry(&CoeffDomain::Z, &[], "S", "S", &[&[2, 3]]),
            entry(&CoeffDomain::Z, &["e"], "S", "S", &[&[4, 6]]),
        ]),
        minimality_check: None,
        compare_realizations: None,
    });
    assert_eq!(out_z.verdict, Verdict::Established, "{out_z:?}");
    let syn_z = out_z
        .hankel_realization()
        .cloned()
        .unwrap()
        .synthesis
        .unwrap();
    assert_eq!(syn_z.reconstructed_sorts[0].snf_diagonals, vec!["1"]);
    assert!(syn_z.reevaluation.matched);

    // 3. Fp(3) synthesis
    let f3 = CoeffDomain::Fp(BigUint::from(3u32));
    let out_fp = run_task(HankelTaskSpec {
        name: "Fp3Syn".to_owned(),
        coeff_domain: f3.clone(),
        unobserved_slots: Vec::new(),
        nonlinear_out_of_scope: false,
        sorts: vec![HankelSortSpec {
            name: "S".into(),
            state_dim: 1,
            input_dim: 1,
            output_dim: 1,
        }],
        ops: vec![HankelOpSpec {
            name: "e".into(),
            src: "S".into(),
            dst: "S".into(),
        }],
        laws: Vec::new(),
        hankel_table: Some(vec![
            entry(&f3, &[], "S", "S", &[&[2]]),
            entry(&f3, &["e"], "S", "S", &[&[1]]),
        ]),
        minimality_check: None,
        compare_realizations: None,
    });
    assert_eq!(out_fp.verdict, Verdict::Established);
    let syn_fp = out_fp
        .hankel_realization()
        .cloned()
        .unwrap()
        .synthesis
        .unwrap();
    assert!(syn_fp.reevaluation.matched);
}

#[test]
fn thm_23_10_refutes_cond1_cond2_and_cond3_independently() {
    // Condition 1 fail: rank 1 < state_dim 2
    let out_c1 = run_task(HankelTaskSpec {
        name: "C1Fail".to_owned(),
        coeff_domain: CoeffDomain::Q,
        unobserved_slots: Vec::new(),
        nonlinear_out_of_scope: false,
        sorts: vec![HankelSortSpec {
            name: "S".into(),
            state_dim: 2,
            input_dim: 1,
            output_dim: 1,
        }],
        ops: vec![HankelOpSpec {
            name: "e".into(),
            src: "S".into(),
            dst: "S".into(),
        }],
        laws: Vec::new(),
        hankel_table: Some(vec![
            entry(&CoeffDomain::Q, &[], "S", "S", &[&[1]]),
            entry(&CoeffDomain::Q, &["e"], "S", "S", &[&[1]]),
            entry(&CoeffDomain::Q, &["e", "e"], "S", "S", &[&[1]]),
            entry(&CoeffDomain::Q, &["e", "e", "e"], "S", "S", &[&[1]]),
        ]),
        minimality_check: None,
        compare_realizations: None,
    });
    assert_eq!(out_c1.verdict, Verdict::Refuted);
    let syn1 = out_c1
        .hankel_realization()
        .cloned()
        .unwrap()
        .synthesis
        .unwrap();
    assert!(!syn1.condition1_satisfied);

    // Condition 2 fail (chapter_23.md line 366): H_s = diag(1,0), H_e = diag(0,1)
    let out_c2 = run_task(HankelTaskSpec {
        name: "C2Fail".to_owned(),
        coeff_domain: CoeffDomain::Z,
        unobserved_slots: Vec::new(),
        nonlinear_out_of_scope: false,
        sorts: vec![HankelSortSpec {
            name: "S".into(),
            state_dim: 1,
            input_dim: 2,
            output_dim: 2,
        }],
        ops: vec![HankelOpSpec {
            name: "e".into(),
            src: "S".into(),
            dst: "S".into(),
        }],
        laws: Vec::new(),
        hankel_table: Some(vec![
            entry(&CoeffDomain::Z, &[], "S", "S", &[&[1, 0], &[0, 0]]),
            entry(&CoeffDomain::Z, &["e"], "S", "S", &[&[0, 0], &[0, 1]]),
        ]),
        minimality_check: None,
        compare_realizations: None,
    });
    assert_eq!(out_c2.verdict, Verdict::Refuted);
    let syn2 = out_c2
        .hankel_realization()
        .cloned()
        .unwrap()
        .synthesis
        .unwrap();
    assert!(syn2.condition1_satisfied);
    assert!(!syn2.condition2_satisfied);

    // Condition 3 fail (chapter_23.md line 366): a_empty=1, a_e=1, primitive law T_e = 0
    let out_c3 = run_task(HankelTaskSpec {
        name: "C3Fail".to_owned(),
        coeff_domain: CoeffDomain::Z,
        unobserved_slots: Vec::new(),
        nonlinear_out_of_scope: false,
        sorts: vec![HankelSortSpec {
            name: "S".into(),
            state_dim: 1,
            input_dim: 1,
            output_dim: 1,
        }],
        ops: vec![HankelOpSpec {
            name: "e".into(),
            src: "S".into(),
            dst: "S".into(),
        }],
        laws: vec![HankelLawSpec {
            name: "te_zero".into(),
            kind: HankelLawKind::State,
            src: "S".into(),
            dst: "S".into(),
            terms: vec![HankelLawTermSpec {
                negated: false,
                coeff: ScalarLit::int(1),
                path: vec!["e".into()],
            }],
        }],
        hankel_table: Some(vec![
            entry(&CoeffDomain::Z, &[], "S", "S", &[&[1]]),
            entry(&CoeffDomain::Z, &["e"], "S", "S", &[&[1]]),
        ]),
        minimality_check: None,
        compare_realizations: None,
    });
    assert_eq!(out_c3.verdict, Verdict::Refuted);
    let syn3 = out_c3
        .hankel_realization()
        .cloned()
        .unwrap()
        .synthesis
        .unwrap();
    assert!(syn3.condition1_satisfied);
    assert!(syn3.condition2_satisfied);
    assert!(!syn3.condition3_satisfied);
}

#[test]
fn thm_23_9_positive_iso_and_ex_23_11_sharpness_n1_n2_n3() {
    // Positive isomorphism under invertible change of basis over Z
    let out_iso = run_task(HankelTaskSpec {
        name: "IsoZ".to_owned(),
        coeff_domain: CoeffDomain::Z,
        unobserved_slots: Vec::new(),
        nonlinear_out_of_scope: false,
        sorts: vec![HankelSortSpec {
            name: "S".into(),
            state_dim: 2,
            input_dim: 1,
            output_dim: 1,
        }],
        ops: vec![HankelOpSpec {
            name: "e".into(),
            src: "S".into(),
            dst: "S".into(),
        }],
        laws: Vec::new(),
        hankel_table: None,
        minimality_check: None,
        compare_realizations: Some(HankelCompareSpec {
            left: HankelRealizationBodySpec {
                inputs: BTreeMap::from([("S".into(), mat_for(&CoeffDomain::Z, &[&[1], &[0]]))]),
                outputs: BTreeMap::from([("S".into(), mat_for(&CoeffDomain::Z, &[&[0, 1]]))]),
                op_matrices: BTreeMap::from([(
                    "e".into(),
                    mat_for(&CoeffDomain::Z, &[&[0, 1], &[1, 0]]),
                )]),
            },
            right: HankelRealizationBodySpec {
                inputs: BTreeMap::from([("S".into(), mat_for(&CoeffDomain::Z, &[&[1], &[2]]))]),
                outputs: BTreeMap::from([("S".into(), mat_for(&CoeffDomain::Z, &[&[-2, 1]]))]),
                op_matrices: BTreeMap::from([(
                    "e".into(),
                    mat_for(&CoeffDomain::Z, &[&[-2, 1], &[-3, 2]]),
                )]),
            },
        }),
    });
    assert_eq!(out_iso.verdict, Verdict::Established, "{out_iso:?}");
    let cmp_iso = out_iso
        .hankel_realization()
        .cloned()
        .unwrap()
        .comparison
        .unwrap();
    assert!(cmp_iso.isomorphic);
    assert_eq!(cmp_iso.agrees_up_to_length, 3);
    assert!(cmp_iso.reevaluation.matched);

    // Example 23.11 sharpness for N = 1, 2, 3
    for n in [1usize, 2, 3] {
        let mut i_rows = Vec::with_capacity(n);
        let mut o_vec = Vec::with_capacity(n);
        let mut t0_rows = Vec::with_capacity(n);
        let mut t1_rows = Vec::with_capacity(n);
        for r in 0..n {
            i_rows.push(vec![lit_for(&CoeffDomain::Z, if r == 0 { 1 } else { 0 })]);
            o_vec.push(lit_for(&CoeffDomain::Z, if r + 1 == n { 1 } else { 0 }));
            let mut r0 = vec![lit_for(&CoeffDomain::Z, 0); n];
            let mut r1 = vec![lit_for(&CoeffDomain::Z, 0); n];
            if r > 0 {
                r0[r - 1] = lit_for(&CoeffDomain::Z, 1);
                r1[r - 1] = lit_for(&CoeffDomain::Z, 1);
            } else if n > 1 {
                r1[n - 1] = lit_for(&CoeffDomain::Z, 1);
            }
            if n == 1 {
                r0[0] = lit_for(&CoeffDomain::Z, 0);
                r1[0] = lit_for(&CoeffDomain::Z, 1);
            }
            t0_rows.push(r0);
            t1_rows.push(r1);
        }
        let out_ex = run_task(HankelTaskSpec {
            name: format!("Ex2311N{n}"),
            coeff_domain: CoeffDomain::Z,
            unobserved_slots: Vec::new(),
            nonlinear_out_of_scope: false,
            sorts: vec![HankelSortSpec {
                name: "S".into(),
                state_dim: n,
                input_dim: 1,
                output_dim: 1,
            }],
            ops: vec![HankelOpSpec {
                name: "e".into(),
                src: "S".into(),
                dst: "S".into(),
            }],
            laws: Vec::new(),
            hankel_table: None,
            minimality_check: None,
            compare_realizations: Some(HankelCompareSpec {
                left: HankelRealizationBodySpec {
                    inputs: BTreeMap::from([("S".into(), i_rows.clone())]),
                    outputs: BTreeMap::from([("S".into(), vec![o_vec.clone()])]),
                    op_matrices: BTreeMap::from([("e".into(), t0_rows)]),
                },
                right: HankelRealizationBodySpec {
                    inputs: BTreeMap::from([("S".into(), i_rows)]),
                    outputs: BTreeMap::from([("S".into(), vec![o_vec])]),
                    op_matrices: BTreeMap::from([("e".into(), t1_rows)]),
                },
            }),
        });
        assert_eq!(out_ex.verdict, Verdict::Refuted, "N={n}");
        let cmp = out_ex
            .hankel_realization()
            .cloned()
            .unwrap()
            .comparison
            .unwrap();
        assert!(!cmp.isomorphic, "N={n}");
        assert_eq!(cmp.agrees_up_to_length, 2 * n - 2, "N={n}");
        let sep = cmp.shortest_separating_word.expect("sep word");
        assert_eq!(sep.length, 2 * n - 1, "N={n}");
        assert_eq!(sep.left_value, vec![vec!["0".to_owned()]]);
        assert_eq!(sep.right_value, vec![vec!["1".to_owned()]]);
        assert!(
            out_ex
                .provenance
                .clauses
                .contains(&MathClause::AatCh23Ex23Dot11)
        );
    }
}

#[test]
fn lem_23_8_z_observability_injective_vs_dual_surjective_and_limits() {
    let build_min_task = |dom: CoeffDomain, out_lit: i64| HankelTaskSpec {
        name: "Lem238".to_owned(),
        coeff_domain: dom.clone(),
        unobserved_slots: Vec::new(),
        nonlinear_out_of_scope: false,
        sorts: vec![HankelSortSpec {
            name: "S".into(),
            state_dim: 1,
            input_dim: 1,
            output_dim: 1,
        }],
        ops: Vec::new(),
        laws: Vec::new(),
        hankel_table: None,
        minimality_check: Some(HankelRealizationBodySpec {
            inputs: BTreeMap::from([("S".into(), mat_for(&dom, &[&[1]]))]),
            outputs: BTreeMap::from([("S".into(), mat_for(&dom, &[&[out_lit]]))]),
            op_matrices: BTreeMap::new(),
        }),
        compare_realizations: None,
    };

    // Z: i=1, o=2 -> observability_injective=true, dual_observability_surjective=false, torsion=["2"]
    let out_z = run_task(build_min_task(CoeffDomain::Z, 2));
    assert_eq!(out_z.verdict, Verdict::Refuted);
    let min_z = out_z
        .hankel_realization()
        .cloned()
        .unwrap()
        .minimality
        .unwrap();
    assert!(!min_z.all_minimal);
    assert!(min_z.per_sort[0].observability_injective);
    assert!(!min_z.per_sort[0].dual_observability_surjective);
    assert_eq!(min_z.per_sort[0].observability_cokernel_torsion, vec!["2"]);

    let out_q = run_task(build_min_task(CoeffDomain::Q, 2));
    assert_eq!(out_q.verdict, Verdict::Established);
    let min_q = out_q
        .hankel_realization()
        .cloned()
        .unwrap()
        .minimality
        .unwrap();
    assert!(min_q.all_minimal);

    let out_fp2 = run_task(build_min_task(CoeffDomain::Fp(BigUint::from(2u32)), 0));
    assert_eq!(out_fp2.verdict, Verdict::Refuted);
    let min_f2 = out_fp2
        .hankel_realization()
        .cloned()
        .unwrap()
        .minimality
        .unwrap();
    assert!(!min_f2.per_sort[0].observability_injective);

    // Zero-dim sort paired with state_dim 1 sort + missing table entry + nonlinear + limits
    let out_zero_ns = run_task(HankelTaskSpec {
        name: "ZeroSort".to_owned(),
        coeff_domain: CoeffDomain::Q,
        unobserved_slots: Vec::new(),
        nonlinear_out_of_scope: false,
        sorts: vec![
            HankelSortSpec {
                name: "A".into(),
                state_dim: 1,
                input_dim: 1,
                output_dim: 1,
            },
            HankelSortSpec {
                name: "Z0".into(),
                state_dim: 0,
                input_dim: 0,
                output_dim: 0,
            },
        ],
        ops: Vec::new(),
        laws: Vec::new(),
        hankel_table: None,
        minimality_check: Some(HankelRealizationBodySpec {
            inputs: BTreeMap::from([
                ("A".into(), mat_for(&CoeffDomain::Q, &[&[1]])),
                ("Z0".into(), Vec::new()),
            ]),
            outputs: BTreeMap::from([
                ("A".into(), mat_for(&CoeffDomain::Q, &[&[1]])),
                ("Z0".into(), Vec::new()),
            ]),
            op_matrices: BTreeMap::new(),
        }),
        compare_realizations: None,
    });
    assert_eq!(out_zero_ns.verdict, Verdict::Established);

    let missing_spec = HankelTaskSpec {
        name: "MissingEntry".to_owned(),
        coeff_domain: CoeffDomain::Q,
        unobserved_slots: Vec::new(),
        nonlinear_out_of_scope: false,
        sorts: vec![HankelSortSpec {
            name: "S".into(),
            state_dim: 1,
            input_dim: 1,
            output_dim: 1,
        }],
        ops: vec![HankelOpSpec {
            name: "e".into(),
            src: "S".into(),
            dst: "S".into(),
        }],
        laws: Vec::new(),
        hankel_table: Some(vec![entry(&CoeffDomain::Q, &[], "S", "S", &[&[1]])]),
        minimality_check: None,
        compare_realizations: None,
    };
    assert!(matches!(
        run_task(missing_spec.clone()).verdict,
        Verdict::Undetermined(SilenceReason::UnobservedDependency { .. })
    ));

    let out_nl = run_task(HankelTaskSpec {
        name: "NL".to_owned(),
        coeff_domain: CoeffDomain::Q,
        unobserved_slots: Vec::new(),
        nonlinear_out_of_scope: true,
        sorts: vec![HankelSortSpec {
            name: "S".into(),
            state_dim: 1,
            input_dim: 1,
            output_dim: 1,
        }],
        ops: Vec::new(),
        laws: Vec::new(),
        hankel_table: None,
        minimality_check: None,
        compare_realizations: None,
    });
    assert!(matches!(
        out_nl.verdict,
        Verdict::Undetermined(SilenceReason::ApplicabilityConditionNotMet { ref condition, .. })
            if condition == "unary_linear_operations"
    ));

    let tiny = ShigureLimits {
        max_hankel_words: 1,
        ..ShigureLimits::default()
    };
    let checked_missing =
        validate_hankel_task(missing_spec, test_provenance()).expect("valid missing task");
    let out_lim = with_active_limits(&tiny, || solve_hankel_realization_task(&checked_missing));
    assert!(matches!(
        out_lim.verdict,
        Verdict::Undetermined(SilenceReason::ResourceLimitExceeded { ref limit_name, .. })
            if limit_name == "max_hankel_words"
    ));

    // Zero-state Z sort with positive output_dim must still reject nonzero op into it (u2 = I)
    let out_z0 = run_task(HankelTaskSpec {
        name: "ZZeroOut".to_owned(),
        coeff_domain: CoeffDomain::Z,
        unobserved_slots: Vec::new(),
        nonlinear_out_of_scope: false,
        sorts: vec![
            HankelSortSpec {
                name: "A".into(),
                state_dim: 1,
                input_dim: 1,
                output_dim: 1,
            },
            HankelSortSpec {
                name: "Z0".into(),
                state_dim: 0,
                input_dim: 0,
                output_dim: 1,
            },
        ],
        ops: vec![HankelOpSpec {
            name: "e".into(),
            src: "A".into(),
            dst: "Z0".into(),
        }],
        laws: Vec::new(),
        hankel_table: Some(vec![
            entry(&CoeffDomain::Z, &[], "A", "A", &[&[1]]),
            entry(&CoeffDomain::Z, &["e"], "A", "Z0", &[&[5]]),
        ]),
        minimality_check: None,
        compare_realizations: None,
    });
    assert_eq!(out_z0.verdict, Verdict::Refuted);
    let syn_z0 = out_z0
        .hankel_realization()
        .cloned()
        .unwrap()
        .synthesis
        .unwrap();
    assert!(syn_z0.condition1_satisfied);
    assert!(!syn_z0.condition2_satisfied);

    // minimality_check violating declared laws -> applicability_condition_not_met ("realization_laws_satisfied")
    for dom in [CoeffDomain::Q, CoeffDomain::Z] {
        let out_bm = run_task(HankelTaskSpec {
            name: format!("BadMin_{dom}"),
            coeff_domain: dom.clone(),
            unobserved_slots: Vec::new(),
            nonlinear_out_of_scope: false,
            sorts: vec![HankelSortSpec {
                name: "S".into(),
                state_dim: 1,
                input_dim: 1,
                output_dim: 1,
            }],
            ops: vec![HankelOpSpec {
                name: "e".into(),
                src: "S".into(),
                dst: "S".into(),
            }],
            laws: vec![HankelLawSpec {
                name: "te_zero".into(),
                kind: HankelLawKind::State,
                src: "S".into(),
                dst: "S".into(),
                terms: vec![HankelLawTermSpec {
                    negated: false,
                    coeff: lit_for(&dom, 1),
                    path: vec!["e".into()],
                }],
            }],
            hankel_table: None,
            minimality_check: Some(HankelRealizationBodySpec {
                inputs: BTreeMap::from([("S".into(), mat_for(&dom, &[&[1]]))]),
                outputs: BTreeMap::from([("S".into(), mat_for(&dom, &[&[1]]))]),
                op_matrices: BTreeMap::from([("e".into(), mat_for(&dom, &[&[1]]))]),
            }),
            compare_realizations: None,
        });
        assert!(matches!(
            out_bm.verdict,
            Verdict::Undetermined(SilenceReason::ApplicabilityConditionNotMet { ref condition, .. })
                if condition == "realization_laws_satisfied"
        ));
    }
}
