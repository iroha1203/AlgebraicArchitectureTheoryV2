//! AAT 第21章後半（§21.8–21.14）`shigure_repair_obs` ソルバ網羅単体テスト。

use crate::algebra::scalar::Rat;
use crate::ir::provenance::{OriginKind, Provenance, SourceRef};
use crate::ir::repair_obs::{
    AdaptiveCandidateSpec, AdaptiveQuerySpec, AdaptiveSpec, CheckedRepairObsTask,
    ConservationEdgeSpec, ConservationScopeSpec, ConservationSpec, IntegerQueryKind,
    IntegerQuerySpec, IntegerSufficiencySpec, RepairObsTaskSpec,
};
use crate::ir::result::{SilenceReason, Verdict};
use crate::ir::term::{CoeffDomain, ScalarLit};
use crate::limits::{ShigureLimits, with_active_limits};
use crate::solver::solve_repair_obs_task;
use num_bigint::BigInt;
use std::collections::BTreeMap;

fn src(id: &str) -> SourceRef {
    SourceRef::new(id, OriginKind::StaticAnalysis)
}

fn prov() -> Provenance {
    Provenance::new(vec![src("test_origin")], vec![])
}

fn z_lit(v: i64) -> ScalarLit {
    ScalarLit::Z(BigInt::from(v))
}

fn q_lit(v: i64) -> ScalarLit {
    ScalarLit::rat(v, 1).expect("q_lit")
}

fn rat(num: i64, den: i64) -> Rat {
    Rat::new(BigInt::from(num), BigInt::from(den)).expect("rat")
}

fn z_mat(rows: &[&[i64]]) -> Vec<Vec<ScalarLit>> {
    rows.iter()
        .map(|r| r.iter().map(|&v| z_lit(v)).collect())
        .collect()
}

fn q_mat(rows: &[&[i64]]) -> Vec<Vec<ScalarLit>> {
    rows.iter()
        .map(|r| r.iter().map(|&v| q_lit(v)).collect())
        .collect()
}

fn bi_mat(rows: &[&[i64]]) -> Vec<Vec<BigInt>> {
    rows.iter()
        .map(|r| r.iter().map(|&v| BigInt::from(v)).collect())
        .collect()
}

fn prop_21_16_spec(m: usize, cs: Rat, ci: Rat) -> RepairObsTaskSpec {
    let mut queries = vec![AdaptiveQuerySpec {
        id: "q_s".to_owned(),
        cost: Some(cs),
        origin: src("qs"),
    }];
    for i in 1..=m {
        queries.push(AdaptiveQuerySpec {
            id: format!("q_{i}"),
            cost: Some(ci.clone()),
            origin: src(&format!("q{i}")),
        });
    }
    let mut candidates = Vec::new();
    for j in 1..=m {
        for flag in ["pass", "fail"] {
            let mut responses = BTreeMap::new();
            responses.insert("q_s".to_owned(), format!("s{j}"));
            for i in 1..=m {
                responses.insert(
                    format!("q_{i}"),
                    if i == j {
                        flag.to_owned()
                    } else {
                        "pass".to_owned()
                    },
                );
            }
            candidates.push(AdaptiveCandidateSpec {
                id: format!("c_{j}_{flag}"),
                output: format!("out_{j}_{flag}"),
                responses,
            });
        }
    }
    RepairObsTaskSpec {
        name: format!("prop_21_16_m{m}"),
        coeff_domain: CoeffDomain::Q,
        adaptive: Some(AdaptiveSpec::Direct {
            queries,
            candidates,
        }),
        conservation: None,
        integer_sufficiency: None,
        overwrite_pareto: None,
        provenance: prov(),
        undeclared_unobserved_slots: vec![],
    }
}

#[test]
fn adaptive_prop_21_16_beats_static_cost_and_verifies_tree() {
    for m in [2usize, 3, 4] {
        let task =
            CheckedRepairObsTask::validate(prop_21_16_spec(m, rat(1, 1), rat(1, 1))).unwrap();
        let out = solve_repair_obs_task(&task);
        assert_eq!(out.verdict, Verdict::Established);
        let adap = out.repair_obs().cloned().unwrap().adaptive.unwrap();
        assert!(adap.distinguishable);
        assert!(adap.tree_verified);
        // 命題 21.16 (§21.10): C_adapt = c_s + max_i c_i = 2, C_static = c_s + sum_i c_i = m + 1
        assert_eq!(adap.adaptive_optimal_cost.as_deref(), Some("2"));
        assert_eq!(
            adap.static_optimal_cost.as_deref(),
            Some((m + 1).to_string().as_str())
        );
    }

    // 一般の有理数費用 c_s = 3/2, c_i = 1/3 での命題 21.16 (m=3)
    // C_adapt = 3/2 + 1/3 = 11/6, C_static = 3/2 + 3*(1/3) = 5/2
    let task_q = CheckedRepairObsTask::validate(prop_21_16_spec(3, rat(3, 2), rat(1, 3))).unwrap();
    let out_q = solve_repair_obs_task(&task_q);
    assert_eq!(out_q.verdict, Verdict::Established);
    let adap_q = out_q.repair_obs().cloned().unwrap().adaptive.unwrap();
    assert!(adap_q.tree_verified);
    assert_eq!(adap_q.adaptive_optimal_cost.as_deref(), Some("11/6"));
    assert_eq!(adap_q.static_optimal_cost.as_deref(), Some("5/2"));
}

#[test]
fn adaptive_indistinguishable_empty_and_state_limit() {
    // 識別不能ペア（出力相違・全問同答）
    let task_indist = CheckedRepairObsTask::validate(RepairObsTaskSpec {
        name: "indist".to_owned(),
        coeff_domain: CoeffDomain::Q,
        adaptive: Some(AdaptiveSpec::Direct {
            queries: vec![AdaptiveQuerySpec {
                id: "q1".to_owned(),
                cost: Some(rat(1, 1)),
                origin: src("q1"),
            }],
            candidates: vec![
                AdaptiveCandidateSpec {
                    id: "c1".to_owned(),
                    output: "A".to_owned(),
                    responses: BTreeMap::from([("q1".to_owned(), "0".to_owned())]),
                },
                AdaptiveCandidateSpec {
                    id: "c2".to_owned(),
                    output: "B".to_owned(),
                    responses: BTreeMap::from([("q1".to_owned(), "0".to_owned())]),
                },
            ],
        }),
        conservation: None,
        integer_sufficiency: None,
        overwrite_pareto: None,
        provenance: prov(),
        undeclared_unobserved_slots: vec![],
    })
    .unwrap();
    let out_indist = solve_repair_obs_task(&task_indist);
    assert_eq!(out_indist.verdict, Verdict::Refuted);
    let adap_indist = out_indist.repair_obs().cloned().unwrap().adaptive.unwrap();
    assert!(!adap_indist.distinguishable);
    assert!(adap_indist.indistinguishable_pair.is_some());
    assert!(adap_indist.adaptive_optimal_cost.is_none());

    // 単一候補（自明葉）と空候補（自明葉）
    for cands in [
        vec![],
        vec![AdaptiveCandidateSpec {
            id: "only".to_owned(),
            output: "ok".to_owned(),
            responses: BTreeMap::from([("q1".to_owned(), "x".to_owned())]),
        }],
    ] {
        let task_triv = CheckedRepairObsTask::validate(RepairObsTaskSpec {
            name: "triv".to_owned(),
            coeff_domain: CoeffDomain::Q,
            adaptive: Some(AdaptiveSpec::Direct {
                queries: vec![AdaptiveQuerySpec {
                    id: "q1".to_owned(),
                    cost: Some(rat(2, 1)),
                    origin: src("q1"),
                }],
                candidates: cands,
            }),
            conservation: None,
            integer_sufficiency: None,
            overwrite_pareto: None,
            provenance: prov(),
            undeclared_unobserved_slots: vec![],
        })
        .unwrap();
        let out_triv = solve_repair_obs_task(&task_triv);
        assert_eq!(out_triv.verdict, Verdict::Established);
        let a = out_triv.repair_obs().cloned().unwrap().adaptive.unwrap();
        assert!(a.tree_verified);
        assert_eq!(a.adaptive_optimal_cost.as_deref(), Some("0"));
    }

    // max_adaptive_states 上限超過 -> SilenceReason::ResourceLimitExceeded
    let task_lim =
        CheckedRepairObsTask::validate(prop_21_16_spec(3, rat(1, 1), rat(1, 1))).unwrap();
    let out_lim = with_active_limits(
        &ShigureLimits {
            max_adaptive_states: 1,
            ..ShigureLimits::default()
        },
        || solve_repair_obs_task(&task_lim),
    );
    assert!(matches!(
        out_lim.verdict,
        Verdict::Undetermined(SilenceReason::ResourceLimitExceeded { .. })
    ));
}

#[test]
fn conservation_custom_q_and_composite_finite_groups_hold() {
    // Q 上の例 11.14 / 例 21.18 構造と合成法 Z/mZ (m=4,6) の検算（F_3 原典例は tests_repair_obs_extra.rs）
    // d^0: Q^3 -> Q^4, d^1: Q^4 -> Q^2
    // 辺順序: 0=e(u0->u1), 1=a(u0->u1), 2=b(u1->u2), 3=c(u1->u2)
    // 面 F1: e - a, F2: b - c
    let d0_ex14 = &[&[-1, 1, 0][..], &[-1, 1, 0], &[0, -1, 1], &[0, -1, 1]];
    let d1_ex14 = &[&[1, -1, 0, 0][..], &[0, 0, 1, -1]];
    let scopes_ex14 = vec![
        ConservationScopeSpec {
            id: "empty".to_owned(),
            edges: vec![],
        },
        ConservationScopeSpec {
            id: "only_b".to_owned(),
            edges: vec!["b".to_owned()],
        },
        ConservationScopeSpec {
            id: "only_c".to_owned(),
            edges: vec!["c".to_owned()],
        },
        ConservationScopeSpec {
            id: "both_bc".to_owned(),
            edges: vec!["b".to_owned(), "c".to_owned()],
        },
    ];
    let task_q = CheckedRepairObsTask::validate(RepairObsTaskSpec {
        name: "ex_11_14_q".to_owned(),
        coeff_domain: CoeffDomain::Q,
        adaptive: None,
        conservation: Some(ConservationSpec {
            finite_exponent: None,
            dim0: 3,
            dim1: 4,
            dim2: 2,
            d0: q_mat(d0_ex14),
            d1: q_mat(d1_ex14),
            always_allowed: vec![0, 1],
            edges: vec![
                ConservationEdgeSpec {
                    id: "b".to_owned(),
                    coords: vec![2],
                },
                ConservationEdgeSpec {
                    id: "c".to_owned(),
                    coords: vec![3],
                },
            ],
            scopes: scopes_ex14.clone(),
        }),
        integer_sufficiency: None,
        overwrite_pareto: None,
        provenance: prov(),
        undeclared_unobserved_slots: vec![],
    })
    .unwrap();
    let out_q = solve_repair_obs_task(&task_q);
    assert_eq!(out_q.verdict, Verdict::Established);
    let cons_q = out_q.repair_obs().cloned().unwrap().conservation.unwrap();
    assert!(cons_q.complex_condition_verified);
    for sc in &cons_q.scopes {
        assert_eq!(sc.field_identity_verified, Some(true));
        assert_eq!(sc.h1_ambient_dim, Some(0));
    }
    // empty: frozen=2 (coords 2,3), reid=1, iso=0, m_dec=1 (F2 消失) -> 1+0+1=2
    assert_eq!(cons_q.scopes[0].frozen_coord_count, 2);
    assert_eq!(cons_q.scopes[0].reidentification_reduction_dim, Some(1));
    assert_eq!(cons_q.scopes[0].isomorphism_class_diff_dim, Some(0));
    assert_eq!(cons_q.scopes[0].m_dec_dim, Some(1));
    // only_b: frozen=1 (coord 3), reid=1, iso=0, m_dec=0 -> 1+0+0=1
    assert_eq!(cons_q.scopes[1].frozen_coord_count, 1);
    assert_eq!(cons_q.scopes[1].reidentification_reduction_dim, Some(1));
    assert_eq!(cons_q.scopes[1].m_dec_dim, Some(0));
    // both_bc: frozen=0 -> 0+0+0=0
    assert_eq!(cons_q.scopes[3].frozen_coord_count, 0);
    assert_eq!(cons_q.scopes[3].m_dec_dim, Some(0));

    // 例 11.15（面なし、純粋 H^1 保存則減少の例: d^0 = 0, d^1 = 0）:
    // 自己ループ e0 凍結時は reid=0, h1_ambient=1, h1_scope=0, iso_diff=1 -> 0+1+0=1
    let task_ex15 = CheckedRepairObsTask::validate(RepairObsTaskSpec {
        name: "ex_11_15_q".to_owned(),
        coeff_domain: CoeffDomain::Q,
        adaptive: None,
        conservation: Some(ConservationSpec {
            finite_exponent: None,
            dim0: 1,
            dim1: 1,
            dim2: 0,
            d0: q_mat(&[&[0]]),
            d1: q_mat(&[]),
            always_allowed: vec![],
            edges: vec![ConservationEdgeSpec {
                id: "loop_e".to_owned(),
                coords: vec![0],
            }],
            scopes: vec![
                ConservationScopeSpec {
                    id: "frozen".to_owned(),
                    edges: vec![],
                },
                ConservationScopeSpec {
                    id: "allowed".to_owned(),
                    edges: vec!["loop_e".to_owned()],
                },
            ],
        }),
        integer_sufficiency: None,
        overwrite_pareto: None,
        provenance: prov(),
        undeclared_unobserved_slots: vec![],
    })
    .unwrap();
    let out_ex15 = solve_repair_obs_task(&task_ex15);
    assert_eq!(out_ex15.verdict, Verdict::Established);
    let cons_ex15 = out_ex15
        .repair_obs()
        .cloned()
        .unwrap()
        .conservation
        .unwrap();
    assert_eq!(cons_ex15.scopes[0].reidentification_reduction_dim, Some(0));
    assert_eq!(cons_ex15.scopes[0].h1_ambient_dim, Some(1));
    assert_eq!(cons_ex15.scopes[0].h1_scope_dim, Some(0));
    assert_eq!(cons_ex15.scopes[0].isomorphism_class_diff_dim, Some(1));
    assert_eq!(cons_ex15.scopes[0].field_identity_verified, Some(true));
    assert_eq!(cons_ex15.scopes[1].h1_scope_dim, Some(1));
    assert_eq!(cons_ex15.scopes[1].isomorphism_class_diff_dim, Some(0));
    assert_eq!(cons_ex15.scopes[1].field_identity_verified, Some(true));

    // 例 11.16（shear）
    let d0_shear = &[&[1, 0][..], &[0, 1], &[1, 1]];
    let d1_shear = &[&[1, 1, -1][..]];
    let task_shear = CheckedRepairObsTask::validate(RepairObsTaskSpec {
        name: "ex_11_16_shear".to_owned(),
        coeff_domain: CoeffDomain::Q,
        adaptive: None,
        conservation: Some(ConservationSpec {
            finite_exponent: None,
            dim0: 2,
            dim1: 3,
            dim2: 1,
            d0: q_mat(d0_shear),
            d1: q_mat(d1_shear),
            always_allowed: vec![],
            edges: vec![
                ConservationEdgeSpec {
                    id: "e0".to_owned(),
                    coords: vec![0],
                },
                ConservationEdgeSpec {
                    id: "e1".to_owned(),
                    coords: vec![1],
                },
                ConservationEdgeSpec {
                    id: "e2".to_owned(),
                    coords: vec![2],
                },
            ],
            scopes: vec![
                ConservationScopeSpec {
                    id: "s01".to_owned(),
                    edges: vec!["e0".to_owned(), "e1".to_owned()],
                },
                ConservationScopeSpec {
                    id: "all".to_owned(),
                    edges: vec!["e0".to_owned(), "e1".to_owned(), "e2".to_owned()],
                },
            ],
        }),
        integer_sufficiency: None,
        overwrite_pareto: None,
        provenance: prov(),
        undeclared_unobserved_slots: vec![],
    })
    .unwrap();
    let out_shear = solve_repair_obs_task(&task_shear);
    assert_eq!(out_shear.verdict, Verdict::Established);
    let cons_shear = out_shear
        .repair_obs()
        .cloned()
        .unwrap()
        .conservation
        .unwrap();
    assert!(
        cons_shear
            .scopes
            .iter()
            .all(|s| s.field_identity_verified == Some(true))
    );

    // 有限アーベル群 (Z/mZ)^n 乗法的三項保存則（合成法 m=4, m=6 を含む）
    for m in [4i64, 6i64] {
        let task_grp = CheckedRepairObsTask::validate(RepairObsTaskSpec {
            name: format!("ex_11_14_z_{m}"),
            coeff_domain: CoeffDomain::Z,
            adaptive: None,
            conservation: Some(ConservationSpec {
                finite_exponent: Some(BigInt::from(m)),
                dim0: 3,
                dim1: 4,
                dim2: 2,
                d0: z_mat(d0_ex14),
                d1: z_mat(d1_ex14),
                always_allowed: vec![0, 1],
                edges: vec![
                    ConservationEdgeSpec {
                        id: "b".to_owned(),
                        coords: vec![2],
                    },
                    ConservationEdgeSpec {
                        id: "c".to_owned(),
                        coords: vec![3],
                    },
                ],
                scopes: scopes_ex14.clone(),
            }),
            integer_sufficiency: None,
            overwrite_pareto: None,
            provenance: prov(),
            undeclared_unobserved_slots: vec![],
        })
        .unwrap();
        let out_grp = solve_repair_obs_task(&task_grp);
        assert_eq!(out_grp.verdict, Verdict::Established);
        let cons_grp = out_grp.repair_obs().cloned().unwrap().conservation.unwrap();
        assert!(cons_grp.complex_condition_verified);
        assert!(
            cons_grp
                .scopes
                .iter()
                .all(|s| s.group_identity_verified == Some(true))
        );
    }

    // d^1 * d^0 != 0 -> 適用条件違反（Undetermined）
    let bad_complex = CheckedRepairObsTask::validate(RepairObsTaskSpec {
        name: "bad_complex".to_owned(),
        coeff_domain: CoeffDomain::Q,
        adaptive: None,
        conservation: Some(ConservationSpec {
            finite_exponent: None,
            dim0: 1,
            dim1: 1,
            dim2: 1,
            d0: q_mat(&[&[1]]),
            d1: q_mat(&[&[1]]),
            always_allowed: vec![0],
            edges: vec![],
            scopes: vec![ConservationScopeSpec {
                id: "s".to_owned(),
                edges: vec![],
            }],
        }),
        integer_sufficiency: None,
        overwrite_pareto: None,
        provenance: prov(),
        undeclared_unobserved_slots: vec![],
    })
    .unwrap();
    let out_bad = solve_repair_obs_task(&bad_complex);
    assert!(matches!(
        out_bad.verdict,
        Verdict::Undetermined(SilenceReason::ApplicabilityConditionNotMet { .. })
    ));
}

#[test]
fn integer_sufficiency_ex_21_26_and_mixed_and_edge_cases() {
    // 例 21.26(1): 2h = v に対し v mod 2 のみでは可解性十分・具体解出力不十分
    let task_21_26_1_mod = CheckedRepairObsTask::validate(RepairObsTaskSpec {
        name: "ex_21_26_1_mod".to_owned(),
        coeff_domain: CoeffDomain::Z,
        adaptive: None,
        conservation: None,
        integer_sufficiency: Some(IntegerSufficiencySpec {
            num_repair_vars: 1,
            num_input_vars: 1,
            d_matrix: bi_mat(&[&[2]]),
            b_matrix: bi_mat(&[&[1]]),
            b0: vec![BigInt::from(0)],
            v0: None,
            lattice_generators: None,
            empty_family: false,
            queries: vec![IntegerQuerySpec {
                id: "v_mod2".to_owned(),
                kind: IntegerQueryKind::Residue {
                    coeffs: vec![BigInt::from(1)],
                    modulus: BigInt::from(2),
                },
                cost: Some(rat(1, 1)),
                origin: src("q_mod2"),
            }],
        }),
        overwrite_pareto: None,
        provenance: prov(),
        undeclared_unobserved_slots: vec![],
    })
    .unwrap();
    let out1 = solve_repair_obs_task(&task_21_26_1_mod);
    assert_eq!(out1.verdict, Verdict::Refuted);
    let r1 = out1
        .repair_obs()
        .cloned()
        .unwrap()
        .integer_sufficiency
        .unwrap();
    assert!(r1.snf_verified);
    assert!(r1.free_obstruction_vanishes_on_family);
    assert!(r1.finite_residue_sufficient_for_decidability);
    assert!(r1.decidability_sufficient);
    assert!(!r1.concrete_output_sufficient);
    let refut1 = r1.concrete_output_refutation.unwrap();
    assert!(refut1.reeval_verified);
    assert_ne!(refut1.witness_v_star, refut1.witness_v_alt);

    // 例 21.26(1) 全情報 v 観測 -> 両方十分
    let task_21_26_1_full = CheckedRepairObsTask::validate(RepairObsTaskSpec {
        name: "ex_21_26_1_full".to_owned(),
        coeff_domain: CoeffDomain::Z,
        adaptive: None,
        conservation: None,
        integer_sufficiency: Some(IntegerSufficiencySpec {
            num_repair_vars: 1,
            num_input_vars: 1,
            d_matrix: bi_mat(&[&[2]]),
            b_matrix: bi_mat(&[&[1]]),
            b0: vec![BigInt::from(0)],
            v0: None,
            lattice_generators: None,
            empty_family: false,
            queries: vec![IntegerQuerySpec {
                id: "v_exact".to_owned(),
                kind: IntegerQueryKind::Linear {
                    coeffs: vec![BigInt::from(1)],
                },
                cost: Some(rat(2, 1)),
                origin: src("q_exact"),
            }],
        }),
        overwrite_pareto: None,
        provenance: prov(),
        undeclared_unobserved_slots: vec![],
    })
    .unwrap();
    let out1_full = solve_repair_obs_task(&task_21_26_1_full);
    assert_eq!(out1_full.verdict, Verdict::Established);
    let r1_full = out1_full
        .repair_obs()
        .cloned()
        .unwrap()
        .integer_sufficiency
        .unwrap();
    assert!(r1_full.decidability_sufficient);
    assert!(r1_full.concrete_output_sufficient);

    // 例 21.26(2): 0*h = v に対し v mod 2 と v mod 3 は自由障害を分けられず反証対 (0, 6) など
    let task_21_26_2 = CheckedRepairObsTask::validate(RepairObsTaskSpec {
        name: "ex_21_26_2".to_owned(),
        coeff_domain: CoeffDomain::Z,
        adaptive: None,
        conservation: None,
        integer_sufficiency: Some(IntegerSufficiencySpec {
            num_repair_vars: 1,
            num_input_vars: 1,
            d_matrix: bi_mat(&[&[0]]),
            b_matrix: bi_mat(&[&[1]]),
            b0: vec![BigInt::from(0)],
            v0: None,
            lattice_generators: None,
            empty_family: false,
            queries: vec![
                IntegerQuerySpec {
                    id: "mod2".to_owned(),
                    kind: IntegerQueryKind::Residue {
                        coeffs: vec![BigInt::from(1)],
                        modulus: BigInt::from(2),
                    },
                    cost: Some(rat(1, 1)),
                    origin: src("m2"),
                },
                IntegerQuerySpec {
                    id: "mod3".to_owned(),
                    kind: IntegerQueryKind::Residue {
                        coeffs: vec![BigInt::from(1)],
                        modulus: BigInt::from(3),
                    },
                    cost: Some(rat(1, 1)),
                    origin: src("m3"),
                },
            ],
        }),
        overwrite_pareto: None,
        provenance: prov(),
        undeclared_unobserved_slots: vec![],
    })
    .unwrap();
    let out2 = solve_repair_obs_task(&task_21_26_2);
    assert_eq!(out2.verdict, Verdict::Refuted);
    let r2 = out2
        .repair_obs()
        .cloned()
        .unwrap()
        .integer_sufficiency
        .unwrap();
    assert_eq!(r2.cokernel_free_rank, 1);
    assert!(!r2.free_obstruction_vanishes_on_family);
    assert!(!r2.decidability_sufficient);
    let refut2 = r2.decidability_refutation.unwrap();
    assert!(refut2.reeval_verified);
    assert_eq!(refut2.obstruction_kind, "free_obstruction");

    // 混合障害 D=(2;0), B=(1;0): 入力族上で自由余核成分が消えるため mod 2 のみで可解性十分
    let task_mixed = CheckedRepairObsTask::validate(RepairObsTaskSpec {
        name: "mixed_vanishing_free".to_owned(),
        coeff_domain: CoeffDomain::Z,
        adaptive: None,
        conservation: None,
        integer_sufficiency: Some(IntegerSufficiencySpec {
            num_repair_vars: 1,
            num_input_vars: 1,
            d_matrix: bi_mat(&[&[2], &[0]]),
            b_matrix: bi_mat(&[&[1], &[0]]),
            b0: vec![BigInt::from(0), BigInt::from(0)],
            v0: None,
            lattice_generators: None,
            empty_family: false,
            queries: vec![IntegerQuerySpec {
                id: "v_mod2".to_owned(),
                kind: IntegerQueryKind::Residue {
                    coeffs: vec![BigInt::from(1)],
                    modulus: BigInt::from(2),
                },
                cost: Some(rat(1, 1)),
                origin: src("m2"),
            }],
        }),
        overwrite_pareto: None,
        provenance: prov(),
        undeclared_unobserved_slots: vec![],
    })
    .unwrap();
    let out_mix = solve_repair_obs_task(&task_mixed);
    assert_eq!(out_mix.verdict, Verdict::Refuted);
    let r_mix = out_mix
        .repair_obs()
        .cloned()
        .unwrap()
        .integer_sufficiency
        .unwrap();
    assert_eq!(r_mix.cokernel_free_rank, 1);
    assert!(r_mix.free_obstruction_vanishes_on_family);
    assert!(r_mix.decidability_sufficient);

    // 全点非可解（b0=1, 2h = 1 + 2z）および空族
    let task_all_unsolv = CheckedRepairObsTask::validate(RepairObsTaskSpec {
        name: "all_unsolv".to_owned(),
        coeff_domain: CoeffDomain::Z,
        adaptive: None,
        conservation: None,
        integer_sufficiency: Some(IntegerSufficiencySpec {
            num_repair_vars: 1,
            num_input_vars: 1,
            d_matrix: bi_mat(&[&[2]]),
            b_matrix: bi_mat(&[&[2]]),
            b0: vec![BigInt::from(1)],
            v0: None,
            lattice_generators: Some(bi_mat(&[&[2]])),
            empty_family: false,
            queries: vec![],
        }),
        overwrite_pareto: None,
        provenance: prov(),
        undeclared_unobserved_slots: vec![],
    })
    .unwrap();
    let out_unsolv = solve_repair_obs_task(&task_all_unsolv);
    assert_eq!(out_unsolv.verdict, Verdict::Established);
    let r_unsolv = out_unsolv
        .repair_obs()
        .cloned()
        .unwrap()
        .integer_sufficiency
        .unwrap();
    assert!(r_unsolv.all_unsolvable);
    assert!(r_unsolv.decidability_sufficient);
    assert!(r_unsolv.concrete_output_sufficient);

    let task_empty = CheckedRepairObsTask::validate(RepairObsTaskSpec {
        name: "empty_fam".to_owned(),
        coeff_domain: CoeffDomain::Z,
        adaptive: None,
        conservation: None,
        integer_sufficiency: Some(IntegerSufficiencySpec {
            num_repair_vars: 1,
            num_input_vars: 1,
            d_matrix: bi_mat(&[&[2]]),
            b_matrix: bi_mat(&[&[1]]),
            b0: vec![BigInt::from(0)],
            v0: None,
            lattice_generators: None,
            empty_family: true,
            queries: vec![],
        }),
        overwrite_pareto: None,
        provenance: prov(),
        undeclared_unobserved_slots: vec![],
    })
    .unwrap();
    let out_empty = solve_repair_obs_task(&task_empty);
    assert_eq!(out_empty.verdict, Verdict::Established);
    assert!(
        out_empty
            .repair_obs()
            .cloned()
            .unwrap()
            .integer_sufficiency
            .unwrap()
            .empty_family
    );
}
