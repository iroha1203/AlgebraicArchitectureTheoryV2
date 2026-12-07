//! AAT 第11章・第21章 原典例（$\mathbb{F}_3$ 上の例 11.14 / 11.15 / 11.16 / 21.18）および境界・異常系単体テスト。

use crate::algebra::scalar::Rat;
use crate::ir::provenance::{OriginKind, Provenance, SourceRef};
use crate::ir::repair_obs::{
    CheckedRepairObsTask, ConservationEdgeSpec, ConservationScopeSpec, ConservationSpec,
    IntegerQueryKind, IntegerQuerySpec, IntegerSufficiencySpec, OverwriteEdgeSpec,
    OverwriteFaceSpec, OverwriteInputPointSpec, OverwriteMode, OverwriteParetoSpec,
    OverwriteQueryKind, OverwriteQuerySpec, OverwriteScopeSpec, ParetoWeightQuerySpec,
    RepairObsTaskSpec,
};
use crate::ir::result::{SilenceReason, Verdict};
use crate::ir::term::{CoeffDomain, ScalarLit};
use crate::limits::{ShigureLimits, with_active_limits};
use crate::solver::solve_repair_obs_task;
use num_bigint::{BigInt, BigUint};

fn src(id: &str) -> SourceRef {
    SourceRef::new(id, OriginKind::StaticAnalysis)
}

fn prov() -> Provenance {
    Provenance::new(vec![src("test_origin")], vec![])
}

fn fp3_lit(v: u32) -> ScalarLit {
    ScalarLit::Fp {
        value: BigUint::from(v % 3),
        modulus: BigUint::from(3u32),
    }
}

fn fp2_lit(v: u32) -> ScalarLit {
    ScalarLit::Fp {
        value: BigUint::from(v % 2),
        modulus: BigUint::from(2u32),
    }
}

fn fp3_mat(rows: &[&[u32]]) -> Vec<Vec<ScalarLit>> {
    rows.iter()
        .map(|r| r.iter().map(|&v| fp3_lit(v)).collect())
        .collect()
}

fn fp2_mat(rows: &[&[u32]]) -> Vec<Vec<ScalarLit>> {
    rows.iter()
        .map(|r| r.iter().map(|&v| fp2_lit(v)).collect())
        .collect()
}

fn rat(num: i64, den: i64) -> Rat {
    Rat::new(BigInt::from(num), BigInt::from(den)).expect("rat")
}

fn q_lit(v: i64) -> ScalarLit {
    ScalarLit::rat(v, 1).expect("q_lit")
}

fn q_mat(rows: &[&[i64]]) -> Vec<Vec<ScalarLit>> {
    rows.iter()
        .map(|r| r.iter().map(|&v| q_lit(v)).collect())
        .collect()
}

fn z_lit(v: i64) -> ScalarLit {
    ScalarLit::Z(BigInt::from(v))
}

#[test]
fn conservation_exact_aat_f3_examples_11_14_15_16_21_18_hold() {
    let f3 = CoeffDomain::Fp(BigUint::from(3u32));

    // 例 11.14 / 例 21.18: A = F_3, dim0 = 1, dim1 = 4, dim2 = 2, d^0 = 0
    // d^1(u, h, z, v) = (u + z, u - z + v), always_allowed = [0, 1], candidate edges b=[2], c=[3]
    let d0_ex14 = &[&[0u32][..], &[0], &[0], &[0]];
    let d1_ex14 = &[&[1u32, 0, 1, 0][..], &[1, 0, 2, 1]];
    let task_ex14 = CheckedRepairObsTask::validate(RepairObsTaskSpec {
        name: "aat_ex_11_14_f3".to_owned(),
        coeff_domain: f3.clone(),
        adaptive: None,
        conservation: Some(ConservationSpec {
            finite_exponent: None,
            dim0: 1,
            dim1: 4,
            dim2: 2,
            d0: fp3_mat(d0_ex14),
            d1: fp3_mat(d1_ex14),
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
            scopes: vec![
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
            ],
        }),
        integer_sufficiency: None,
        overwrite_pareto: None,
        provenance: prov(),
        undeclared_unobserved_slots: vec![],
    })
    .unwrap();
    let out_ex14 = solve_repair_obs_task(&task_ex14);
    assert_eq!(out_ex14.verdict, Verdict::Established);
    let cons_ex14 = out_ex14
        .repair_obs()
        .cloned()
        .unwrap()
        .conservation
        .unwrap();
    let expected_ex14 = [
        ("empty", 0usize, 1usize, 1usize, "9"),
        ("only_b", 0, 1, 0, "3"),
        ("only_c", 0, 1, 0, "3"),
        ("both_bc", 0, 0, 0, "1"),
    ];
    for ((sid, reid_d, iso_d, m_dec_d, f_ord), entry) in
        expected_ex14.iter().zip(cons_ex14.scopes.iter())
    {
        assert_eq!(entry.scope_id, *sid);
        assert_eq!(entry.field_identity_verified, Some(true));
        assert_eq!(entry.reidentification_reduction_dim, Some(*reid_d));
        assert_eq!(entry.isomorphism_class_diff_dim, Some(*iso_d));
        assert_eq!(entry.m_dec_dim, Some(*m_dec_d));
        assert_eq!(entry.group_identity_verified, Some(true));
        assert_eq!(entry.group_frozen_order.as_deref(), Some(*f_ord));
    }

    // 例 11.15: A = F_3, dim0 = 1, dim1 = 2, dim2 = 0, d^0(t) = (t, -t)
    let task_ex15 = CheckedRepairObsTask::validate(RepairObsTaskSpec {
        name: "aat_ex_11_15_f3".to_owned(),
        coeff_domain: f3.clone(),
        adaptive: None,
        conservation: Some(ConservationSpec {
            finite_exponent: None,
            dim0: 1,
            dim1: 2,
            dim2: 0,
            d0: fp3_mat(&[&[1u32][..], &[2]]),
            d1: vec![],
            always_allowed: vec![],
            edges: vec![
                ConservationEdgeSpec {
                    id: "e1".to_owned(),
                    coords: vec![0],
                },
                ConservationEdgeSpec {
                    id: "e2".to_owned(),
                    coords: vec![1],
                },
            ],
            scopes: vec![
                ConservationScopeSpec {
                    id: "empty".to_owned(),
                    edges: vec![],
                },
                ConservationScopeSpec {
                    id: "only_e1".to_owned(),
                    edges: vec!["e1".to_owned()],
                },
                ConservationScopeSpec {
                    id: "only_e2".to_owned(),
                    edges: vec!["e2".to_owned()],
                },
                ConservationScopeSpec {
                    id: "both".to_owned(),
                    edges: vec!["e1".to_owned(), "e2".to_owned()],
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
    let expected_ex15 = [
        ("empty", 1usize, 1usize, 0usize, "9"),
        ("only_e1", 1, 0, 0, "3"),
        ("only_e2", 1, 0, 0, "3"),
        ("both", 0, 0, 0, "1"),
    ];
    for ((sid, reid_d, iso_d, m_dec_d, f_ord), entry) in
        expected_ex15.iter().zip(cons_ex15.scopes.iter())
    {
        assert_eq!(entry.scope_id, *sid);
        assert_eq!(entry.field_identity_verified, Some(true));
        assert_eq!(entry.reidentification_reduction_dim, Some(*reid_d));
        assert_eq!(entry.isomorphism_class_diff_dim, Some(*iso_d));
        assert_eq!(entry.m_dec_dim, Some(*m_dec_d));
        assert_eq!(entry.group_identity_verified, Some(true));
        assert_eq!(entry.group_frozen_order.as_deref(), Some(*f_ord));
    }

    // 例 11.16（せん断・非対角）: A = F_3^2, T(x, y) = (x + y, y), dim0 = 4, dim1 = 4, dim2 = 0
    // e = [0, 1], f = [2, 3], H^0 = 1 不変, スコープ三つ組: (3,1,0), (2,0,0), (2,0,0), (0,0,0)
    let d0_ex16 = &[
        &[2u32, 0, 1, 0][..],
        &[0, 2, 0, 1],
        &[1, 0, 2, 2],
        &[0, 1, 0, 2],
    ];
    let task_ex16 = CheckedRepairObsTask::validate(RepairObsTaskSpec {
        name: "aat_ex_11_16_shear_f3".to_owned(),
        coeff_domain: f3,
        adaptive: None,
        conservation: Some(ConservationSpec {
            finite_exponent: None,
            dim0: 4,
            dim1: 4,
            dim2: 0,
            d0: fp3_mat(d0_ex16),
            d1: vec![],
            always_allowed: vec![],
            edges: vec![
                ConservationEdgeSpec {
                    id: "e".to_owned(),
                    coords: vec![0, 1],
                },
                ConservationEdgeSpec {
                    id: "f".to_owned(),
                    coords: vec![2, 3],
                },
            ],
            scopes: vec![
                ConservationScopeSpec {
                    id: "empty".to_owned(),
                    edges: vec![],
                },
                ConservationScopeSpec {
                    id: "only_e".to_owned(),
                    edges: vec!["e".to_owned()],
                },
                ConservationScopeSpec {
                    id: "only_f".to_owned(),
                    edges: vec!["f".to_owned()],
                },
                ConservationScopeSpec {
                    id: "both_ef".to_owned(),
                    edges: vec!["e".to_owned(), "f".to_owned()],
                },
            ],
        }),
        integer_sufficiency: None,
        overwrite_pareto: None,
        provenance: prov(),
        undeclared_unobserved_slots: vec![],
    })
    .unwrap();
    let out_ex16 = solve_repair_obs_task(&task_ex16);
    assert_eq!(out_ex16.verdict, Verdict::Established);
    let cons_ex16 = out_ex16
        .repair_obs()
        .cloned()
        .unwrap()
        .conservation
        .unwrap();
    let expected_ex16 = [
        ("empty", 3usize, 1usize, 0usize),
        ("only_e", 2, 0, 0),
        ("only_f", 2, 0, 0),
        ("both_ef", 0, 0, 0),
    ];
    for ((sid, reid_d, iso_d, m_dec_d), entry) in expected_ex16.iter().zip(cons_ex16.scopes.iter())
    {
        assert_eq!(entry.scope_id, *sid);
        assert_eq!(entry.field_identity_verified, Some(true));
        assert_eq!(entry.h0_ambient_dim, Some(1));
        assert_eq!(entry.h0_scope_dim, Some(1));
        assert_eq!(entry.reidentification_reduction_dim, Some(*reid_d));
        assert_eq!(entry.isomorphism_class_diff_dim, Some(*iso_d));
        assert_eq!(entry.m_dec_dim, Some(*m_dec_d));
        assert_eq!(entry.group_identity_verified, Some(true));
    }
}

#[test]
fn conservation_fp_invalid_complex_returns_undetermined() {
    // d^1 d^0 != 0 mod 2 の複体で Fp 分岐がパニックせず ApplicabilityConditionNotMet を返すこと
    let f2 = CoeffDomain::Fp(BigUint::from(2u32));
    let task = CheckedRepairObsTask::validate(RepairObsTaskSpec {
        name: "fp2_invalid_complex".to_owned(),
        coeff_domain: f2,
        adaptive: None,
        conservation: Some(ConservationSpec {
            finite_exponent: None,
            dim0: 1,
            dim1: 1,
            dim2: 1,
            d0: fp2_mat(&[&[1u32][..]]),
            d1: fp2_mat(&[&[1u32][..]]),
            always_allowed: vec![],
            edges: vec![ConservationEdgeSpec {
                id: "e0".to_owned(),
                coords: vec![0],
            }],
            scopes: vec![ConservationScopeSpec {
                id: "s0".to_owned(),
                edges: vec!["e0".to_owned()],
            }],
        }),
        integer_sufficiency: None,
        overwrite_pareto: None,
        provenance: prov(),
        undeclared_unobserved_slots: vec![],
    })
    .unwrap();
    let out = solve_repair_obs_task(&task);
    assert!(matches!(
        out.verdict,
        Verdict::Undetermined(SilenceReason::ApplicabilityConditionNotMet { .. })
    ));
}

#[test]
fn nq_64_boundary_does_not_overflow_in_integer_and_pareto() {
    let lim = ShigureLimits {
        max_obs_indices: 64,
        max_subset_steps: 256,
        ..ShigureLimits::default()
    };
    with_active_limits(&lim, || {
        // integer_sufficiency with 64 queries where d_matrix = [[1]] (full lattice Z is solvable
        // so empty set suffices after evaluating all_mask without u64 shift overflow)
        let int_queries: Vec<IntegerQuerySpec> = (0..64)
            .map(|i| IntegerQuerySpec {
                id: format!("q{i}"),
                kind: IntegerQueryKind::Linear {
                    coeffs: vec![BigInt::from(1)],
                },
                cost: Some(rat(1, 1)),
                origin: src("obs"),
            })
            .collect();
        let int_task = CheckedRepairObsTask::validate(RepairObsTaskSpec {
            name: "nq64_int".to_owned(),
            coeff_domain: CoeffDomain::Z,
            adaptive: None,
            conservation: None,
            integer_sufficiency: Some(IntegerSufficiencySpec {
                num_repair_vars: 1,
                num_input_vars: 1,
                d_matrix: vec![vec![BigInt::from(1)]],
                b_matrix: vec![vec![BigInt::from(0)]],
                b0: vec![BigInt::from(0)],
                v0: Some(vec![BigInt::from(0)]),
                lattice_generators: None,
                empty_family: false,
                queries: int_queries,
            }),
            overwrite_pareto: None,
            provenance: prov(),
            undeclared_unobserved_slots: vec![],
        })
        .unwrap();
        let out_int = solve_repair_obs_task(&int_task);
        assert_eq!(out_int.verdict, Verdict::Established);
        let int_res = out_int
            .repair_obs()
            .cloned()
            .unwrap()
            .integer_sufficiency
            .unwrap();
        assert!(!int_res.all_unsolvable);
        assert_eq!(
            int_res.decidability_minimal_sets,
            vec![Vec::<String>::new()]
        );

        // overwrite_pareto with 64 queries and 1 scope
        let pareto_queries: Vec<OverwriteQuerySpec> = (0..64)
            .map(|i| OverwriteQuerySpec {
                id: format!("pq{i}"),
                kind: OverwriteQueryKind::Linear {
                    coeffs: vec![q_lit(1)],
                },
                cost: rat(1, 1),
                origin: src("obs"),
            })
            .collect();
        let pareto_task = CheckedRepairObsTask::validate(RepairObsTaskSpec {
            name: "nq64_pareto".to_owned(),
            coeff_domain: CoeffDomain::Q,
            adaptive: None,
            conservation: None,
            integer_sufficiency: None,
            overwrite_pareto: Some(OverwriteParetoSpec {
                mode: OverwriteMode::FixedOverwrite,
                nucleus_dim: 1,
                input_dim: 1,
                edges: vec![OverwriteEdgeSpec {
                    id: "e1".to_owned(),
                    linear: vec![vec![q_lit(1)]],
                    base_translation: vec![q_lit(0)],
                    input_matrix: vec![vec![q_lit(1)]],
                }],
                faces: vec![],
                v0: Some(vec![q_lit(0)]),
                lattice_generators: None,
                empty_family: false,
                input_points: vec![OverwriteInputPointSpec {
                    id: "t0".to_owned(),
                    values: vec![q_lit(0)],
                }],
                queries: pareto_queries,
                scopes: vec![OverwriteScopeSpec {
                    id: "s0".to_owned(),
                    edges: vec!["e1".to_owned()],
                    cost: rat(0, 1),
                }],
                comparisons: vec![],
                weight_queries: vec![],
            }),
            provenance: prov(),
            undeclared_unobserved_slots: vec![],
        })
        .unwrap();
        let out_pareto = solve_repair_obs_task(&pareto_task);
        assert_eq!(out_pareto.verdict, Verdict::Established);
    });
}

#[test]
fn pareto_validation_rejects_residue_on_non_z_and_bad_lattice() {
    // 1. Q 上の Residue クエリは検証で拒否される
    let non_z_residue = CheckedRepairObsTask::validate(RepairObsTaskSpec {
        name: "q_residue".to_owned(),
        coeff_domain: CoeffDomain::Q,
        adaptive: None,
        conservation: None,
        integer_sufficiency: None,
        overwrite_pareto: Some(OverwriteParetoSpec {
            mode: OverwriteMode::FixedOverwrite,
            nucleus_dim: 1,
            input_dim: 1,
            edges: vec![OverwriteEdgeSpec {
                id: "e1".to_owned(),
                linear: vec![vec![q_lit(1)]],
                base_translation: vec![q_lit(0)],
                input_matrix: vec![vec![q_lit(1)]],
            }],
            faces: vec![],
            v0: None,
            lattice_generators: None,
            empty_family: false,
            input_points: vec![],
            queries: vec![OverwriteQuerySpec {
                id: "qr".to_owned(),
                kind: OverwriteQueryKind::Residue {
                    coeffs: vec![BigInt::from(1)],
                    modulus: BigInt::from(2),
                },
                cost: rat(1, 1),
                origin: src("obs"),
            }],
            scopes: vec![OverwriteScopeSpec {
                id: "s0".to_owned(),
                edges: vec![],
                cost: rat(0, 1),
            }],
            comparisons: vec![],
            weight_queries: vec![],
        }),
        provenance: prov(),
        undeclared_unobserved_slots: vec![],
    });
    assert!(non_z_residue.is_err());

    // 2. Z 上で lattice_generators の行数不一致または不揃い行は検証で拒否される
    let bad_rows = CheckedRepairObsTask::validate(RepairObsTaskSpec {
        name: "bad_lattice_rows".to_owned(),
        coeff_domain: CoeffDomain::Z,
        adaptive: None,
        conservation: None,
        integer_sufficiency: None,
        overwrite_pareto: Some(OverwriteParetoSpec {
            mode: OverwriteMode::FixedOverwrite,
            nucleus_dim: 1,
            input_dim: 1,
            edges: vec![OverwriteEdgeSpec {
                id: "e1".to_owned(),
                linear: vec![vec![z_lit(1)]],
                base_translation: vec![z_lit(0)],
                input_matrix: vec![vec![z_lit(1)]],
            }],
            faces: vec![],
            v0: None,
            lattice_generators: Some(vec![vec![BigInt::from(1)], vec![BigInt::from(2)]]),
            empty_family: false,
            input_points: vec![],
            queries: vec![],
            scopes: vec![OverwriteScopeSpec {
                id: "s0".to_owned(),
                edges: vec![],
                cost: rat(0, 1),
            }],
            comparisons: vec![],
            weight_queries: vec![],
        }),
        provenance: prov(),
        undeclared_unobserved_slots: vec![],
    });
    assert!(bad_rows.is_err());

    let ragged = CheckedRepairObsTask::validate(RepairObsTaskSpec {
        name: "bad_lattice_ragged".to_owned(),
        coeff_domain: CoeffDomain::Z,
        adaptive: None,
        conservation: None,
        integer_sufficiency: None,
        overwrite_pareto: Some(OverwriteParetoSpec {
            mode: OverwriteMode::FixedOverwrite,
            nucleus_dim: 2,
            input_dim: 1,
            edges: vec![OverwriteEdgeSpec {
                id: "e1".to_owned(),
                linear: vec![vec![z_lit(1), z_lit(0)], vec![z_lit(0), z_lit(1)]],
                base_translation: vec![z_lit(0), z_lit(0)],
                input_matrix: vec![vec![z_lit(1)], vec![z_lit(0)]],
            }],
            faces: vec![],
            v0: None,
            lattice_generators: Some(vec![
                vec![BigInt::from(1), BigInt::from(0)],
                vec![BigInt::from(1)],
            ]),
            empty_family: false,
            input_points: vec![],
            queries: vec![],
            scopes: vec![OverwriteScopeSpec {
                id: "s0".to_owned(),
                edges: vec![],
                cost: rat(0, 1),
            }],
            comparisons: vec![],
            weight_queries: vec![],
        }),
        provenance: prov(),
        undeclared_unobserved_slots: vec![],
    });
    assert!(ragged.is_err());
}

#[test]
fn overwrite_pareto_ex_21_29_21_33_and_non_convex_thm_21_34() {
    // 1. 例 21.29 + 非凸パレート前線 (0,3), (2,2), (3,0) を 3 辺 3 面ネットワークから直接算出
    // v = (v1, v2, v3) in Q^3, f_i: e_i vs id (c0=0)
    // edge e_i: linear=[[1]], t0=[0], input_matrix = 行 i-1 以外の単位ベクトル相当
    // B^{(empty)} = I_3 -> s_all は全3辺上書きで B^{(s_all)}=0 (obs cost 0, scope cost 3)
    // s_1 (cost 2, edges=[e1]): B^{(s_1)} により q2, q3 のみ必要 -> cost 1+1 = 2 -> (2, 2)
    // s_0 (cost 0, edges=[]): 全 q1, q2, q3 必要 -> cost 3 -> (0, 3)
    let unit_row = |idx: usize| -> Vec<Vec<ScalarLit>> {
        let mut r = vec![q_lit(0); 3];
        r[idx] = q_lit(1);
        vec![r]
    };
    let face_spec = |id: &str, edge_id: &str| OverwriteFaceSpec {
        id: id.to_owned(),
        left: vec![edge_id.to_owned()],
        right: vec![],
        base_comparison: vec![q_lit(0)],
        input_matrix: vec![vec![q_lit(0); 3]],
    };
    let edge_spec = |id: &str, col: usize| OverwriteEdgeSpec {
        id: id.to_owned(),
        linear: q_mat(&[&[1]]),
        base_translation: vec![q_lit(0)],
        input_matrix: unit_row(col),
    };
    let pareto_task = CheckedRepairObsTask::validate(RepairObsTaskSpec {
        name: "non_convex_pareto".to_owned(),
        coeff_domain: CoeffDomain::Q,
        adaptive: None,
        conservation: None,
        integer_sufficiency: None,
        overwrite_pareto: Some(OverwriteParetoSpec {
            mode: OverwriteMode::FixedOverwrite,
            nucleus_dim: 1,
            input_dim: 3,
            edges: vec![edge_spec("e1", 0), edge_spec("e2", 1), edge_spec("e3", 2)],
            faces: vec![
                face_spec("f1", "e1"),
                face_spec("f2", "e2"),
                face_spec("f3", "e3"),
            ],
            v0: None,
            lattice_generators: None,
            empty_family: false,
            input_points: vec![],
            queries: vec![
                OverwriteQuerySpec {
                    id: "q1".to_owned(),
                    kind: OverwriteQueryKind::Linear {
                        coeffs: vec![q_lit(1), q_lit(0), q_lit(0)],
                    },
                    cost: rat(1, 1),
                    origin: src("q1"),
                },
                OverwriteQuerySpec {
                    id: "q2".to_owned(),
                    kind: OverwriteQueryKind::Linear {
                        coeffs: vec![q_lit(0), q_lit(1), q_lit(0)],
                    },
                    cost: rat(1, 1),
                    origin: src("q2"),
                },
                OverwriteQuerySpec {
                    id: "q3".to_owned(),
                    kind: OverwriteQueryKind::Linear {
                        coeffs: vec![q_lit(0), q_lit(0), q_lit(1)],
                    },
                    cost: rat(1, 1),
                    origin: src("q3"),
                },
            ],
            scopes: vec![
                OverwriteScopeSpec {
                    id: "s0".to_owned(),
                    edges: vec![],
                    cost: rat(0, 1),
                },
                OverwriteScopeSpec {
                    id: "s1".to_owned(),
                    edges: vec!["e1".to_owned()],
                    cost: rat(2, 1),
                },
                OverwriteScopeSpec {
                    id: "s_all".to_owned(),
                    edges: vec!["e1".to_owned(), "e2".to_owned(), "e3".to_owned()],
                    cost: rat(3, 1),
                },
            ],
            comparisons: vec![("s0".to_owned(), "s1".to_owned())],
            weight_queries: vec![
                ParetoWeightQuerySpec {
                    id: "w11".to_owned(),
                    alpha: rat(1, 1),
                    beta: rat(1, 1),
                },
                ParetoWeightQuerySpec {
                    id: "w21".to_owned(),
                    alpha: rat(2, 1),
                    beta: rat(1, 1),
                },
                ParetoWeightQuerySpec {
                    id: "w12".to_owned(),
                    alpha: rat(1, 1),
                    beta: rat(2, 1),
                },
            ],
        }),
        provenance: prov(),
        undeclared_unobserved_slots: vec![],
    })
    .unwrap();
    let out_p = solve_repair_obs_task(&pareto_task);
    assert_eq!(out_p.verdict, Verdict::Established);
    let pr = out_p
        .repair_obs()
        .cloned()
        .unwrap()
        .overwrite_pareto
        .unwrap();
    assert!(pr.linear_invertibility_verified);
    assert!(pr.face_linear_compatibility_verified);
    assert_eq!(pr.pareto_front.len(), 3);
    assert_eq!(pr.pareto_front[0].scope_id, "s0");
    assert!(pr.pareto_front[0].supported_by_positive_weights);
    // (2,2) は (0,3) と (3,0) を結ぶ線分の上側にあり、どの正の重み (alpha, beta) でも最小化されない！
    assert_eq!(pr.pareto_front[1].scope_id, "s1");
    assert_eq!(pr.pareto_front[1].scope_cost, "2");
    assert_eq!(pr.pareto_front[1].min_observation_cost, "2");
    assert!(!pr.pareto_front[1].supported_by_positive_weights);
    assert_eq!(pr.pareto_front[2].scope_id, "s_all");
    assert!(pr.pareto_front[2].supported_by_positive_weights);
    assert_eq!(pr.weighted_minima[0].scope_id, "s0");
    assert_eq!(pr.weighted_minima[2].scope_id, "s_all");
    assert!(pr.comparisons[0].kernel_included);
    assert_eq!(pr.comparisons[0].left_cost_ge_right, Some(true));

    // 2. Ex 21.33 & Def 21.31 ChooseWithinScope + Thm 21.32 単調性
    let choose_task = CheckedRepairObsTask::validate(RepairObsTaskSpec {
        name: "ex_21_33_choose".to_owned(),
        coeff_domain: CoeffDomain::Q,
        adaptive: None,
        conservation: None,
        integer_sufficiency: None,
        overwrite_pareto: Some(OverwriteParetoSpec {
            mode: OverwriteMode::ChooseWithinScope,
            nucleus_dim: 1,
            input_dim: 1,
            edges: vec![OverwriteEdgeSpec {
                id: "e1".to_owned(),
                linear: q_mat(&[&[1]]),
                base_translation: vec![q_lit(0)],
                input_matrix: q_mat(&[&[1]]),
            }],
            faces: vec![OverwriteFaceSpec {
                id: "f1".to_owned(),
                left: vec!["e1".to_owned()],
                right: vec![],
                base_comparison: vec![q_lit(0)],
                input_matrix: q_mat(&[&[0]]),
            }],
            v0: None,
            lattice_generators: None,
            empty_family: false,
            input_points: vec![
                OverwriteInputPointSpec {
                    id: "v0".to_owned(),
                    values: vec![q_lit(0)],
                },
                OverwriteInputPointSpec {
                    id: "v1".to_owned(),
                    values: vec![q_lit(1)],
                },
            ],
            queries: vec![OverwriteQuerySpec {
                id: "q".to_owned(),
                kind: OverwriteQueryKind::Linear {
                    coeffs: vec![q_lit(1)],
                },
                cost: rat(1, 1),
                origin: src("q"),
            }],
            scopes: vec![
                OverwriteScopeSpec {
                    id: "empty".to_owned(),
                    edges: vec![],
                    cost: rat(0, 1),
                },
                OverwriteScopeSpec {
                    id: "with_e1".to_owned(),
                    edges: vec!["e1".to_owned()],
                    cost: rat(1, 1),
                },
            ],
            comparisons: vec![],
            weight_queries: vec![],
        }),
        provenance: prov(),
        undeclared_unobserved_slots: vec![],
    })
    .unwrap();
    let out_choose = solve_repair_obs_task(&choose_task);
    assert_eq!(out_choose.verdict, Verdict::Established);
    let pr_c = out_choose
        .repair_obs()
        .cloned()
        .unwrap()
        .overwrite_pareto
        .unwrap();
    assert!(pr_c.monotonicity_verified);
    assert_eq!(pr_c.scope_evaluations[0].solvable_input_count, Some(1));
    assert_eq!(pr_c.scope_evaluations[1].solvable_input_count, Some(2));
    assert_eq!(
        pr_c.scope_evaluations[1].min_observation_cost.as_deref(),
        Some("0")
    );

    // 3. 適用条件違反（非可逆 M_e = 0）および max_pareto_scopes 上限超過 -> Undetermined
    let non_inv = CheckedRepairObsTask::validate(RepairObsTaskSpec {
        name: "non_inv".to_owned(),
        coeff_domain: CoeffDomain::Q,
        adaptive: None,
        conservation: None,
        integer_sufficiency: None,
        overwrite_pareto: Some(OverwriteParetoSpec {
            mode: OverwriteMode::FixedOverwrite,
            nucleus_dim: 1,
            input_dim: 1,
            edges: vec![OverwriteEdgeSpec {
                id: "e1".to_owned(),
                linear: q_mat(&[&[0]]),
                base_translation: vec![q_lit(0)],
                input_matrix: q_mat(&[&[1]]),
            }],
            faces: vec![],
            v0: None,
            lattice_generators: None,
            empty_family: true,
            input_points: vec![],
            queries: vec![],
            scopes: vec![OverwriteScopeSpec {
                id: "s".to_owned(),
                edges: vec![],
                cost: rat(0, 1),
            }],
            comparisons: vec![],
            weight_queries: vec![],
        }),
        provenance: prov(),
        undeclared_unobserved_slots: vec![],
    })
    .unwrap();
    let out_non_inv = solve_repair_obs_task(&non_inv);
    assert!(matches!(
        out_non_inv.verdict,
        Verdict::Undetermined(SilenceReason::ApplicabilityConditionNotMet { .. })
    ));

    let out_scope_lim = with_active_limits(
        &ShigureLimits {
            max_pareto_scopes: 1,
            ..ShigureLimits::default()
        },
        || solve_repair_obs_task(&pareto_task),
    );
    assert!(matches!(
        out_scope_lim.verdict,
        Verdict::Undetermined(SilenceReason::ResourceLimitExceeded { .. })
    ));
}
