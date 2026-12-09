//! Issue #7042（P1-A: SHIGURE 代数・ソルバ核のコーナーケース・決定性・ホットパス改善）回帰テスト。

use super::family_eval::{ScalarVal, univariate_rational_roots};
use super::int_obs_math::factor_prime_powers;
use super::safe_scheme_control_eval::{ControlDomainOps, FpDomainOps};
use super::visibility_table::solve_finite_table;
use crate::algebra::ariadne::{AriadneMergeNode, synthesize_ariadne_with_tree};
use crate::algebra::fp_solve::{FpAlgebraicOutcome, solve_fp_algebraic};
use crate::algebra::fp_univariate::{as_univariate_in, fp_roots_via_frobenius};
use crate::algebra::hensel::{try_hensel_newton_root_q, try_hensel_newton_root_z};
use crate::algebra::poly::{AlgebraError, Monomial, Poly, VarOrder};
use crate::algebra::quotient_norm::{
    PartialConflictReason, PartialOpSystem, PartialUnaryOp, analyze_totalized_quotient,
};
use crate::algebra::scalar::{FpElem, Rat, RingCoeff};
use crate::algebra::spectral_monodromy::{analyze_parametric_monodromy_q, rational_roots_monic_q};
use crate::ir::migration_plan::{
    CheckedMigrationPlanTask, GroupoidStateIsoSpec, MigrationPlanTaskSpec, TreeBagSpec,
    TreeEdgeSpec, TreeGroupoidAlgoSpec, TreeGroupoidSpec, TreeVarSpec,
};
use crate::ir::multi_lift::{
    MultiLiftFutureReqSpec, MultiLiftNamedVecSpec, MultiLiftOverlapSpec, MultiLiftTaskSpec,
    validate_multi_lift_task,
};
use crate::ir::open_repair::{
    ClosedImpossibilitySpec, InternalReplaceSpec, InternalSideSpec, OpenRepairEdgeRole,
    OpenRepairEdgeSpec, OpenRepairTaskSpec, StrictIsoWitnessSpec, validate_open_repair_task,
};
use crate::ir::provenance::{OriginKind, Provenance, SourceRef};
use crate::ir::result::SilenceReason;
use crate::ir::term::{CoeffDomain, PolyExpr};
use crate::ir::visibility::{
    VisibilityTablePatchSpec, VisibilityTableRowSpec, VisibilityTableSharedSpec,
    VisibilityTableSpec, VisibilityTaskSpec, validate_visibility_task,
};
use crate::limits::ShigureLimits;
use num_bigint::{BigInt, BigUint};
use num_traits::Zero;
use std::collections::BTreeMap;

fn prov() -> Provenance {
    Provenance::new(
        vec![SourceRef::new(
            "tests/issue7042.rs",
            OriginKind::StaticAnalysis,
        )],
        Vec::new(),
    )
}

#[test]
fn factor_prime_powers_reaches_pollard_rho_on_large_semiprime_and_square() {
    let limits = ShigureLimits::default();
    let p1 = BigUint::from(200_009u64);
    let p2 = BigUint::from(200_017u64);

    let semiprime = BigInt::from(&p1 * &p2);
    let fac_semi = factor_prime_powers(&semiprime, &limits).expect("semiprime should factor");
    assert_eq!(fac_semi, vec![(p1.clone(), 1), (p2, 1)]);

    let square = BigInt::from(&p1 * &p1);
    let fac_sq = factor_prime_powers(&square, &limits).expect("prime square should factor");
    assert_eq!(fac_sq, vec![(p1, 2)]);
}

#[test]
fn rational_roots_no_overflow_sparse_oom_guard_and_observed_ge_limit() {
    let limits = ShigureLimits::default();

    // > u32::MAX の定数項を持つ有理根探索（オーバーフローせず根を検出し、既定上限では observed >= limit で拒否）
    let big_root = (1i64 << 32) + 15;
    let lin_poly = vec![Rat::from_int(-big_root), Rat::from_int(1)];
    match rational_roots_monic_q(&lin_poly, &limits) {
        Err(AlgebraError::ResourceLimitExceeded {
            limit_name,
            limit,
            observed,
            ..
        }) => {
            assert_eq!(limit_name, "max_rational_root_coeff");
            assert!(observed >= limit, "observed={observed} < limit={limit}");
        }
        other => panic!("expected max_rational_root_coeff, got {other:?}"),
    }
    let big_coeff_limits = ShigureLimits {
        max_rational_root_coeff: 10_000_000_000,
        ..ShigureLimits::default()
    };
    let roots = rational_roots_monic_q(&lin_poly, &big_coeff_limits)
        .expect("large u32+ root succeeds without overflow");
    assert_eq!(roots, vec![Rat::from_int(big_root)]);

    // 疎高次 2 項多項式 x^1_000_000_000 - 1 が密配列確保前に max_poly_terms で拒否される
    let zero_q = Rat::zero();
    let mut sparse_q = Poly::zero(1, zero_q);
    sparse_q.add_term(Monomial::from_exps(vec![1_000_000_000]), Rat::from_int(1));
    sparse_q.add_term(Monomial::from_exps(vec![0]), Rat::from_int(-1));
    match univariate_rational_roots(&sparse_q) {
        Err(SilenceReason::ResourceLimitExceeded {
            limit_name,
            limit,
            observed,
            ..
        }) => {
            assert_eq!(limit_name, "max_poly_terms");
            assert!(observed >= limit, "observed={observed} < limit={limit}");
        }
        other => panic!("expected max_poly_terms ResourceLimitExceeded, got {other:?}"),
    }

    // u64 超係数でも observed >= limit が保たれる
    let huge_coeff = BigInt::from(1u8) << 80;
    let mut big_coeff_q = Poly::zero(1, Rat::zero());
    big_coeff_q.add_term(Monomial::from_exps(vec![1]), Rat::from_int(huge_coeff));
    big_coeff_q.add_term(Monomial::from_exps(vec![0]), Rat::from_int(-1));
    match univariate_rational_roots(&big_coeff_q) {
        Err(SilenceReason::ResourceLimitExceeded {
            limit_name,
            limit,
            observed,
            ..
        }) => {
            assert_eq!(limit_name, "max_rational_root_coeff");
            assert!(observed >= limit, "observed={observed} < limit={limit}");
        }
        other => panic!("expected max_rational_root_coeff ResourceLimitExceeded, got {other:?}"),
    }

    // Fp 1変数疎高次多項式でも配列確保前に max_poly_terms で安全に拒否される
    let p = BigUint::from(101u32);
    let zero_fp = FpElem::zero(p.clone()).expect("101 prime");
    let one_fp = zero_fp.one_like();
    let mut sparse_fp = Poly::zero(1, zero_fp.clone());
    sparse_fp.add_term(Monomial::from_exps(vec![1_000_000_000]), one_fp);
    sparse_fp.add_term(
        Monomial::from_exps(vec![0]),
        FpElem::from_checked_prime(BigInt::from(100), p.clone()),
    );
    match as_univariate_in(&sparse_fp, 0, &zero_fp, &limits) {
        Err(SilenceReason::ResourceLimitExceeded {
            limit_name,
            limit,
            observed,
            ..
        }) => {
            assert_eq!(limit_name, "max_poly_terms");
            assert!(observed >= limit, "observed={observed} < limit={limit}");
        }
        other => panic!("expected Fp max_poly_terms ResourceLimitExceeded, got {other:?}"),
    }

    // Frobenius/CZ 分割上限超過時も observed >= limit
    let tight = ShigureLimits {
        max_fp_points: 1,
        ..ShigureLimits::default()
    };
    let mut x_prod = vec![zero_fp.clone(); 5];
    // (t-2)(t-3)(t-5)(t-7) mod 101 = 210 - 247t + 101t^2 - 17t^3 + t^4
    x_prod[0] = FpElem::from_checked_prime(BigInt::from(210), p.clone());
    x_prod[1] = FpElem::from_checked_prime(BigInt::from(-247), p.clone());
    x_prod[2] = FpElem::from_checked_prime(BigInt::from(0), p.clone());
    x_prod[3] = FpElem::from_checked_prime(BigInt::from(-17), p.clone());
    x_prod[4] = zero_fp.one_like();
    if let Err(SilenceReason::ResourceLimitExceeded {
        limit_name,
        limit,
        observed,
        ..
    }) = fp_roots_via_frobenius(&x_prod, &zero_fp, &p, &tight)
    {
        assert_eq!(limit_name, "max_fp_points");
        assert!(observed >= limit, "observed={observed} < limit={limit}");
    }
}

#[test]
fn hensel_overdetermined_fp_open_condition_discriminant_sign_and_peel_candidates() {
    let limits = ShigureLimits::default();

    // 1. 過剰決定系 eqs = [0, x - 1] で独立行選択して Hensel 持ち上げ成功
    let mut eq_zero = Poly::zero(1, BigInt::zero());
    let _ = &mut eq_zero;
    let mut eq_lin = Poly::zero(1, BigInt::zero());
    eq_lin.add_term(Monomial::from_exps(vec![1]), BigInt::from(1));
    eq_lin.add_term(Monomial::from_exps(vec![0]), BigInt::from(-1));
    let w = try_hensel_newton_root_z(&[eq_zero, eq_lin], &[], 1, None, &limits)
        .expect("overdetermined Hensel ok")
        .expect("expected witness");
    assert!(w.verified);
    assert_eq!(w.point, vec![BigInt::from(1)]);

    // 1b. Q 上開条件 `x != 0` 付きで x^2 - 324 = 0 の単純根 +-18 が Z 単元制約 (≡ +-1 mod p) に落とされず復元される
    let mut eq_324 = Poly::zero(1, Rat::zero());
    eq_324.add_term(Monomial::from_exps(vec![2]), Rat::from_int(1));
    eq_324.add_term(Monomial::from_exps(vec![0]), Rat::from_int(-324));
    let mut inv_x_q = Poly::zero(1, Rat::zero());
    inv_x_q.add_term(Monomial::from_exps(vec![1]), Rat::from_int(1));
    let w_q = try_hensel_newton_root_q(&[eq_324.clone()], &[inv_x_q.clone()], 1, None, &limits)
        .expect("Q Hensel with open condition ok")
        .expect("expected Q simple root ±18");
    assert!(w_q.verified);
    assert!(w_q.point == vec![Rat::from_int(18)] || w_q.point == vec![Rat::from_int(-18)]);

    // 1c. Q Hensel で clear_denominators_poly が係数ビット長上限を検査する
    let tight_bits = ShigureLimits {
        max_bigint_bits: 4,
        ..ShigureLimits::default()
    };
    let mut huge_den_eq = Poly::zero(1, Rat::zero());
    huge_den_eq.add_term(Monomial::from_exps(vec![1]), Rat::new(1, 1024).unwrap());
    huge_den_eq.add_term(Monomial::from_exps(vec![0]), Rat::from_int(-1));
    assert!(matches!(
        try_hensel_newton_root_q(&[huge_den_eq], &[], 1, None, &tight_bits),
        Err(AlgebraError::ResourceLimitExceeded { .. })
    ));

    // 1d. Z 上 Hensel で invs_z フィルタ (`|x - 2| == 1` のみ許容 -> x = 1 を選択、x = -1 は除外)
    let mut eq_sq_z = Poly::zero(1, BigInt::zero());
    eq_sq_z.add_term(Monomial::from_exps(vec![2]), BigInt::from(1));
    eq_sq_z.add_term(Monomial::from_exps(vec![0]), BigInt::from(-1));
    let mut inv_z = Poly::zero(1, BigInt::zero());
    inv_z.add_term(Monomial::from_exps(vec![1]), BigInt::from(1));
    inv_z.add_term(Monomial::from_exps(vec![0]), BigInt::from(-2));
    let w_z_inv = try_hensel_newton_root_z(&[eq_sq_z], &[inv_z], 1, None, &limits)
        .expect("Z Hensel with invs_z ok")
        .expect("expected x = 1 satisfying |x - 2| = 1");
    assert!(w_z_inv.verified);
    assert_eq!(w_z_inv.point, vec![BigInt::from(1)]);

    // 2. Fp(101) 多変数開条件 `invertible x_0 * x_1` の解探索＋不整合アフィン witness
    let p101 = BigUint::from(101u32);
    let zero_fp = FpElem::zero(p101.clone()).expect("101 prime");
    let vars = VarOrder::new(vec!["x_0".to_owned(), "x_1".to_owned()]).expect("vars");
    let mut inv_prod = Poly::zero(2, zero_fp.clone());
    inv_prod.add_term(Monomial::from_exps(vec![1, 1]), zero_fp.one_like());
    match solve_fp_algebraic(&[], &[inv_prod.clone()], &vars, &p101, 4, &limits)
        .expect("fp open condition solve")
    {
        FpAlgebraicOutcome::Solutions(sols) => {
            assert!(!sols.is_empty());
            assert!(
                sols.iter()
                    .all(|pt| !inv_prod.eval_at(pt).unwrap().is_zero())
            );
        }
        other => panic!("expected Fp Solutions, got {other:?}"),
    }
    let mut aff_eq1 = Poly::zero(2, zero_fp.clone());
    aff_eq1.add_term(Monomial::from_exps(vec![1, 0]), zero_fp.one_like());
    aff_eq1.add_term(
        Monomial::from_exps(vec![0, 0]),
        FpElem::from_checked_prime(BigInt::from(100), p101.clone()),
    );
    let mut aff_eq2 = Poly::zero(2, zero_fp.clone());
    aff_eq2.add_term(Monomial::from_exps(vec![1, 0]), zero_fp.one_like());
    aff_eq2.add_term(
        Monomial::from_exps(vec![0, 0]),
        FpElem::from_checked_prime(BigInt::from(99), p101.clone()),
    );
    match solve_fp_algebraic(&[aff_eq1, aff_eq2], &[], &vars, &p101, 4, &limits)
        .expect("fp affine inconsistent solve")
    {
        FpAlgebraicOutcome::Empty { witness: Some(wit) } => {
            assert!(wit.verified);
            assert!(!wit.cofactors.is_empty());
        }
        other => panic!("expected Empty with verified EmptyWitness, got {other:?}"),
    }

    // 3. z^2 - t の判別式符号 (-1)^{2*1/2} * (-4*t) = "4*t"
    let zero_t: Vec<Rat> = Vec::new();
    let one_t = vec![Rat::from_int(1)];
    let pos_t = vec![Rat::from_int(0), Rat::from_int(1)];
    let mat_t = vec![vec![zero_t.clone(), pos_t], vec![one_t, zero_t]];
    let rep = analyze_parametric_monodromy_q("t", &mat_t, false, &limits).expect("monodromy");
    assert_eq!(rep.discriminant_poly, "4*t");

    // 4. 大素数 Fp(1009) 上の低次 peel_candidates は deg+1 で完結し打ち切りにならない
    let p1009 = BigUint::from(1009u32);
    let zero_1009 = FpElem::zero(p1009.clone()).expect("1009 prime");
    let ops = FpDomainOps {
        modulus: p1009,
        zero_fp: zero_1009,
    };
    let pc = ops.peel_candidates(2, 16);
    assert_eq!(pc.values.len(), 3);
    assert!(!pc.truncated_by_limit);
}

#[test]
fn determinism_of_multi_violation_validation_and_recovery_errors() {
    // 1. Visibility shared_readouts: HashMap 走査廃止による決定的エラー
    let mut left_map = BTreeMap::new();
    left_map.insert("r1".to_owned(), vec!["a".to_owned()]);
    left_map.insert("r2".to_owned(), vec!["b".to_owned()]);
    let mut right_map = BTreeMap::new();
    right_map.insert("q1".to_owned(), vec!["x".to_owned()]);
    let vt = VisibilityTableSpec {
        coords: vec!["c".to_owned()],
        patches: vec![
            VisibilityTablePatchSpec {
                id: "p1".to_owned(),
                coords: vec!["c".to_owned()],
                rows: vec![
                    VisibilityTableRowSpec {
                        id: "r1".to_owned(),
                        values: vec!["1".to_owned()],
                        eval: vec!["ok".to_owned()],
                        ok: true,
                        pub_vals: vec!["1".to_owned()],
                    },
                    VisibilityTableRowSpec {
                        id: "r2".to_owned(),
                        values: vec!["1".to_owned()],
                        eval: vec!["ok".to_owned()],
                        ok: true,
                        pub_vals: vec!["1".to_owned()],
                    },
                ],
            },
            VisibilityTablePatchSpec {
                id: "p2".to_owned(),
                coords: vec!["c".to_owned()],
                rows: vec![VisibilityTableRowSpec {
                    id: "q1".to_owned(),
                    values: vec!["1".to_owned()],
                    eval: vec!["ok".to_owned()],
                    ok: true,
                    pub_vals: vec!["1".to_owned()],
                }],
            },
        ],
        supports: Vec::new(),
        shared_readouts: vec![VisibilityTableSharedSpec {
            id: "sr".to_owned(),
            p1: "p1".to_owned(),
            p2: "p2".to_owned(),
            left_map,
            right_map,
        }],
        candidates: Vec::new(),
    };
    let vis_spec = VisibilityTaskSpec {
        name: "det_vis".to_owned(),
        coeff_domain: CoeffDomain::Q,
        provenance: prov(),
        nonlinear_out_of_scope: false,
        unobserved_slots: Vec::new(),
        finite_table: Some(vt),
        affine: None,
    };
    let first_vis_err = validate_visibility_task(vis_spec.clone())
        .expect_err("expected visibility err")
        .to_string();
    for _ in 0..8 {
        assert_eq!(
            validate_visibility_task(vis_spec.clone())
                .unwrap_err()
                .to_string(),
            first_vis_err
        );
    }

    // 2. MigrationPlanTreeGroupoid running-intersection 複数違反の決定的エラー
    let mp_spec = MigrationPlanTaskSpec {
        name: "det_mp".to_owned(),
        coeff_domain: CoeffDomain::Q,
        named_bridges: None,
        state_graph: None,
        tree_groupoid: Some(TreeGroupoidSpec {
            steps: 0,
            vars: vec![
                TreeVarSpec {
                    id: "v_b".to_owned(),
                    domain: vec!["0".to_owned()],
                },
                TreeVarSpec {
                    id: "v_a".to_owned(),
                    domain: vec!["0".to_owned()],
                },
            ],
            relations: Vec::new(),
            cost_fns: Vec::new(),
            bags: vec![
                TreeBagSpec {
                    id: "b0".to_owned(),
                    vars: vec!["v_b".to_owned(), "v_a".to_owned()],
                },
                TreeBagSpec {
                    id: "b1".to_owned(),
                    vars: Vec::new(),
                },
                TreeBagSpec {
                    id: "b2".to_owned(),
                    vars: vec!["v_b".to_owned(), "v_a".to_owned()],
                },
            ],
            tree_edges: vec![
                TreeEdgeSpec {
                    a: "b0".to_owned(),
                    b: "b1".to_owned(),
                },
                TreeEdgeSpec {
                    a: "b1".to_owned(),
                    b: "b2".to_owned(),
                },
            ],
            groupoid: None,
        }),
        unbounded_paths: false,
        infinite_candidates: false,
        provenance: prov(),
        undeclared_unobserved_slots: Vec::new(),
    };
    let first_mp_err = CheckedMigrationPlanTask::validate(mp_spec.clone())
        .expect_err("expected running-intersection err")
        .to_string();
    for _ in 0..8 {
        assert_eq!(
            CheckedMigrationPlanTask::validate(mp_spec.clone())
                .unwrap_err()
                .to_string(),
            first_mp_err
        );
    }

    // 3. `recover_and_verify_groupoid` の複数違反時決定性
    let bad_tg_spec = TreeGroupoidSpec {
        steps: 0,
        vars: vec![],
        relations: vec![],
        cost_fns: vec![],
        bags: vec![],
        tree_edges: vec![],
        groupoid: None,
    };
    let bad_grp = GroupoidStateIsoSpec {
        id: "iso_a".to_owned(),
        from: "ObjZ".to_owned(),
        to: "ObjA".to_owned(),
    };
    let mut algo_grp = TreeGroupoidAlgoSpec {
        state_isos: vec![
            bad_grp,
            GroupoidStateIsoSpec {
                id: "iso_b".to_owned(),
                from: "ObjB".to_owned(),
                to: "ObjC".to_owned(),
            },
        ],
        state_identities: Vec::new(),
        state_compositions: Vec::new(),
        state_var: None,
        alpha_var: Some("a".to_owned()),
        beta_var: Some("b".to_owned()),
        step_vars: Vec::new(),
        conn_vars: Vec::new(),
        fixed_vars: Vec::new(),
        step_mors: Vec::new(),
        step_identities: Vec::new(),
        step_compositions: Vec::new(),
    };
    algo_grp.state_identities.clear();
    let var_idx = std::collections::HashMap::new();
    let val_idx = Vec::new();
    let first_rec_err = format!(
        "{:?}",
        super::migration_groupoid_recovery::recover_and_verify_groupoid(
            &bad_tg_spec,
            &algo_grp,
            &var_idx,
            &val_idx,
            &[],
            &Rat::from_int(0),
            10,
        )
        .expect_err("missing state_identity")
    );
    for _ in 0..8 {
        assert_eq!(
            format!(
                "{:?}",
                super::migration_groupoid_recovery::recover_and_verify_groupoid(
                    &bad_tg_spec,
                    &algo_grp,
                    &var_idx,
                    &val_idx,
                    &[],
                    &Rat::from_int(0),
                    10,
                )
                .unwrap_err()
            ),
            first_rec_err
        );
    }
}

#[test]
fn ir_validation_gaps_panic_free_as_rat_ariadne_oob_and_empty_patch() {
    // 1. MultiLiftTaskSpec validation gaps
    let bad_overlap = MultiLiftTaskSpec {
        name: "bad_ov".to_owned(),
        coeff_domain: CoeffDomain::Q,
        provenance: prov(),
        triple_lift: None,
        nonabelian_overlap: Some(MultiLiftOverlapSpec {
            elements: vec!["e".to_owned()],
            identity: 2,
            mul_table: vec![vec![0]],
            patches: vec!["p1".to_owned(), "p2".to_owned(), "p3".to_owned()],
            effective_descent: true,
            transitions: Vec::new(),
            allowed: Vec::new(),
            psis: Vec::new(),
            cocycles: Vec::new(),
        }),
        future_req: None,
        unobserved_slots: Vec::new(),
    };
    assert!(validate_multi_lift_task(bad_overlap).is_err());

    let bad_fr = MultiLiftTaskSpec {
        name: "bad_fr".to_owned(),
        coeff_domain: CoeffDomain::Q,
        provenance: prov(),
        triple_lift: None,
        nonabelian_overlap: None,
        future_req: Some(MultiLiftFutureReqSpec {
            req_vars: vec!["x".to_owned()],
            internal_vars: vec!["x".to_owned()],
            laws: Vec::new(),
            base_ring_contrast: None,
            candidates: vec![MultiLiftNamedVecSpec {
                id: "c0".to_owned(),
                values: BTreeMap::new(),
            }],
            requirements: Vec::new(),
            theory_comparisons: Vec::new(),
        }),
        unobserved_slots: Vec::new(),
    };
    assert!(validate_multi_lift_task(bad_fr).is_err());

    // 2. OpenRepairTaskSpec validation gaps
    let bad_extra_edge = OpenRepairTaskSpec {
        name: "bad_or".to_owned(),
        coeff_domain: CoeffDomain::Q,
        provenance: prov(),
        closed_impossibility: Some(ClosedImpossibilitySpec {
            kernel_dim: 2,
            vertices: vec!["v0".to_owned(), "v1".to_owned()],
            fixed_vertices: Vec::new(),
            permission_inclusion: true,
            edges: Vec::new(),
            faces: Vec::new(),
            ambient_extension: Some(crate::ir::open_repair::AmbientExtensionSpec {
                extra_vertices: Vec::new(),
                extra_fixed_vertices: Vec::new(),
                extra_edges: vec![OpenRepairEdgeSpec {
                    name: "e_ext".to_owned(),
                    src: "v0".to_owned(),
                    dst: "v1".to_owned(),
                    role: OpenRepairEdgeRole::Fixed,
                    allowed_local: None,
                    allowed_ambient: None,
                    transport: Some(vec![vec![]]),
                }],
                extra_faces: Vec::new(),
            }),
        }),
        internal_replace: None,
        unobserved_slots: Vec::new(),
    };
    assert!(validate_open_repair_task(bad_extra_edge).is_err());

    let bad_iso_keys = OpenRepairTaskSpec {
        name: "bad_iso".to_owned(),
        coeff_domain: CoeffDomain::Q,
        provenance: prov(),
        closed_impossibility: None,
        internal_replace: Some(InternalReplaceSpec {
            shared_vars: vec!["s".to_owned()],
            shared_candidates: Vec::new(),
            external_vars: Vec::new(),
            nonlinear_out_of_scope: false,
            before_side: InternalSideSpec {
                internal_vars: vec!["b".to_owned()],
                internal_candidates: Vec::new(),
                laws: Vec::new(),
            },
            after_side: InternalSideSpec {
                internal_vars: vec!["a".to_owned()],
                internal_candidates: Vec::new(),
                laws: Vec::new(),
            },
            scopes: Vec::new(),
            subdivision: None,
            strict_iso: Some(StrictIsoWitnessSpec {
                forward: BTreeMap::from([("unknown".to_owned(), PolyExpr::param("b"))]),
                backward: BTreeMap::new(),
            }),
        }),
        unobserved_slots: Vec::new(),
    };
    assert!(validate_open_repair_task(bad_iso_keys).is_err());

    // 3. ScalarVal::Fp.as_rat() は panic せず Err を返す
    let fe = FpElem::zero(BigUint::from(5u32)).expect("5 prime");
    assert!(matches!(
        ScalarVal::Fp(fe).as_rat(),
        Err(SilenceReason::UnsupportedCoeffRing { .. })
    ));

    // 4. Ariadne merge node OOB は panic せず Err を返す
    let limits = ShigureLimits::default();
    assert!(matches!(
        synthesize_ariadne_with_tree(
            Vec::new(),
            AriadneMergeNode::Leaf(99),
            &Rat::zero(),
            &limits,
        ),
        Err(AlgebraError::OutOfScope { .. })
    ));

    // 5. 空パッチ VisibilityTableSpec は無限ループせず終了する
    let empty_ft = VisibilityTableSpec {
        coords: Vec::new(),
        patches: Vec::new(),
        supports: Vec::new(),
        shared_readouts: Vec::new(),
        candidates: Vec::new(),
    };
    let mut clauses = Vec::new();
    let mut checks = Vec::new();
    let (det, ok) =
        solve_finite_table(&empty_ft, &mut clauses, &mut checks).expect("empty table finishes");
    assert!(det.patches.is_empty());
    assert!(ok);

    // 6. quotient_norm 疎 BFS で distinguishing word を正常復元する
    let q_sys = PartialOpSystem {
        states: vec!["s0".into(), "s1".into(), "s2".into()],
        obs: vec!["same".into(), "same".into(), "diff".into()],
        ops: vec![PartialUnaryOp {
            name: "step".into(),
            transitions: vec![Some(1), Some(2), Some(2)],
        }],
        requests: vec![(0, 1)],
    };
    let q_rep = analyze_totalized_quotient(&q_sys, &limits).expect("quotient BFS ok");
    assert!(!q_rep.domain_preserved_and_reflected);
    let conflict = q_rep.conflict.expect("conflict witness");
    assert_eq!(conflict.reason, PartialConflictReason::ObservationMismatch);
    assert_eq!(conflict.word, vec!["step".to_owned()]);
}
