//! `archsig-shigure::solver` の private 内部 API 向け白箱単体テスト集約モジュール。

mod limits_and_controls {

    use crate::algebra::ariadne::{AriadneMergeNode, synthesize_ariadne_with_tree};
    use crate::algebra::fp_solve::{
        FpAlgebraicOutcome, as_univariate_in, fp_roots_via_frobenius, solve_fp_algebraic,
    };
    use crate::algebra::hensel::{try_hensel_newton_root_q, try_hensel_newton_root_z};
    use crate::algebra::poly::{AlgebraError, Monomial, Poly, VarOrder};
    use crate::algebra::quotient_norm::{
        PartialConflictReason, PartialOpSystem, PartialUnaryOp, analyze_totalized_quotient,
    };
    use crate::algebra::scalar::{FpElem, Rat, RingCoeff};
    use crate::algebra::spectral_monodromy::{
        analyze_parametric_monodromy_q, rational_roots_monic_q,
    };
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
    use crate::solver::family_eval::{ScalarVal, univariate_rational_roots};
    use crate::solver::int_obs_math::factor_prime_powers;
    use crate::solver::safe_scheme_control_eval::{ControlDomainOps, FpDomainOps};
    use crate::solver::visibility::solve_finite_table;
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
            other => {
                panic!("expected max_rational_root_coeff ResourceLimitExceeded, got {other:?}")
            }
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
            crate::solver::migration_groupoid_recovery::recover_and_verify_groupoid(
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
                    crate::solver::migration_groupoid_recovery::recover_and_verify_groupoid(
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
}

mod completions_and_preservation {

    use crate::algebra::QuotientStratum;
    use crate::algebra::ariadne::{
        AriadneMergeNode, AriadneTreeResult, compute_dual_minimal_scopes,
    };
    use crate::algebra::artin::FiniteAlgebra;
    use crate::algebra::constructible::{
        ConstructibleSet, LocallyClosedStratum, project_stratum_image,
    };
    use crate::algebra::fp_solve::solve_fp_algebraic;
    use crate::algebra::linear::{
        smith_normal_form_z_with_inverses_and_limits, solve_fp_enumeration_with_limit_name,
    };
    use crate::algebra::modular_domain_tor::{ModularDomainSpec, analyze_modular_domain_transport};
    use crate::algebra::partition::enumerate_set_partitions;
    use crate::algebra::poly::{AlgebraError, Poly, VarOrder};
    use crate::algebra::scalar::{FpElem, Rat};
    use crate::control::{check_cancelled_silence, is_prime_checked, run_with_context};
    use crate::ir::partial::{
        FinitePartialPresentation, PartialRecordKind, PartialRecordSpec, PartialSlotDecl,
    };
    use crate::ir::revision::{RevisionConstraintSpec, RevisionCoordSpec, RevisionPredicate};
    use crate::ir::term::{CoeffDomain, PolyExpr, ScalarLit};
    use crate::ir::validate::{ValidationError, validate_coeff_domain};
    use crate::limits::ShigureLimits;
    use crate::solver::coord_completions::enumerate_coord_completions_with_limit;
    use crate::solver::open_repair_replace::extract_affine_linear;
    use crate::solver::partial_completions::{cartesian_args, enumerate_completions_for_records};
    use crate::solver::preservation::is_stratum_covered_by_union;
    use archsig_common::control::{Control, Signal};
    use num_bigint::{BigInt, BigUint};
    use std::collections::BTreeMap;
    use std::sync::{Arc, atomic::AtomicI32};

    fn cancelled_control(sig_num: i32) -> Control {
        Control::from_signal_flag(Arc::new(AtomicI32::new(sig_num)), 2, 15)
    }

    fn assert_cancelled_reason(reason: &crate::ir::result::SilenceReason, expected_cond: &str) {
        match reason {
            crate::ir::result::SilenceReason::ApplicabilityConditionNotMet {
                condition, ..
            } => {
                assert_eq!(
                    condition, expected_cond,
                    "expected condition `{expected_cond}`, got `{condition}` ({reason:?})"
                );
            }
            other => panic!("expected cancelled ApplicabilityConditionNotMet, got {other:?}"),
        }
    }

    #[test]
    fn silence_reason_cancelled_helper_and_unified_solvers() {
        let custom = crate::ir::result::SilenceReason::cancelled(Signal::Timeout, "timed out");
        assert_cancelled_reason(&custom, "cancelled:timeout");

        let sig_ctl = cancelled_control(2);
        let limits = ShigureLimits::default();
        run_with_context(&limits, &sig_ctl, || {
            let s_err = check_cancelled_silence("unit").unwrap_err();
            assert_cancelled_reason(&s_err, "cancelled:SIGINT");

            // 1. linear::solve_fp_enumeration_with_limit_name
            let fp_err = solve_fp_enumeration_with_limit_name(
                &[],
                &[],
                1,
                &BigUint::from(5u32),
                16,
                "max_fp_points",
            )
            .unwrap_err();
            assert_cancelled_reason(&fp_err, "cancelled:SIGINT");

            // 2. constructible::ConstructibleSet::from_strata
            let v1 = VarOrder::new(vec!["x".to_owned()]).unwrap();
            let st = LocallyClosedStratum {
                equations: vec![Poly::var(1, 0, Rat::zero())],
                invertibles: vec![],
            };
            let cs_err = ConstructibleSet::from_strata(v1.clone(), vec![st.clone()]).unwrap_err();
            assert_cancelled_reason(&cs_err, "cancelled:SIGINT");

            // 3. constructible_image::project_stratum_image -> stratify_projection_branch
            let v2 = VarOrder::new(vec!["y".to_owned(), "x".to_owned()]).unwrap();
            let st2 = LocallyClosedStratum {
                equations: vec![Poly::var(2, 0, Rat::zero())],
                invertibles: vec![],
            };
            let proj_err = project_stratum_image(&st2, 1, &v1).unwrap_err();
            let _ = v2;
            assert_cancelled_reason(&proj_err, "cancelled:SIGINT");

            // 4. preservation::is_stratum_covered_by_union
            let qst = QuotientStratum {
                equations: st.equations,
                invertibles: st.invertibles,
            };
            let cov_err =
                is_stratum_covered_by_union(&[Poly::var(1, 0, Rat::zero())], &[], &[qst], &v1)
                    .unwrap_err();
            assert_cancelled_reason(&cov_err, "cancelled:SIGINT");

            // 5. partial_completions::enumerate_completions_for_records -> backtrack_completions
            let fin = FinitePartialPresentation {
                sorts: BTreeMap::from([("S".into(), vec!["a".into()])]),
                operations: vec![],
                relations: vec![],
                slots: vec![PartialSlotDecl {
                    name: "x".into(),
                    sort: "S".into(),
                    domain_values: vec!["a".into()],
                }],
                background_constraints: vec![],
                records: vec![],
                max_completions: 8,
            };
            let pc_err = enumerate_completions_for_records(&fin, &[], true).unwrap_err();
            assert_cancelled_reason(&pc_err, "cancelled:SIGINT");

            // 6. coord_completions::enumerate_coord_completions_with_limit -> backtrack_all
            let coords = vec![RevisionCoordSpec {
                id: "x".into(),
                domain_values: vec![ScalarLit::Z(BigInt::from(0))],
            }];
            let cc_err = enumerate_coord_completions_with_limit(
                &coords,
                &[],
                &[],
                &[],
                &CoeffDomain::Z,
                8,
                "max_revision_completions",
            )
            .unwrap_err();
            assert_cancelled_reason(&cc_err, "cancelled:SIGINT");
        });
    }

    #[test]
    fn huge_pow_and_large_prime_modulus_respect_limits_and_control() {
        let limits = ShigureLimits {
            max_bigint_bits: 128,
            ..ShigureLimits::default()
        };
        let ok_ctl = Control::unlimited();
        run_with_context(&limits, &ok_ctl, || {
            // 1. Poly::eval_at での巨大指数 x^100_000_000 (x = 2)
            let x = Poly::var(1, 0, Rat::zero());
            let big_x = x.checked_pow_bounded(100_000_000, &limits, "test");
            assert!(big_x.is_ok(), "single monomial 1*x^100M is sparse");
            let p_big = big_x.unwrap();
            let err_eval = p_big
                .eval_at(&[Rat::from_int(BigInt::from(2))])
                .unwrap_err();
            assert!(matches!(
                err_eval,
                AlgebraError::ResourceLimitExceeded {
                    ref limit_name,
                    ..
                } if limit_name == "max_bigint_bits"
            ));
            let err_part = p_big
                .try_partial_eval(&BTreeMap::from([(0usize, Rat::from_int(BigInt::from(2)))]))
                .unwrap_err();
            assert!(matches!(
                err_part,
                AlgebraError::ResourceLimitExceeded {
                    ref limit_name,
                    ..
                } if limit_name == "max_bigint_bits"
            ));

            // 2. FiniteAlgebra::eval_poly でも 1^u32::MAX / 大ビット係数を検算
            let alg = FiniteAlgebra::base_ring(Rat::zero());
            let one_ok = alg.pow(&[Rat::one()], u32::MAX).unwrap();
            assert_eq!(one_ok, vec![Rat::one()]);

            // 3. open_repair_replace::extract_affine_linear: 1^u32::MAX がハングせず 2^100M は即拒否
            let vars = BTreeMap::new();
            let e_one = PolyExpr::pow(PolyExpr::Const(ScalarLit::Z(BigInt::from(1))), u32::MAX);
            let lin_one =
                extract_affine_linear(&e_one, &vars, 0, &CoeffDomain::Q, &Rat::zero(), &limits)
                    .unwrap()
                    .unwrap();
            assert_eq!(lin_one.constant, Rat::one());

            let e_huge = PolyExpr::pow(PolyExpr::Const(ScalarLit::Z(BigInt::from(2))), 100_000_000);
            let err_rep =
                extract_affine_linear(&e_huge, &vars, 0, &CoeffDomain::Q, &Rat::zero(), &limits)
                    .unwrap_err();
            assert!(matches!(
                err_rep,
                crate::ir::result::SilenceReason::ResourceLimitExceeded {
                    ref limit_name,
                    ..
                } if limit_name == "max_bigint_bits"
            ));
        });

        // 4. 大ビット素数 Fp(p) 判定: max_bigint_bits=16 で 31bit 素数を即拒否、中断時は Cancelled
        let tight_bits = ShigureLimits {
            max_bigint_bits: 16,
            ..ShigureLimits::default()
        };
        let m31 = BigUint::from(2_147_483_647u64); // 31 bits > 16
        run_with_context(&tight_bits, &ok_ctl, || {
            let e_prime = is_prime_checked(&m31, "test_prime").unwrap_err();
            assert!(matches!(
                e_prime,
                AlgebraError::ResourceLimitExceeded {
                    ref limit_name,
                    limit: 16,
                    observed: 31,
                    ..
                } if limit_name == "max_bigint_bits"
            ));
            let e_fp = FpElem::try_zero(m31.clone()).unwrap_err();
            assert!(matches!(
                e_fp,
                AlgebraError::ResourceLimitExceeded {
                    ref limit_name,
                    ..
                } if limit_name == "max_bigint_bits"
            ));
            let e_val = validate_coeff_domain(&CoeffDomain::Fp(m31.clone()), "test").unwrap_err();
            assert!(matches!(
                e_val,
                ValidationError::ResourceLimitExceeded {
                    ref limit_name,
                    ..
                } if limit_name == "max_bigint_bits"
            ));
        });

        let cancel_ctl = cancelled_control(2);
        run_with_context(&limits, &cancel_ctl, || {
            let e_val_cancel =
                validate_coeff_domain(&CoeffDomain::Fp(BigUint::from(17u32)), "test").unwrap_err();
            assert!(matches!(
                e_val_cancel,
                ValidationError::Cancelled {
                    signal: Signal::Int,
                    ..
                }
            ));
        });
    }

    #[test]
    fn backtrack_cartesian_and_hitting_set_cumulative_limits_enforced() {
        let tight = ShigureLimits {
            max_subset_steps: 5,
            max_hitting_set_steps: 3,
            ..ShigureLimits::default()
        };
        let ok_ctl = Control::unlimited();
        run_with_context(&tight, &ok_ctl, || {
            // 1. 解 0 件のバックトラック (partial_completions): 3変数 x 各2値 で 5 ステップ超 -> max_subset_steps
            let fin_unsat = FinitePartialPresentation {
                sorts: BTreeMap::from([("V".into(), vec!["a".into(), "b".into()])]),
                operations: vec![],
                relations: vec![],
                slots: vec![
                    PartialSlotDecl {
                        name: "s1".into(),
                        sort: "V".into(),
                        domain_values: vec!["a".into(), "b".into()],
                    },
                    PartialSlotDecl {
                        name: "s2".into(),
                        sort: "V".into(),
                        domain_values: vec!["a".into(), "b".into()],
                    },
                    PartialSlotDecl {
                        name: "s3".into(),
                        sort: "V".into(),
                        domain_values: vec!["a".into(), "b".into()],
                    },
                ],
                background_constraints: vec![],
                records: vec![PartialRecordSpec {
                    id: "r1".into(),
                    kind: PartialRecordKind::SlotAssignment {
                        slot: "s3".into(),
                        value: "c".into(), // 不一致値のため葉で棄却されるが内部探索ステップは増える
                    },
                }],
                max_completions: 100,
            };
            let pc_err = enumerate_completions_for_records(&fin_unsat, &fin_unsat.records, true)
                .unwrap_err();
            assert!(matches!(
                pc_err,
                crate::ir::result::SilenceReason::ResourceLimitExceeded {
                    ref limit_name,
                    ..
                } if limit_name == "max_subset_steps"
            ));

            // 2. coord_completions 0解バックトラック -> max_subset_steps
            let coords = vec![
                RevisionCoordSpec {
                    id: "x0".into(),
                    domain_values: vec![
                        ScalarLit::Z(BigInt::from(1)),
                        ScalarLit::Z(BigInt::from(2)),
                    ],
                },
                RevisionCoordSpec {
                    id: "x1".into(),
                    domain_values: vec![
                        ScalarLit::Z(BigInt::from(1)),
                        ScalarLit::Z(BigInt::from(2)),
                    ],
                },
                RevisionCoordSpec {
                    id: "x2".into(),
                    domain_values: vec![
                        ScalarLit::Z(BigInt::from(1)),
                        ScalarLit::Z(BigInt::from(2)),
                    ],
                },
            ];
            let unsat_con = RevisionConstraintSpec {
                id: "never".into(),
                support: vec!["x0".into(), "x1".into(), "x2".into()],
                predicate: RevisionPredicate::LinearZero {
                    terms: vec![
                        (ScalarLit::Z(BigInt::from(1)), "x0".into()),
                        (ScalarLit::Z(BigInt::from(1)), "x1".into()),
                        (ScalarLit::Z(BigInt::from(1)), "x2".into()),
                    ],
                },
            };
            let cc_err = enumerate_coord_completions_with_limit(
                &coords,
                &[],
                &[],
                &[&unsat_con],
                &CoeffDomain::Z,
                100,
                "max_revision_completions",
            )
            .unwrap_err();
            assert!(matches!(
                cc_err,
                crate::ir::result::SilenceReason::ResourceLimitExceeded {
                    ref limit_name,
                    ..
                } if limit_name == "max_subset_steps"
            ));

            // 3. cartesian_args / enumerate_set_partitions のステップ・直積上限
            let sorts = BTreeMap::from([("S".into(), vec!["a".into(), "b".into(), "c".into()])]);
            let cart_err = cartesian_args(&["S".into(), "S".into()], &sorts, 5).unwrap_err();
            assert!(matches!(
                cart_err,
                crate::ir::result::SilenceReason::ResourceLimitExceeded {
                    ref limit_name,
                    ..
                } if limit_name == "max_subset_steps"
            ));
            let part_err =
                enumerate_set_partitions(&["a".into(), "b".into(), "c".into(), "d".into()], 100)
                    .unwrap_err();
            assert!(matches!(
                part_err,
                AlgebraError::ResourceLimitExceeded {
                    ref limit_name,
                    ..
                } if limit_name == "max_subset_steps"
            ));

            // 4. Ariadne 双対ヒット集合の累積予算超過
            // candidate edges e_0, e_1, e_2 と 2*e_0 + 2*e_1 + 2*e_2 = 1 の不能ではないが各単一・対が反証される系:
            // 各ループで少なくとも 1+ ステップ消費し、累積 max_hitting_set_steps=3 で停止する
            let tree_res = AriadneTreeResult {
                tree: AriadneMergeNode::Merge {
                    id: "root".into(),
                    children: vec![],
                    eliminated_vars: vec![],
                    public_vars: vec![0, 1, 2],
                },
                leaf_summaries: vec![],
                merge_summaries: vec![],
                root_vars: vec![0, 1, 2],
                root_equations: vec![
                    (vec![Rat::one(), Rat::zero(), Rat::zero()], Rat::one()),
                    (vec![Rat::zero(), Rat::one(), Rat::zero()], Rat::one()),
                    (vec![Rat::zero(), Rat::zero(), Rat::one()], Rat::one()),
                ],
                root_inconsistent: false,
                root_inconsistency_cert: None,
                tree_depth: 1,
            };
            let dual_err =
                compute_dual_minimal_scopes(&[], &tree_res, &[0, 1, 2], 3, &Rat::zero(), &tight)
                    .unwrap_err();
            assert!(matches!(
                dual_err,
                AlgebraError::ResourceLimitExceeded {
                    ref limit_name,
                    limit,
                    observed,
                    ..
                } if limit_name == "max_hitting_set_steps" && observed >= limit
            ));
        });
    }

    #[test]
    fn snf_inv_bigint_bit_limit_preserved_in_modular_domain_tor1() {
        // 列ベクトルは全て <= 5 bit だが、SNF 本体 (<= 11 bit) は max_bigint_bits=12 を満たし、
        // 逆行列追跡 u_inv のみが 14 bit > 12 で失敗する行列に対し ResourceLimitExceeded("max_bigint_bits") を保持すること
        let mat = vec![
            vec![BigInt::from(23), BigInt::from(23), BigInt::from(31)],
            vec![BigInt::from(3), BigInt::from(-2), BigInt::from(23)],
            vec![BigInt::from(7), BigInt::from(2), BigInt::from(31)],
        ];
        let tight = ShigureLimits {
            max_bigint_bits: 12,
            ..ShigureLimits::default()
        };
        let direct = smith_normal_form_z_with_inverses_and_limits(&mat, 3, &tight)
            .expect("SNF forward pass must succeed within max_bigint_bits=12");
        assert!(
            matches!(
                direct.u_inv,
                Err(AlgebraError::ResourceLimitExceeded {
                    ref limit_name,
                    limit: 12,
                    observed,
                    ref detail,
                }) if limit_name == "max_bigint_bits" && observed > 12 && detail.contains("snf_z_u_inv")
            ),
            "expected u_inv to fail with snf_z_u_inv ResourceLimitExceeded, got {:?}",
            direct.u_inv
        );

        let spec = ModularDomainSpec {
            ambient_dim: 3,
            ambient_relations: vec![],
            u_gens: vec![
                vec![BigInt::from(23), BigInt::from(3), BigInt::from(7)],
                vec![BigInt::from(23), BigInt::from(-2), BigInt::from(2)],
                vec![BigInt::from(31), BigInt::from(23), BigInt::from(31)],
            ],
            v_gens: vec![],
            value_map_u: None,
            target_domain: CoeffDomain::Fp(BigUint::from(2u32)),
        };
        let err = analyze_modular_domain_transport(&spec, &tight).unwrap_err();
        assert!(
            matches!(
                err,
                AlgebraError::ResourceLimitExceeded {
                    ref limit_name,
                    limit: 12,
                    observed,
                    ref detail,
                } if limit_name == "max_bigint_bits" && observed > 12 && detail.contains("snf_z_u_inv")
            ),
            "expected ResourceLimitExceeded(snf_z_u_inv), got {err:?}"
        );
    }

    #[test]
    fn fp_elem_try_zero_and_solve_fp_algebraic_preserve_cancel_and_limits() {
        let vars = VarOrder::new(vec!["x".to_owned()]).unwrap();
        let tight = ShigureLimits {
            max_bigint_bits: 1,
            ..ShigureLimits::default()
        };
        let p5 = BigUint::from(5u32);
        run_with_context(&tight, &Control::unlimited(), || {
            let lim_err = FpElem::try_zero(p5.clone()).unwrap_err();
            assert!(matches!(
                lim_err,
                AlgebraError::ResourceLimitExceeded {
                    ref limit_name,
                    limit: 1,
                    observed: 3,
                    ..
                } if limit_name == "max_bigint_bits"
            ));
            let reason = solve_fp_algebraic(&[], &[], &vars, &p5, 1, &tight).unwrap_err();
            assert!(
                matches!(
                    reason,
                    crate::ir::result::SilenceReason::ResourceLimitExceeded {
                        ref limit_name,
                        limit: 1,
                        observed: 3,
                        ..
                    } if limit_name == "max_bigint_bits"
                ),
                "expected ResourceLimitExceeded, got {reason:?}"
            );
        });

        let sig = cancelled_control(2);
        run_with_context(&ShigureLimits::default(), &sig, || {
            let cancel_err = FpElem::try_zero(p5.clone()).unwrap_err();
            assert!(matches!(
                cancel_err,
                AlgebraError::Cancelled {
                    signal: Signal::Int,
                    ..
                }
            ));
            let reason =
                solve_fp_algebraic(&[], &[], &vars, &p5, 1, &ShigureLimits::default()).unwrap_err();
            assert_cancelled_reason(&reason, "cancelled:SIGINT");
        });
    }
}

mod family_chevalley_internal {
    use crate::ir::change::{
        ChangeSpec, EditableTarget, FixedTarget, NamedPoly, ParamDecl, PointDomain,
    };
    use crate::ir::family::{
        CandidateFamilySpec, CandidateMember, CandidateSpace, CheckedFamilySpec, FamilySpec,
        GoodnessSpec, PreservationGoodnessSource, ReadingComparisonSpec, RealizationFamilySpec,
        RealizationMember, RealizationSpace,
    };
    use crate::ir::observation::{
        CandidateObservationDecl, CheckedObservationTask, ObservationTaskSpec,
    };
    use crate::ir::presentation::{
        ComparisonPair, CoordDecl, CoordValue, LawKind, OperationDecl, PhaseDecl, Presentation,
        SortDecl, StateComparison, StateLaw, TranslatedStep, TranslatedWord, WordTranslation,
    };
    use crate::ir::provenance::{MathClause, OriginKind, Provenance, SourceRef};
    use crate::ir::result::{SilenceReason, Verdict};
    use crate::ir::robustness::{
        CandidateSelector, CheckedChevalleyTask, CheckedRobustnessTask, ChevalleyTaskSpec,
        RobustnessTaskSpec,
    };
    use crate::ir::term::{CoeffDomain, PolyExpr, ScalarLit};
    use crate::solver::family_eval::enumerate_realizations_for_base;
    use crate::solver::*;
    use std::collections::BTreeMap;

    fn origin(id: &str) -> SourceRef {
        SourceRef::new(id, OriginKind::HumanAdopted).with_location(
            "regression-spec",
            "phase3_regressions.law",
            Some((1, 20)),
        )
    }

    fn prov(id: &str, clause: MathClause) -> Provenance {
        Provenance::new(vec![origin(id)], vec![clause])
    }

    fn z_lit(n: i64) -> ScalarLit {
        ScalarLit::int(n)
    }

    fn q_lit(n: i64) -> ScalarLit {
        ScalarLit::rat(n, 1).expect("denominator 1 is valid")
    }

    fn q_expr(n: i64) -> PolyExpr {
        PolyExpr::constant(q_lit(n))
    }

    fn fp_lit(v: i64, m: u64) -> ScalarLit {
        ScalarLit::fp(v.into(), m.into()).expect("valid modulus")
    }

    fn fp_expr(v: i64, m: u64) -> PolyExpr {
        PolyExpr::constant(fp_lit(v, m))
    }

    fn c1_empty_candidate_family(cand_space: CandidateSpace) -> FamilySpec {
        FamilySpec {
            name: "c1_empty_cb".into(),
            coeff_domain: CoeffDomain::Q,
            realizations: RealizationFamilySpec {
                name: "u_line".into(),
                u_vars: vec!["u".into()],
                b_vars: vec!["b".into()],
                reading_q: vec![q_expr(0)],
                space: RealizationSpace::PolynomialScheme {
                    equations: vec![],
                    invertibles: vec![],
                    is_raw_candidate: false,
                    origin: origin("orig-u"),
                },
            },
            candidates: CandidateFamilySpec {
                name: "c_empty".into(),
                c_vars: vec!["c".into()],
                pi: vec![PolyExpr::param("c")],
                space: cand_space,
            },
            goodness: GoodnessSpec::Direct {
                equations: vec![NamedPoly::new(
                    "ok",
                    PolyExpr::diff(PolyExpr::param("u"), PolyExpr::param("c")),
                )],
                invertibles: vec![],
                preservation: None,
                raw_sequence: None,
            },
            reading_comparison: None,
            provenance: prov("orig-fam", MathClause::G140E4),
        }
    }

    #[test]
    fn c1_infinite_u_with_empty_cb_refutes_pointwise_and_common() {
        let cases = [
            (
                "empty_finite_members",
                CandidateSpace::FiniteMembers(vec![]),
                PointDomain::AlgebraicClosure,
            ),
            (
                "mismatched_pi_fiber",
                CandidateSpace::FiniteMembers(vec![CandidateMember {
                    id: "c1".into(),
                    assignments: BTreeMap::from([("c".into(), CoordValue::Observed(q_lit(1)))]),
                    origin: origin("orig-c1"),
                }]),
                PointDomain::AlgebraicClosure,
            ),
        ];

        for (label, space, pt_dom) in cases {
            let task = CheckedRobustnessTask::validate(RobustnessTaskSpec {
                name: format!("c1_{label}"),
                family: c1_empty_candidate_family(space),
                point_domain: pt_dom,
                base_value: vec![q_lit(0)],
                designated_candidate: None,
                check_universal_ring: false,
                fine_base_value: None,
                provenance: prov("orig-task", MathClause::G140E4),
            })
            .expect("task validates");

            let out = solve_robustness_task(&task);
            let detail = out.robustness().expect("robustness detail");
            assert!(
                detail.fiber_non_empty.non_empty,
                "{label}: U_b must be non-empty"
            );
            assert_eq!(
                out.verdict,
                Verdict::Refuted,
                "{label}: empty C_b with non-empty U_b must refute"
            );
            let pw = detail.pointwise.as_ref().expect("pointwise result");
            assert!(!pw.satisfied, "{label}: pointwise must be false");
            assert!(
                pw.counterexample.is_some(),
                "{label}: pointwise must record witness u in U_b"
            );
            let cc = detail.common_candidate.as_ref().expect("common result");
            assert!(!cc.satisfied, "{label}: common candidate must be false");
        }
    }

    fn c2_z_domain_rational_root_family(good_expr: PolyExpr, eq_expr: PolyExpr) -> FamilySpec {
        FamilySpec {
            name: "c2_z_rat_root".into(),
            coeff_domain: CoeffDomain::Z,
            realizations: RealizationFamilySpec {
                name: "u_scheme".into(),
                u_vars: vec!["u".into()],
                b_vars: vec!["b".into()],
                reading_q: vec![PolyExpr::int(0)],
                space: RealizationSpace::PolynomialScheme {
                    equations: vec![NamedPoly::new("u_eq", eq_expr)],
                    invertibles: vec![],
                    is_raw_candidate: false,
                    origin: origin("orig-u"),
                },
            },
            candidates: CandidateFamilySpec {
                name: "c_fixed".into(),
                c_vars: vec!["c".into()],
                pi: vec![PolyExpr::int(0)],
                space: CandidateSpace::FiniteMembers(vec![CandidateMember {
                    id: "c_one".into(),
                    assignments: BTreeMap::from([("c".into(), CoordValue::Observed(z_lit(1)))]),
                    origin: origin("orig-c1"),
                }]),
            },
            goodness: GoodnessSpec::Direct {
                equations: vec![NamedPoly::new("ok", good_expr)],
                invertibles: vec![],
                preservation: None,
                raw_sequence: None,
            },
            reading_comparison: None,
            provenance: prov("orig-fam", MathClause::G140E4),
        }
    }

    #[test]
    fn c2_z_coeff_domain_preserves_rational_solutions_without_truncation_or_panic() {
        // 2u - 1 = 0 has rational solution u = 1/2 (not truncated to 0); u - c != 0 when c = 1.
        let eq_half = PolyExpr::diff(
            PolyExpr::prod(PolyExpr::int(2), PolyExpr::param("u")),
            PolyExpr::int(1),
        );
        let good_eq_c = PolyExpr::diff(PolyExpr::param("u"), PolyExpr::param("c"));
        for pt_dom in [PointDomain::RationalPoints, PointDomain::AlgebraicClosure] {
            let task = CheckedRobustnessTask::validate(RobustnessTaskSpec {
                name: "c2_linear_half".into(),
                family: c2_z_domain_rational_root_family(good_eq_c.clone(), eq_half.clone()),
                point_domain: pt_dom,
                base_value: vec![z_lit(0)],
                designated_candidate: Some(CandidateSelector::ById("c_one".into())),
                check_universal_ring: false,
                fine_base_value: None,
                provenance: prov("orig-task", MathClause::G140E4),
            })
            .expect("task validates");
            let out = solve_robustness_task(&task);
            assert_eq!(out.verdict, Verdict::Refuted);
            let detail = out.robustness().cloned().unwrap();
            assert!(detail.fiber_non_empty.non_empty);
            let ce = detail
                .valid_designated
                .as_ref()
                .and_then(|v| v.counterexample.as_ref())
                .expect("counterexample at u = 1/2");
            assert_eq!(
                ce.realization.assignments.get("u").map(String::as_str),
                Some("1/2")
            );
        }

        // 2u^2 - 3u + 1 = (2u - 1)(u - 1) = 0: u = 1 passes u - c = 0 (c = 1), u = 1/2 fails.
        let eq_quad = PolyExpr::sum(
            PolyExpr::diff(
                PolyExpr::prod(PolyExpr::int(2), PolyExpr::pow(PolyExpr::param("u"), 2)),
                PolyExpr::prod(PolyExpr::int(3), PolyExpr::param("u")),
            ),
            PolyExpr::int(1),
        );
        for pt_dom in [PointDomain::RationalPoints, PointDomain::AlgebraicClosure] {
            let obs_task = CheckedObservationTask::validate(ObservationTaskSpec {
                name: "c2_obs_quad".into(),
                family: c2_z_domain_rational_root_family(good_eq_c.clone(), eq_quad.clone()),
                point_domain: pt_dom,
                base_value: vec![z_lit(0)],
                observations: vec![CandidateObservationDecl {
                    id: "e_u".into(),
                    components: vec![NamedPoly::new("u_obs", PolyExpr::param("u"))],
                    cost: None,
                    origin: origin("orig-e"),
                }],
                law_readout: None,
                provenance: prov("orig-obs", MathClause::G142G5),
            })
            .expect("obs task validates");
            let out = solve_observation_task(&obs_task);
            assert_eq!(out.verdict, Verdict::Established);
            let obs = out.observations().cloned().unwrap();
            assert!(obs.sufficient);
            assert_eq!(obs.distinguishing_pair_count, 1);
            assert_eq!(obs.minimal_sufficient_sets[0].observations, vec!["e_u"]);
        }
    }

    #[test]
    fn c3_universal_ring_point_domain_fails_closed_everywhere() {
        let fam_fp = FamilySpec {
            name: "c3_fp".into(),
            coeff_domain: CoeffDomain::Fp(5u32.into()),
            realizations: RealizationFamilySpec {
                name: "u_fp".into(),
                u_vars: vec!["u".into()],
                b_vars: vec!["b".into()],
                reading_q: vec![fp_expr(0, 5)],
                space: RealizationSpace::PolynomialScheme {
                    equations: vec![NamedPoly::new(
                        "frobenius",
                        PolyExpr::diff(
                            PolyExpr::pow(PolyExpr::param("u"), 5),
                            PolyExpr::param("u"),
                        ),
                    )],
                    invertibles: vec![],
                    is_raw_candidate: false,
                    origin: origin("orig-u"),
                },
            },
            candidates: CandidateFamilySpec {
                name: "c_fp".into(),
                c_vars: vec!["c".into()],
                pi: vec![fp_expr(0, 5)],
                space: CandidateSpace::FiniteMembers(vec![CandidateMember {
                    id: "c0".into(),
                    assignments: BTreeMap::from([("c".into(), CoordValue::Observed(fp_lit(0, 5)))]),
                    origin: origin("orig-c0"),
                }]),
            },
            goodness: GoodnessSpec::Direct {
                equations: vec![NamedPoly::new("ok", PolyExpr::param("c"))],
                invertibles: vec![],
                preservation: None,
                raw_sequence: None,
            },
            reading_comparison: None,
            provenance: prov("orig-fam", MathClause::G140E5),
        };

        let checked_fp = CheckedFamilySpec::validate(fam_fp.clone()).expect("family validates");
        let enum_err = enumerate_realizations_for_base(
            &checked_fp,
            &[fp_lit(0, 5)],
            &PointDomain::UniversalRing,
            64,
        )
        .expect_err("enumerate must fail closed for UniversalRing");
        assert!(matches!(
            enum_err,
            SilenceReason::UniversalRingOutOfScope { .. }
        ));

        let rob_fp = CheckedRobustnessTask::validate(RobustnessTaskSpec {
            name: "c3_rob_fp".into(),
            family: fam_fp.clone(),
            point_domain: PointDomain::UniversalRing,
            base_value: vec![fp_lit(0, 5)],
            designated_candidate: None,
            check_universal_ring: true,
            fine_base_value: None,
            provenance: prov("orig-task", MathClause::G140E5),
        })
        .expect("robustness task validates");
        let rob_out = solve_robustness_task(&rob_fp);
        assert!(matches!(
            rob_out.verdict,
            Verdict::Undetermined(SilenceReason::UniversalRingOutOfScope { .. })
        ));

        let obs_fp = CheckedObservationTask::validate(ObservationTaskSpec {
            name: "c3_obs_fp".into(),
            family: fam_fp,
            point_domain: PointDomain::UniversalRing,
            base_value: vec![fp_lit(0, 5)],
            observations: vec![CandidateObservationDecl {
                id: "e0".into(),
                components: vec![NamedPoly::new("u_obs", PolyExpr::param("u"))],
                cost: None,
                origin: origin("orig-e0"),
            }],
            law_readout: None,
            provenance: prov("orig-obs", MathClause::G142G5),
        })
        .expect("observation task validates");
        let obs_out = solve_observation_task(&obs_fp);
        assert!(matches!(
            obs_out.verdict,
            Verdict::Undetermined(SilenceReason::UniversalRingOutOfScope { .. })
        ));

        // Also verify Q-domain UniversalRing fails closed in robustness.
        let mut fam_q =
            c1_empty_candidate_family(CandidateSpace::FiniteMembers(vec![CandidateMember {
                id: "c0".into(),
                assignments: BTreeMap::from([("c".into(), CoordValue::Observed(q_lit(0)))]),
                origin: origin("orig-c0"),
            }]));
        fam_q.realizations.space = RealizationSpace::PolynomialScheme {
            equations: vec![NamedPoly::new(
                "double_root",
                PolyExpr::pow(PolyExpr::diff(PolyExpr::param("u"), q_expr(1)), 2),
            )],
            invertibles: vec![],
            is_raw_candidate: false,
            origin: origin("orig-u"),
        };
        let rob_q = CheckedRobustnessTask::validate(RobustnessTaskSpec {
            name: "c3_rob_q".into(),
            family: fam_q,
            point_domain: PointDomain::UniversalRing,
            base_value: vec![q_lit(0)],
            designated_candidate: None,
            check_universal_ring: true,
            fine_base_value: None,
            provenance: prov("orig-task", MathClause::G140E5),
        })
        .expect("q task validates");
        let rob_q_out = solve_robustness_task(&rob_q);
        assert!(matches!(
            rob_q_out.verdict,
            Verdict::Undetermined(SilenceReason::UniversalRingOutOfScope { .. })
        ));
    }

    fn nc1_z_quotient_preservation_source(
        witness_param: Option<&str>,
    ) -> PreservationGoodnessSource {
        let orig = origin("orig-pres");
        let mut after_laws = vec![StateLaw {
            name: "rep_quot".into(),
            kind: LawKind::Representation,
            polynomial: PolyExpr::diff(PolyExpr::state("x"), PolyExpr::int(1)),
            provenance: None,
        }];
        let mut params = vec![ParamDecl {
            name: "delta".into(),
            coeff_domain: CoeffDomain::Z,
            provenance: None,
        }];
        let mut param_bindings = BTreeMap::from([("delta".into(), PolyExpr::param("u"))]);
        if let Some(w_var) = witness_param {
            params.push(ParamDecl {
                name: w_var.into(),
                coeff_domain: CoeffDomain::Z,
                provenance: None,
            });
            param_bindings.insert(w_var.into(), PolyExpr::param(w_var));
            after_laws[0].polynomial = PolyExpr::prod(PolyExpr::param(w_var), PolyExpr::state("x"));
        }

        let mk_pres = |name: &str, laws: Vec<StateLaw>| Presentation {
            name: name.into(),
            coeff_domain: CoeffDomain::Z,
            sorts: vec![SortDecl {
                name: "D".into(),
                rank: 1,
                coeff_domain: CoeffDomain::Z,
                provenance: Some(orig.clone()),
            }],
            phases: vec![PhaseDecl {
                name: "S".into(),
                coords: vec![CoordDecl::symbolic("x", "D")],
                state_laws: laws,
                provenance: None,
            }],
            operations: vec![OperationDecl {
                name: "step".into(),
                source_phase: "S".into(),
                target_phase: "S".into(),
                args: vec![],
                domain_laws: vec![],
                updates: BTreeMap::from([("x".into(), PolyExpr::state("x"))]),
                provenance: None,
            }],
            observations: vec![],
            provenance: prov("orig-pres", MathClause::G140P3P5),
        };

        let before = mk_pres("BeforeZ", vec![]);
        let after = mk_pres("AfterZ", after_laws);
        let pair = ComparisonPair {
            before,
            after,
            state_comparisons: vec![StateComparison {
                after_phase: "S".into(),
                before_phase: "S".into(),
                map: BTreeMap::from([("x".into(), PolyExpr::state("x"))]),
                provenance: None,
            }],
            word_translation: WordTranslation {
                entries: vec![TranslatedWord {
                    after_operation: "step".into(),
                    steps: vec![TranslatedStep {
                        before_operation: "step".into(),
                        arg_exprs: vec![],
                    }],
                    provenance: None,
                }],
            },
        };

        let change_spec = ChangeSpec {
            name: "ChgZ".into(),
            coeff_domain: CoeffDomain::Z,
            parameters: params,
            fixed: vec![
                FixedTarget::StateComparisonExpr {
                    after_phase: "S".into(),
                },
                FixedTarget::WordTranslationOp {
                    operation: "step".into(),
                },
            ],
            editable: vec![EditableTarget::OperationExpr {
                presentation: "AfterZ".into(),
                operation: "step".into(),
            }],
            provenance: prov("orig-chg", MathClause::G140E1E2),
        };

        PreservationGoodnessSource {
            pair,
            change_spec,
            param_bindings,
        }
    }

    #[test]
    fn nc1_z_rational_quotient_preservation_fails_closed() {
        for is_existential in [false, true] {
            let goodness = if is_existential {
                GoodnessSpec::Existential {
                    witness_vars: vec!["w".into()],
                    equations: vec![],
                    invertibles: vec![],
                    preservation: Some(nc1_z_quotient_preservation_source(Some("w"))),
                }
            } else {
                GoodnessSpec::Direct {
                    equations: vec![],
                    invertibles: vec![],
                    preservation: Some(nc1_z_quotient_preservation_source(None)),
                    raw_sequence: None,
                }
            };

            let fam = FamilySpec {
                name: "nc1_z_quot".into(),
                coeff_domain: CoeffDomain::Z,
                realizations: RealizationFamilySpec {
                    name: "r_z".into(),
                    u_vars: vec!["u".into()],
                    b_vars: vec!["b".into()],
                    reading_q: vec![PolyExpr::int(0)],
                    space: RealizationSpace::FiniteMembers(vec![RealizationMember {
                        id: "u0".into(),
                        assignments: BTreeMap::from([("u".into(), CoordValue::Observed(z_lit(0)))]),
                        is_raw_candidate: false,
                        presentation: None,
                        origin: origin("orig-u0"),
                    }]),
                },
                candidates: CandidateFamilySpec {
                    name: "c_z".into(),
                    c_vars: vec!["c".into()],
                    pi: vec![PolyExpr::int(0)],
                    space: CandidateSpace::FiniteMembers(vec![CandidateMember {
                        id: "c0".into(),
                        assignments: BTreeMap::from([("c".into(), CoordValue::Observed(z_lit(0)))]),
                        origin: origin("orig-c0"),
                    }]),
                },
                goodness,
                reading_comparison: None,
                provenance: prov("orig-fam", MathClause::G140E4),
            };

            let task = CheckedRobustnessTask::validate(RobustnessTaskSpec {
                name: if is_existential {
                    "nc1_existential"
                } else {
                    "nc1_direct"
                }
                .into(),
                family: fam,
                point_domain: PointDomain::RationalPoints,
                base_value: vec![z_lit(0)],
                designated_candidate: Some(CandidateSelector::ById("c0".into())),
                check_universal_ring: false,
                fine_base_value: None,
                provenance: prov("orig-task", MathClause::G140E4),
            })
            .expect("task validates");
            let out = solve_robustness_task(&task);
            assert!(
                matches!(
                    out.verdict,
                    Verdict::Undetermined(SilenceReason::QuotientIdealOutOfScope { .. })
                ),
                "existential={is_existential} got {:?}",
                out.verdict
            );
        }
    }

    #[test]
    fn nc2_rational_existential_unconstrained_invertible_witness_established() {
        let fam = FamilySpec {
            name: "nc2_unconstrained_inv".into(),
            coeff_domain: CoeffDomain::Q,
            realizations: RealizationFamilySpec {
                name: "r_q".into(),
                u_vars: vec!["u".into()],
                b_vars: vec!["b".into()],
                reading_q: vec![q_expr(0)],
                space: RealizationSpace::FiniteMembers(vec![RealizationMember {
                    id: "u0".into(),
                    assignments: BTreeMap::from([("u".into(), CoordValue::Observed(q_lit(1)))]),
                    is_raw_candidate: false,
                    presentation: None,
                    origin: origin("orig-u0"),
                }]),
            },
            candidates: CandidateFamilySpec {
                name: "c_q".into(),
                c_vars: vec!["c".into()],
                pi: vec![q_expr(0)],
                space: CandidateSpace::FiniteMembers(vec![CandidateMember {
                    id: "c0".into(),
                    assignments: BTreeMap::from([("c".into(), CoordValue::Observed(q_lit(1)))]),
                    origin: origin("orig-c0"),
                }]),
            },
            goodness: GoodnessSpec::Existential {
                witness_vars: vec!["w".into()],
                equations: vec![],
                invertibles: vec![NamedPoly::new("w_nz", PolyExpr::param("w"))],
                preservation: None,
            },
            reading_comparison: None,
            provenance: prov("orig-fam", MathClause::G140E4),
        };

        let task = CheckedRobustnessTask::validate(RobustnessTaskSpec {
            name: "nc2_task".into(),
            family: fam,
            point_domain: PointDomain::RationalPoints,
            base_value: vec![q_lit(0)],
            designated_candidate: Some(CandidateSelector::ById("c0".into())),
            check_universal_ring: false,
            fine_base_value: None,
            provenance: prov("orig-task", MathClause::G140E4),
        })
        .expect("task validates");
        let out = solve_robustness_task(&task);
        assert_eq!(out.verdict, Verdict::Established);
        let vd = out
            .robustness()
            .as_ref()
            .unwrap()
            .valid_designated
            .as_ref()
            .unwrap();
        assert!(vd.satisfied);
        let rc = vd
            .supporting_witnesses
            .first()
            .expect("supporting witness present")
            .restored_completion
            .as_ref()
            .unwrap();
        assert!(rc.reeval.matched);
        assert_ne!(
            rc.witness_assignments.get("w").map(String::as_str),
            Some("0")
        );
    }

    #[test]
    fn nc3_chevalley_irrational_universal_silence_and_multi_stratum_mixed() {
        // Part A (NC3(2)): irrational candidate scheme c^2 - 2 = 0 with check_universal_ring: true
        // and designated_candidate: None -> universal_ring_contrast fails closed (UniversalRingOutOfScope).
        let mut fam_a = c1_empty_candidate_family(CandidateSpace::PolynomialScheme {
            equations: vec![NamedPoly::new(
                "c_irrat",
                PolyExpr::diff(PolyExpr::pow(PolyExpr::param("c"), 2), q_expr(2)),
            )],
            invertibles: vec![],
            origin: origin("orig-cs-a"),
        });
        fam_a.candidates.pi = vec![q_expr(0)];
        fam_a.goodness = GoodnessSpec::Direct {
            equations: vec![NamedPoly::new("ok", q_expr(0))],
            invertibles: vec![],
            preservation: None,
            raw_sequence: None,
        };
        let task_a = CheckedChevalleyTask::validate(ChevalleyTaskSpec {
            name: "nc3_part_a_irrat_universal".into(),
            family: fam_a,
            point_domain: PointDomain::AlgebraicClosure,
            base_value: Some(vec![q_lit(0)]),
            designated_candidate: None,
            rational_fiber_probes: vec![],
            check_global_regular_section: false,
            check_universal_ring: true,
            provenance: prov("orig-chev-a", MathClause::G141D7),
        })
        .expect("part A task validates");

        let out_a = solve_chevalley_task(&task_a);
        let chev_a = out_a.chevalley().expect("part A chevalley detail");
        let ur_a = chev_a
            .universal_ring_contrast
            .as_ref()
            .expect("universal_ring_contrast must be Some for irrational candidate scheme");
        assert!(!ur_a.evaluated);
        assert_eq!(ur_a.stable, None);
        assert!(matches!(
            ur_a.silence_reason,
            Some(SilenceReason::UniversalRingOutOfScope { .. })
        ));

        // Part B (NC3(1)): multi-stratum `mixed` where D(c - 1) holds only irrational c^2 - 2 = 0
        // while V(c - 1) holds rational c = 1 with passing u = 1 and failing u = 0.
        let fam_b = FamilySpec {
            name: "nc3_part_b_multi_stratum".into(),
            coeff_domain: CoeffDomain::Q,
            realizations: RealizationFamilySpec {
                name: "u_two_pts".into(),
                u_vars: vec!["u".into()],
                b_vars: vec!["b".into()],
                reading_q: vec![q_expr(0)],
                space: RealizationSpace::PolynomialScheme {
                    equations: vec![NamedPoly::new(
                        "u_or_branch",
                        PolyExpr::prod(
                            PolyExpr::param("u"),
                            PolyExpr::diff(PolyExpr::param("u"), q_expr(1)),
                        ),
                    )],
                    invertibles: vec![],
                    is_raw_candidate: false,
                    origin: origin("orig-us-b"),
                },
            },
            candidates: CandidateFamilySpec {
                name: "c_split".into(),
                c_vars: vec!["c".into()],
                pi: vec![q_expr(0)],
                space: CandidateSpace::PolynomialScheme {
                    equations: vec![NamedPoly::new(
                        "c_branch",
                        PolyExpr::prod(
                            PolyExpr::diff(PolyExpr::pow(PolyExpr::param("c"), 2), q_expr(2)),
                            PolyExpr::diff(PolyExpr::param("c"), q_expr(1)),
                        ),
                    )],
                    invertibles: vec![],
                    origin: origin("orig-cs-b"),
                },
            },
            goodness: GoodnessSpec::Direct {
                equations: vec![NamedPoly::new(
                    "ok_mixed",
                    PolyExpr::prod(
                        PolyExpr::param("u"),
                        PolyExpr::diff(PolyExpr::param("c"), q_expr(1)),
                    ),
                )],
                invertibles: vec![NamedPoly::new(
                    "ok_inv",
                    PolyExpr::sum(
                        PolyExpr::diff(PolyExpr::param("c"), q_expr(1)),
                        PolyExpr::param("u"),
                    ),
                )],
                preservation: None,
                raw_sequence: None,
            },
            reading_comparison: None,
            provenance: prov("orig-fam-b", MathClause::G141D7),
        };

        let task_b = CheckedChevalleyTask::validate(ChevalleyTaskSpec {
            name: "nc3_part_b_mixed".into(),
            family: fam_b,
            point_domain: PointDomain::AlgebraicClosure,
            base_value: Some(vec![q_lit(0)]),
            designated_candidate: None,
            rational_fiber_probes: vec![],
            check_global_regular_section: false,
            check_universal_ring: false,
            provenance: prov("orig-chev-b", MathClause::G141D7),
        })
        .expect("part B task validates");

        let out_b = solve_chevalley_task(&task_b);
        let chev_b = out_b.chevalley().expect("part B chevalley detail");
        assert!(!chev_b.mixed.is_empty);
        assert!(
            chev_b.mixed.strata.len() >= 2,
            "expected >= 2 strata in mixed, got {:?}",
            chev_b.mixed.strata
        );
        assert!(chev_b.mixed_witness_pair.is_some());
    }

    #[test]
    fn nc4_empty_fiber_checks_reading_commutativity_and_vacuous_fine_fiber() {
        // NC4(1): Empty U_b with non-commutative reading_comparison must fail closed with ApplicabilityConditionNotMet.
        let non_comm_fam = FamilySpec {
            name: "nc4_non_comm".into(),
            coeff_domain: CoeffDomain::Q,
            realizations: RealizationFamilySpec {
                name: "u_empty".into(),
                u_vars: vec!["u".into()],
                b_vars: vec!["b".into()],
                reading_q: vec![PolyExpr::param("u")],
                space: RealizationSpace::PolynomialScheme {
                    equations: vec![
                        NamedPoly::new("e1", PolyExpr::diff(PolyExpr::param("u"), q_expr(1))),
                        NamedPoly::new("e2", PolyExpr::diff(PolyExpr::param("u"), q_expr(2))),
                    ],
                    invertibles: vec![],
                    is_raw_candidate: false,
                    origin: origin("orig-u"),
                },
            },
            candidates: CandidateFamilySpec {
                name: "c_one".into(),
                c_vars: vec!["c".into()],
                pi: vec![PolyExpr::param("c")],
                space: CandidateSpace::FiniteMembers(vec![CandidateMember {
                    id: "c1".into(),
                    assignments: BTreeMap::from([("c".into(), CoordValue::Observed(q_lit(1)))]),
                    origin: origin("orig-c1"),
                }]),
            },
            goodness: GoodnessSpec::Direct {
                equations: vec![NamedPoly::new("ok", q_expr(0))],
                invertibles: vec![],
                preservation: None,
                raw_sequence: None,
            },
            reading_comparison: Some(ReadingComparisonSpec {
                name: "bad_rc".into(),
                fine_b_vars: vec!["bf".into()],
                fine_q: vec![PolyExpr::sum(PolyExpr::param("u"), q_expr(1))],
                coarsen_r: vec![PolyExpr::param("bf")], // r(fine_q(u)) = u + 1 != q(u) = u
                provenance: prov("orig-rc", MathClause::G140E5Dot1),
            }),
            provenance: prov("orig-fam", MathClause::G140E5Dot1),
        };
        let task1 = CheckedRobustnessTask::validate(RobustnessTaskSpec {
            name: "nc4_non_comm_empty_u".into(),
            family: non_comm_fam,
            point_domain: PointDomain::RationalPoints,
            base_value: vec![q_lit(1)],
            designated_candidate: None,
            check_universal_ring: false,
            fine_base_value: Some(vec![q_lit(2)]),
            provenance: prov("orig-task", MathClause::G140E5Dot1),
        })
        .expect("task1 validates");
        let out1 = solve_robustness_task(&task1);
        assert!(matches!(
            &out1.verdict,
            Verdict::Undetermined(SilenceReason::ApplicabilityConditionNotMet { condition, .. })
                if condition == "reading_comparison_commutes"
        ));

        // NC4(2): coarse_robust == true with empty fine sub-fiber U_{b'} and non-empty C_b preserves implication.
        let vac_fine_fam = FamilySpec {
            name: "nc4_vac_fine".into(),
            coeff_domain: CoeffDomain::Q,
            realizations: RealizationFamilySpec {
                name: "u_single".into(),
                u_vars: vec!["u".into()],
                b_vars: vec!["b".into()],
                reading_q: vec![q_expr(0)],
                space: RealizationSpace::FiniteMembers(vec![RealizationMember {
                    id: "u0".into(),
                    assignments: BTreeMap::from([("u".into(), CoordValue::Observed(q_lit(0)))]),
                    is_raw_candidate: false,
                    presentation: None,
                    origin: origin("orig-u0"),
                }]),
            },
            candidates: CandidateFamilySpec {
                name: "c_single".into(),
                c_vars: vec!["c".into()],
                pi: vec![q_expr(0)],
                space: CandidateSpace::FiniteMembers(vec![CandidateMember {
                    id: "c0".into(),
                    assignments: BTreeMap::from([("c".into(), CoordValue::Observed(q_lit(0)))]),
                    origin: origin("orig-c0"),
                }]),
            },
            goodness: GoodnessSpec::Direct {
                equations: vec![NamedPoly::new(
                    "ok",
                    PolyExpr::diff(PolyExpr::param("u"), PolyExpr::param("c")),
                )],
                invertibles: vec![],
                preservation: None,
                raw_sequence: None,
            },
            reading_comparison: Some(ReadingComparisonSpec {
                name: "fine_rc".into(),
                fine_b_vars: vec!["bf".into()],
                fine_q: vec![PolyExpr::param("u")],
                coarsen_r: vec![q_expr(0)],
                provenance: prov("orig-rc", MathClause::G142G4),
            }),
            provenance: prov("orig-fam", MathClause::G142G4),
        };
        let task2 = CheckedRobustnessTask::validate(RobustnessTaskSpec {
            name: "nc4_vac_fine_task".into(),
            family: vac_fine_fam,
            point_domain: PointDomain::RationalPoints,
            base_value: vec![q_lit(0)],
            designated_candidate: Some(CandidateSelector::ById("c0".into())),
            check_universal_ring: false,
            fine_base_value: Some(vec![q_lit(1)]), // fine fiber U_{bf=1} is empty while U_{b=0} = {u=0}
            provenance: prov("orig-task", MathClause::G142G4),
        })
        .expect("task2 validates");
        let out2 = solve_robustness_task(&task2);
        assert_eq!(out2.verdict, Verdict::Established);
        let rc_res = out2
            .robustness()
            .as_ref()
            .unwrap()
            .reading_comparison
            .as_ref()
            .expect("reading comparison present");
        assert!(rc_res.commutativity_verified);
        assert!(rc_res.coarse_robust);
        assert!(rc_res.fine_robust);
        assert!(rc_res.coarse_implies_fine_preserved);
    }
}

mod chevalley_regions_internal {

    use crate::ir::change::{NamedPoly, PointDomain};
    use crate::ir::family::{
        CandidateFamilySpec, CandidateMember, CandidateSpace, FamilySpec, GoodnessSpec,
        RealizationFamilySpec, RealizationSpace,
    };
    use crate::ir::presentation::CoordValue;
    use crate::ir::provenance::{OriginKind, Provenance, SourceRef};
    use crate::ir::result::Verdict;
    use crate::ir::robustness::{CandidateSelector, CheckedChevalleyTask, ChevalleyTaskSpec};
    use crate::ir::term::{CoeffDomain, PolyExpr, ScalarLit};
    use crate::solver::solve_chevalley_task;
    use std::collections::BTreeMap;

    fn src(id: &str, kind: OriginKind) -> SourceRef {
        SourceRef::new(id, kind)
    }

    fn q(n: i64) -> ScalarLit {
        ScalarLit::rat(n, 1).expect("integer rational")
    }

    #[test]
    fn chevalley_four_regions_disjoint_and_exhaustive_with_all_four_populated() {
        // U has (u) and C has (c) with base reading q = c = 0 (Wait: take B empty so U varies independently, or u_vars = [u], c_vars = [c]):
        // To realize all 4 Chevalley regions simultaneously on a single family:
        // U constrained by c: let reading_q = [u * 0] ? Better: fiber relation via q(u) = c? Wait!
        // If q(u) = u * c - c? Look! Take U with unconstrained u in A^1, q(u) = (c_match) with:
        //   q(u) = (u) ... if pi(c) = c, then at each c: u = c (never empty).
        // Instead, realize 4 candidate classes via polynomial goodness & realization equations?
        // Wait: realizations U is a subspace of A^1(u) BEFORE intersecting with q(u) = pi(c)!
        // Wait: if q(u) = u^2 and pi(c) = c:
        //   Wait, over algebraic closure u^2 = c is non-empty for every c.
        // How can U_c be EMPTY over algebraic closure for some c?
        // When q(u) = u * 0 = 0 and pi(c) = c:
        //   For c != 0: q(u) = pi(c) gives 0 = c -> EMPTY realization fiber U_c!!
        //   Wait: at c = 0 only one candidate exists. How can BOTH c = 0..3 give 4 regions?
        // Easy!! Take B = [b], q(u) = u*(u - 1)*(u - 2), no wait: pi(c) = c * (c - 1) * (c - 2):
        // Even simpler: let q(u) = c? No, q only uses u! Take b = [b1, b2] or single q(u) = u * 0 + ... wait:
        // For FiniteMembers U = {0, 1, 2}: q(u) = u*(u-1)*(u-2) maps ALL of U to 0! Or take FiniteMembers C:
        // At c_empty = 9: pi(c_empty) = 9, while q(u) in {0, 1} (for FiniteMembers U = {u=0, u=1} with q(u) = u)!
        // WAIT: if C = {c_pass: 0, c_fail: 1, c_mixed: 2, c_empty: 9} with pi(c):
        //   Even with polynomial goodness:
        //   Take q(u) = u*(u - 1) ?? Wait: then q(0)=0, q(1)=0. Still need pi(c_empty) != 0!
        //   Wait: if U = {u=0, u=1, u=2}? If base_value = None, Chevalley pulls back along q(u) = pi(c)!
        //   Look how clean this is:
        //   Take U = A^1(u), C = FiniteMembers {c=0, c=1, c=2, c=3}, reading q(u) = 0? No: if q(u) = u, then U_c = {c} has only 1 u!
        //   Take q(u) = u^2 * (u - 1)^2? Wait: if q(u) = 0 for all U? Then for any c with pi(c) = 0, U_c = U, and for pi(c) = 1, U_c = empty!
        //   YES!! Look at that:
        //   Take U = {u in {0, 1}}, C = {c in {0, 1, 2, 3}}:
        //     reading_q = [u*(u-1)] = [0, 0] for both u=0 and u=1!
        //     pi(c) = [ (c - 0)*(c - 1)*(c - 2) ]  -> zero iff c in {0, 1, 2}, nonzero (= 6) at c = 3!
        //     So:
        //       - For c in {0, 1, 2}: U_c = {u=0, u=1} (two points!)
        //       - For c = 3: U_c = EMPTY -> c = 3 lies in `empty_realizations`!
        //     Now choose goodness equation on (u, c) = c*(c - 2*u) + (c - 1)*(c - 2) * ... wait:
        //       At c = 0: always pass -> goodness = 0 when c=0!
        //       At c = 1: always fail -> goodness != 0 for BOTH u=0, u=1!
        //       At c = 2: mixed -> passes u=0, fails u=1!
        //     Polynomial: E_ok(u, c):  c * ( (c - 2)*u + (c - 1) ) = 0?
        //       Check:
        //       - c = 0: 0 * (...) = 0 -> passes u=0 AND u=1! -> `robust_all_pass` = {0}
        //       - c = 1: 1 * ((-1)*u + 0) = -u -> wait: at u=0 gives 0! Need nonzero for u=0 and u=1!
        //         Take: c * (u*(c - 2) + (c - 1)*(c - 2) ... wait: at c=1, want nonzero for BOTH u=0 and u=1: just make it independent of u when c=1!
        //         Formula: `c * ((c - 1) * u + (c - 2))`:
        //         - c = 0: 0 = 0 (always passes!) -> `robust_all_pass`!
        //         - c = 1: 1 * (0*u - 1) = -1 != 0 for BOTH u=0 and u=1 -> `all_fail`!
        //         - c = 2: 2 * (1*u + 0) = 2*u -> at u=0 gives 0 (pass!), at u=1 gives 2 (fail!) -> `mixed`!
        //         - c = 3: U_3 is empty because pi(3) = 6 != 0 = q(u) -> `empty_realizations`!
        let u = PolyExpr::param("u");
        let c = PolyExpr::param("c");
        let fam = FamilySpec {
            name: "FourClasses".to_owned(),
            coeff_domain: CoeffDomain::Q,
            realizations: RealizationFamilySpec {
                name: "U".to_owned(),
                u_vars: vec!["u".to_owned()],
                b_vars: vec!["b".to_owned()],
                reading_q: vec![PolyExpr::prod(
                    u.clone(),
                    PolyExpr::diff(u.clone(), PolyExpr::rat(1, 1).unwrap()),
                )],
                space: RealizationSpace::FiniteMembers(vec![
                    crate::ir::family::RealizationMember {
                        id: "u0".to_owned(),
                        assignments: BTreeMap::from([("u".to_owned(), CoordValue::Observed(q(0)))]),
                        is_raw_candidate: false,
                        presentation: None,
                        origin: src("u0", OriginKind::StaticAnalysis),
                    },
                    crate::ir::family::RealizationMember {
                        id: "u1".to_owned(),
                        assignments: BTreeMap::from([("u".to_owned(), CoordValue::Observed(q(1)))]),
                        is_raw_candidate: false,
                        presentation: None,
                        origin: src("u1", OriginKind::StaticAnalysis),
                    },
                ]),
            },
            candidates: CandidateFamilySpec {
                name: "C".to_owned(),
                c_vars: vec!["c".to_owned()],
                pi: vec![PolyExpr::prod(
                    PolyExpr::prod(
                        c.clone(),
                        PolyExpr::diff(c.clone(), PolyExpr::rat(1, 1).unwrap()),
                    ),
                    PolyExpr::diff(c.clone(), PolyExpr::rat(2, 1).unwrap()),
                )],
                space: CandidateSpace::FiniteMembers(vec![
                    CandidateMember {
                        id: "c_pass".to_owned(),
                        assignments: BTreeMap::from([("c".to_owned(), CoordValue::Observed(q(0)))]),
                        origin: src("c0", OriginKind::HumanAdopted),
                    },
                    CandidateMember {
                        id: "c_fail".to_owned(),
                        assignments: BTreeMap::from([("c".to_owned(), CoordValue::Observed(q(1)))]),
                        origin: src("c1", OriginKind::HumanAdopted),
                    },
                    CandidateMember {
                        id: "c_mixed".to_owned(),
                        assignments: BTreeMap::from([("c".to_owned(), CoordValue::Observed(q(2)))]),
                        origin: src("c2", OriginKind::HumanAdopted),
                    },
                    CandidateMember {
                        id: "c_empty".to_owned(),
                        assignments: BTreeMap::from([("c".to_owned(), CoordValue::Observed(q(3)))]),
                        origin: src("c3", OriginKind::HumanAdopted),
                    },
                ]),
            },
            goodness: GoodnessSpec::Direct {
                equations: vec![NamedPoly::new(
                    "partition_eq",
                    PolyExpr::prod(
                        c.clone(),
                        PolyExpr::sum(
                            PolyExpr::prod(
                                PolyExpr::diff(c.clone(), PolyExpr::rat(1, 1).unwrap()),
                                u,
                            ),
                            PolyExpr::diff(c, PolyExpr::rat(2, 1).unwrap()),
                        ),
                    ),
                )],
                invertibles: vec![],
                preservation: None,
                raw_sequence: None,
            },
            reading_comparison: None,
            provenance: Provenance::default(),
        };

        let task_pass = CheckedChevalleyTask::validate(ChevalleyTaskSpec {
            name: "four_regions".to_owned(),
            family: fam.clone(),
            point_domain: PointDomain::AlgebraicClosure,
            base_value: None,
            designated_candidate: Some(CandidateSelector::ById("c_pass".to_owned())),
            rational_fiber_probes: vec![],
            check_global_regular_section: false,
            check_universal_ring: false,
            provenance: Provenance::default(),
        })
        .unwrap();
        let out = solve_chevalley_task(&task_pass);
        assert_eq!(out.verdict, Verdict::Established);
        let det = out.chevalley().expect("chevalley detail");
        assert_eq!(
            det.designated_candidate_class.as_deref(),
            Some("robust_all_pass")
        );
        assert!(!det.robust_all_pass.is_empty);
        assert!(!det.all_fail.is_empty);
        assert!(!det.mixed.is_empty);
        assert!(!det.empty_realizations.is_empty);

        // Mixed witness pair populated automatically from `mixed`
        let mw = det.mixed_witness_pair.as_ref().expect("mixed witness");
        assert!(mw.pass_witness.passed);
        assert!(!mw.fail_witness.passed);

        // Verify designated_candidate_class identifies each of the other 3 regions accurately & disjointly.
        for (cid, expected) in [
            ("c_fail", "all_fail"),
            ("c_mixed", "mixed"),
            ("c_empty", "empty_realizations"),
        ] {
            let t = CheckedChevalleyTask::validate(ChevalleyTaskSpec {
                name: format!("check_{cid}"),
                family: fam.clone(),
                point_domain: PointDomain::AlgebraicClosure,
                base_value: None,
                designated_candidate: Some(CandidateSelector::ById(cid.to_owned())),
                rational_fiber_probes: vec![],
                check_global_regular_section: false,
                check_universal_ring: false,
                provenance: Provenance::default(),
            })
            .unwrap();
            let o = solve_chevalley_task(&t);
            assert_eq!(o.verdict, Verdict::Refuted);
            assert_eq!(
                o.chevalley()
                    .cloned()
                    .unwrap()
                    .designated_candidate_class
                    .as_deref(),
                Some(expected)
            );
        }

        // Algebraic property assertion: constructible sets from `build_family_constructible_sets`
        // form a pairwise-disjoint full partition of C (tested on continuous polynomial scheme too).
        let raw_fam = FamilySpec {
            candidates: CandidateFamilySpec {
                name: "C".to_owned(),
                c_vars: vec!["c".to_owned()],
                pi: vec![PolyExpr::param("c")],
                space: CandidateSpace::PolynomialScheme {
                    equations: vec![],
                    invertibles: vec![],
                    origin: src("c-scheme", OriginKind::StaticAnalysis),
                },
            },
            realizations: RealizationFamilySpec {
                name: "U".to_owned(),
                u_vars: vec!["u".to_owned()],
                b_vars: vec!["b".to_owned()],
                reading_q: vec![PolyExpr::rat(0, 1).unwrap()],
                space: RealizationSpace::PolynomialScheme {
                    equations: vec![],
                    invertibles: vec![],
                    is_raw_candidate: false,
                    origin: src("u-scheme", OriginKind::StaticAnalysis),
                },
            },
            ..fam
        };
        let checked = crate::ir::family::CheckedFamilySpec::validate(raw_fam).unwrap();
        let sets =
            crate::solver::chevalley::build_family_constructible_sets(&checked, None).unwrap();
        let r = &sets.robust_all_pass;
        let f = &sets.all_fail;
        let m = &sets.mixed;
        let e = &sets.empty_realizations;
        assert!(r.intersect(f).unwrap().is_empty());
        assert!(r.intersect(m).unwrap().is_empty());
        assert!(r.intersect(e).unwrap().is_empty());
        assert!(f.intersect(m).unwrap().is_empty());
        assert!(f.intersect(e).unwrap().is_empty());
        assert!(m.intersect(e).unwrap().is_empty());
        let cov = r.union(f).unwrap().union(m).unwrap().union(e).unwrap();
        assert!(sets.c_space.difference(&cov).unwrap().is_empty());
        assert!(cov.difference(&sets.c_space).unwrap().is_empty());
    }
}

mod diagram_unit_z_internal {
    #![allow(dead_code)]
    use crate::ir::change::{ChangeSpec, EvalCondition, NamedPoly, ParamDecl, PointDomain};
    use crate::ir::diagram::{CheckedDiagramTask, DiagramEdge, DiagramSpec, DiagramVertex};
    use crate::ir::morphism::{MorphismDirection, StateMorphism};
    use crate::ir::presentation::{
        CoordDecl, ObservationDecl, OperationDecl, PhaseDecl, Presentation, SortDecl,
        StateComparison, TranslatedStep, TranslatedWord, WordTranslation,
    };
    use crate::ir::provenance::{MathClause, OriginKind, Provenance, SourceRef};
    use crate::ir::result::{SilenceReason, Verdict};
    use crate::ir::term::{CoeffDomain, PolyExpr, ScalarLit};
    use crate::solver::solve_diagram_task;
    use std::collections::BTreeMap;

    fn orig(id: &str) -> SourceRef {
        SourceRef::new(id, OriginKind::HumanAdopted).with_location(
            "diagram-test",
            "diag.law",
            Some((1, 20)),
        )
    }

    fn clit(d: &CoeffDomain, n: i64) -> PolyExpr {
        match d {
            CoeffDomain::Z => PolyExpr::int(n),
            CoeffDomain::Q => PolyExpr::rat(n, 1).expect("rat"),
            CoeffDomain::Fp(m) => {
                PolyExpr::Const(ScalarLit::fp(num_bigint::BigInt::from(n), m.clone()).expect("fp"))
            }
        }
    }

    fn ledger_base(name: &str, domain: CoeffDomain) -> Presentation {
        Presentation {
            name: name.into(),
            coeff_domain: domain.clone(),
            sorts: vec![SortDecl {
                name: "D".into(),
                rank: 1,
                coeff_domain: domain,
                provenance: Some(orig("sort-d")),
            }],
            phases: vec![PhaseDecl {
                name: "S".into(),
                coords: vec![CoordDecl::symbolic("x", "D")],
                state_laws: vec![],
                provenance: None,
            }],
            operations: vec![OperationDecl {
                name: "apply".into(),
                source_phase: "S".into(),
                target_phase: "S".into(),
                args: vec![("u".into(), "D".into())],
                domain_laws: vec![],
                updates: BTreeMap::from([("x".into(), PolyExpr::state("x") + PolyExpr::arg("u"))]),
                provenance: None,
            }],
            observations: vec![ObservationDecl {
                name: "read".into(),
                phase: "S".into(),
                components: vec![PolyExpr::state("x")],
                provenance: None,
            }],
            provenance: Provenance::new(vec![orig("base")], vec![MathClause::G140F1]),
        }
    }

    fn weighted_branch(name: &str, domain: CoeffDomain, k: PolyExpr) -> Presentation {
        let one = clit(&domain, 1);
        Presentation {
            name: name.into(),
            coeff_domain: domain.clone(),
            sorts: vec![SortDecl {
                name: "D".into(),
                rank: 1,
                coeff_domain: domain,
                provenance: Some(orig("sort-d")),
            }],
            phases: vec![PhaseDecl {
                name: "S".into(),
                coords: vec![CoordDecl::symbolic("b", "D"), CoordDecl::symbolic("c", "D")],
                state_laws: vec![],
                provenance: None,
            }],
            operations: vec![OperationDecl {
                name: "apply".into(),
                source_phase: "S".into(),
                target_phase: "S".into(),
                args: vec![("u".into(), "D".into())],
                domain_laws: vec![],
                updates: BTreeMap::from([
                    (
                        "b".into(),
                        PolyExpr::state("b") + k.clone() * PolyExpr::arg("u"),
                    ),
                    (
                        "c".into(),
                        PolyExpr::state("c") + (one - k) * PolyExpr::arg("u"),
                    ),
                ]),
                provenance: None,
            }],
            observations: vec![ObservationDecl {
                name: "read".into(),
                phase: "S".into(),
                components: vec![PolyExpr::state("b") + PolyExpr::state("c")],
                provenance: None,
            }],
            provenance: Provenance::new(vec![orig(name)], vec![MathClause::G140F1]),
        }
    }

    fn sum_to_x_morphism(src: &str, tgt: &str) -> StateMorphism {
        StateMorphism {
            source: src.into(),
            target: tgt.into(),
            state_comparisons: vec![StateComparison {
                after_phase: "S".into(),
                before_phase: "S".into(),
                map: BTreeMap::from([("x".into(), PolyExpr::state("b") + PolyExpr::state("c"))]),
                provenance: None,
            }],
            word_translation: WordTranslation {
                entries: vec![TranslatedWord {
                    after_operation: "apply".into(),
                    steps: vec![TranslatedStep {
                        before_operation: "apply".into(),
                        arg_exprs: vec![PolyExpr::arg("u")],
                    }],
                    provenance: None,
                }],
            },
            provenance: None,
        }
    }

    fn id_bc_morphism(src: &str, tgt: &str) -> StateMorphism {
        StateMorphism {
            source: src.into(),
            target: tgt.into(),
            state_comparisons: vec![StateComparison {
                after_phase: "S".into(),
                before_phase: "S".into(),
                map: BTreeMap::from([
                    ("b".into(), PolyExpr::state("b")),
                    ("c".into(), PolyExpr::state("c")),
                ]),
                provenance: None,
            }],
            word_translation: WordTranslation {
                entries: vec![TranslatedWord {
                    after_operation: "apply".into(),
                    steps: vec![TranslatedStep {
                        before_operation: "apply".into(),
                        arg_exprs: vec![PolyExpr::arg("u")],
                    }],
                    provenance: None,
                }],
            },
            provenance: None,
        }
    }

    #[test]
    fn diagram_review_regressions_m03_m01_m02() {
        use crate::algebra::VarOrder;
        use crate::solver::common_solve::try_decide_unit_z_quotients;
        use crate::solver::preservation::PreservationObligation;

        let q = CoeffDomain::Q;
        let eval_contradiction_spec = DiagramSpec {
            name: "m03_eval_eq_contradiction".into(),
            direction: MorphismDirection::StateMap,
            vertices: vec![
                DiagramVertex {
                    name: "B".into(),
                    presentation: weighted_branch("B", q.clone(), PolyExpr::param("k")),
                    is_fixed: false,
                    provenance: None,
                },
                DiagramVertex {
                    name: "A".into(),
                    presentation: ledger_base("A", q.clone()),
                    is_fixed: true,
                    provenance: None,
                },
            ],
            edges: vec![DiagramEdge {
                name: "e".into(),
                source: "B".into(),
                target: "A".into(),
                morphism: sum_to_x_morphism("B", "A"),
                is_fixed: false,
                provenance: None,
            }],
            relations: vec![],
            change_spec: ChangeSpec {
                name: "H".into(),
                coeff_domain: q.clone(),
                parameters: vec![ParamDecl {
                    name: "k".into(),
                    coeff_domain: q.clone(),
                    provenance: None,
                }],
                fixed: vec![],
                editable: vec![],
                provenance: Provenance::new(vec![orig("h")], vec![MathClause::G141D5]),
            },
            eval_condition: Some(EvalCondition {
                name: "ev1".into(),
                evaluations: vec![],
                equations: vec![NamedPoly {
                    name: "k1".into(),
                    expr: PolyExpr::param("k") - clit(&q, 1),
                    provenance: None,
                }],
                invertibles: vec![],
                point_domain: PointDomain::AlgebraicClosure,
                provenance: Provenance::new(vec![orig("ev1")], vec![MathClause::G141D5]),
            }),
            edge_eval_conditions: BTreeMap::from([(
                "e".into(),
                EvalCondition {
                    name: "ev2".into(),
                    evaluations: vec![],
                    equations: vec![NamedPoly {
                        name: "k2".into(),
                        expr: PolyExpr::param("k") - clit(&q, 2),
                        provenance: None,
                    }],
                    invertibles: vec![],
                    point_domain: PointDomain::AlgebraicClosure,
                    provenance: Provenance::new(vec![orig("ev2")], vec![MathClause::G141D5]),
                },
            )]),
            provenance: Provenance::new(vec![orig("m03a")], vec![MathClause::G141D5]),
        };
        let out_m03a =
            solve_diagram_task(&CheckedDiagramTask::validate(eval_contradiction_spec).unwrap());
        assert_eq!(out_m03a.verdict, Verdict::Refuted);
        assert!(out_m03a.empty_witness.is_some());
        assert!(!out_m03a.residual_ideal.is_empty());

        let inv_contradiction_spec = DiagramSpec {
            name: "m03_inv_contradiction".into(),
            direction: MorphismDirection::StateMap,
            vertices: vec![
                DiagramVertex {
                    name: "B".into(),
                    presentation: weighted_branch("B", q.clone(), PolyExpr::param("k")),
                    is_fixed: false,
                    provenance: None,
                },
                DiagramVertex {
                    name: "A".into(),
                    presentation: weighted_branch("A", q.clone(), clit(&q, 1)),
                    is_fixed: true,
                    provenance: None,
                },
            ],
            edges: vec![DiagramEdge {
                name: "e".into(),
                source: "B".into(),
                target: "A".into(),
                morphism: id_bc_morphism("B", "A"),
                is_fixed: false,
                provenance: None,
            }],
            relations: vec![],
            change_spec: ChangeSpec {
                name: "H".into(),
                coeff_domain: q.clone(),
                parameters: vec![ParamDecl {
                    name: "k".into(),
                    coeff_domain: q.clone(),
                    provenance: None,
                }],
                fixed: vec![],
                editable: vec![],
                provenance: Provenance::new(vec![orig("h")], vec![MathClause::G141D5]),
            },
            eval_condition: Some(EvalCondition {
                name: "ev_inv".into(),
                evaluations: vec![],
                equations: vec![],
                invertibles: vec![NamedPoly {
                    name: "k_minus_1_nz".into(),
                    expr: PolyExpr::param("k") - clit(&q, 1),
                    provenance: None,
                }],
                point_domain: PointDomain::AlgebraicClosure,
                provenance: Provenance::new(vec![orig("ev_inv")], vec![MathClause::G141D5]),
            }),
            edge_eval_conditions: BTreeMap::new(),
            provenance: Provenance::new(vec![orig("m03b")], vec![MathClause::G141D5]),
        };
        let out_m03b =
            solve_diagram_task(&CheckedDiagramTask::validate(inv_contradiction_spec).unwrap());
        assert_eq!(out_m03b.verdict, Verdict::Refuted);
        assert!(out_m03b.empty_witness.is_some());
        assert!(!out_m03b.residual_ideal.is_empty());

        let nl_inv_spec = DiagramSpec {
            name: "m01_affine_eq_nonlinear_inv".into(),
            direction: MorphismDirection::StateMap,
            vertices: vec![
                DiagramVertex {
                    name: "B".into(),
                    presentation: weighted_branch("B", q.clone(), PolyExpr::param("k")),
                    is_fixed: false,
                    provenance: None,
                },
                DiagramVertex {
                    name: "A".into(),
                    presentation: ledger_base("A", q.clone()),
                    is_fixed: true,
                    provenance: None,
                },
            ],
            edges: vec![DiagramEdge {
                name: "e".into(),
                source: "B".into(),
                target: "A".into(),
                morphism: sum_to_x_morphism("B", "A"),
                is_fixed: false,
                provenance: None,
            }],
            relations: vec![],
            change_spec: ChangeSpec {
                name: "H".into(),
                coeff_domain: q.clone(),
                parameters: vec![ParamDecl {
                    name: "k".into(),
                    coeff_domain: q.clone(),
                    provenance: None,
                }],
                fixed: vec![],
                editable: vec![],
                provenance: Provenance::new(vec![orig("h")], vec![MathClause::G141D4]),
            },
            eval_condition: Some(EvalCondition {
                name: "rat_nl_inv".into(),
                evaluations: vec![],
                equations: vec![NamedPoly {
                    name: "pick2".into(),
                    expr: PolyExpr::param("k") - clit(&q, 2),
                    provenance: None,
                }],
                invertibles: vec![NamedPoly {
                    name: "k2_minus_1".into(),
                    expr: PolyExpr::pow(PolyExpr::param("k"), 2) - clit(&q, 1),
                    provenance: None,
                }],
                point_domain: PointDomain::RationalPoints,
                provenance: Provenance::new(vec![orig("rat_nl_inv")], vec![MathClause::G141D4]),
            }),
            edge_eval_conditions: BTreeMap::new(),
            provenance: Provenance::new(vec![orig("m01")], vec![MathClause::G141D4]),
        };
        let out_nl_inv = solve_diagram_task(&CheckedDiagramTask::validate(nl_inv_spec).unwrap());
        assert_eq!(out_nl_inv.verdict, Verdict::Established);
        assert_eq!(
            out_nl_inv
                .diagram()
                .cloned()
                .unwrap()
                .restored_diagram
                .unwrap()
                .parameter_assignments
                .get("k")
                .map(String::as_str),
            Some("2")
        );

        let empty_order = VarOrder::new(vec![]).unwrap();
        let bad_q_extra = PolyExpr::rat(1, 2).unwrap();
        let ob = PreservationObligation {
            state_vars: vec!["x".into()],
            arg_vars: vec![],
            source_laws: vec![PolyExpr::state("x")],
            target: PolyExpr::state("x"),
        };
        let mut checks = Vec::new();
        let err =
            try_decide_unit_z_quotients(&[ob], &[bad_q_extra], &[], &empty_order, &mut checks);
        assert!(matches!(
            err,
            Err(SilenceReason::ApplicabilityConditionNotMet { .. })
        ));
    }
}

mod error_mapping_internal {
    use crate::ir::result::SilenceReason;
    #[test]
    fn ch19_multisource_hitting_set_error_preserves_resource_limit_exceeded() {
        use crate::algebra::poly::AlgebraError;
        use crate::solver::multisource::map_hitting_set_algebra_error;

        let res = map_hitting_set_algebra_error(AlgebraError::ResourceLimitExceeded {
            limit_name: "max_poly_terms".to_owned(),
            limit: 8,
            observed: 9,
            detail: "term limit exceeded".to_owned(),
        });
        assert!(matches!(
            res,
            SilenceReason::ResourceLimitExceeded {
                ref limit_name,
                limit: 8,
                observed: 9,
                ..
            } if limit_name == "max_poly_terms"
        ));
    }

    #[test]
    fn ch17_occurrence_algebra_error_preserves_resource_limit_exceeded() {
        use crate::algebra::poly::AlgebraError;
        use crate::solver::occurrence::map_algebra_error_to_silence;

        let res = map_algebra_error_to_silence(AlgebraError::ResourceLimitExceeded {
            limit_name: "max_congruence_steps".to_owned(),
            limit: 4,
            observed: 5,
            detail: "steps limit exceeded".to_owned(),
        });
        assert!(matches!(
            res,
            SilenceReason::ResourceLimitExceeded {
                ref limit_name,
                limit: 4,
                observed: 5,
                ..
            } if limit_name == "max_congruence_steps"
        ));
    }
}
