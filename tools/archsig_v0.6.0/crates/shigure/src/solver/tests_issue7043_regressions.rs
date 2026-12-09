//! Issue #7043 回帰テスト:
//! 1. 協調中断時の `SilenceReason::cancelled` 統一
//! 2. 巨大べき乗評価・大ビット数 `Fp(p)` 素数性検査の `max_bigint_bits` / `Control` 保護
//! 3. 0 解バックトラック・直積展開・陰的ヒット集合累積予算の上限保護
//! 4. `snf_inv` の `max_bigint_bits` 超過理由が `modular_domain_tor` 等で保存されること

use super::coord_completions::enumerate_coord_completions_with_limit;
use super::open_repair_replace::extract_affine_linear;
use super::partial_completions::{cartesian_args, enumerate_completions_for_records};
use super::preservation::is_stratum_covered_by_union;
use crate::algebra::QuotientStratum;
use crate::algebra::ariadne::{AriadneMergeNode, AriadneTreeResult};
use crate::algebra::ariadne_dual::compute_dual_minimal_scopes;
use crate::algebra::artin::FiniteAlgebra;
use crate::algebra::constructible::{ConstructibleSet, LocallyClosedStratum};
use crate::algebra::constructible_image::project_stratum_image;
use crate::algebra::linear::{
    smith_normal_form_z_with_inverses_and_limits, solve_fp_enumeration_with_limit_name,
};
use crate::algebra::fp_solve::solve_fp_algebraic;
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
use archsig_common::control::{Control, Signal};
use num_bigint::{BigInt, BigUint};
use std::collections::BTreeMap;
use std::sync::{Arc, atomic::AtomicI32};

fn cancelled_control(sig_num: i32) -> Control {
    Control::from_signal_flag(Arc::new(AtomicI32::new(sig_num)), 2, 15)
}

fn assert_cancelled_reason(reason: &crate::ir::result::SilenceReason, expected_cond: &str) {
    match reason {
        crate::ir::result::SilenceReason::ApplicabilityConditionNotMet { condition, .. } => {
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
        let err_eval = p_big.eval_at(&[Rat::from_int(BigInt::from(2))]).unwrap_err();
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
        let lin_one = extract_affine_linear(
            &e_one,
            &vars,
            0,
            &CoeffDomain::Q,
            &Rat::zero(),
            &limits,
        )
        .unwrap()
        .unwrap();
        assert_eq!(lin_one.constant, Rat::one());

        let e_huge = PolyExpr::pow(PolyExpr::Const(ScalarLit::Z(BigInt::from(2))), 100_000_000);
        let err_rep = extract_affine_linear(
            &e_huge,
            &vars,
            0,
            &CoeffDomain::Q,
            &Rat::zero(),
            &limits,
        )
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
        let e_val_cancel = validate_coeff_domain(&CoeffDomain::Fp(BigUint::from(17u32)), "test")
            .unwrap_err();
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
            records: vec![
                PartialRecordSpec {
                    id: "r1".into(),
                    kind: PartialRecordKind::SlotAssignment {
                        slot: "s3".into(),
                        value: "c".into(), // 不一致値のため葉で棄却されるが内部探索ステップは増える
                    },
                },
            ],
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
                domain_values: vec![ScalarLit::Z(BigInt::from(1)), ScalarLit::Z(BigInt::from(2))],
            },
            RevisionCoordSpec {
                id: "x1".into(),
                domain_values: vec![ScalarLit::Z(BigInt::from(1)), ScalarLit::Z(BigInt::from(2))],
            },
            RevisionCoordSpec {
                id: "x2".into(),
                domain_values: vec![ScalarLit::Z(BigInt::from(1)), ScalarLit::Z(BigInt::from(2))],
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
