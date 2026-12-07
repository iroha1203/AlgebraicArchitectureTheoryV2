//! AAT 第20章後半（§20.9–20.11: 例 20.20 / 例 20.23 / 命題 20.26 / 例 20.27）単体テスト。

use crate::algebra::scalar::Rat;
use crate::ir::provenance::{OriginKind, Provenance, SourceRef};
use crate::ir::result::{SilenceReason, Verdict};
use crate::ir::term::{CoeffDomain, ScalarLit};
use crate::ir::visibility::VisibilitySupportKind;
use crate::ir::visibility::{
    CheckedVisibilityTask, VisibilityAffineCandidateKind, VisibilityAffineCandidateSpec,
    VisibilityAffinePatchSpec, VisibilityAffineSharedSpec, VisibilityAffineSpec,
    VisibilitySupportSpec, VisibilityTableCandidateKind, VisibilityTableCandidateSpec,
    VisibilityTablePatchSpec, VisibilityTableRowSpec, VisibilityTableSpec, VisibilityTaskSpec,
    validate_visibility_task,
};
use crate::limits::{ShigureLimits, with_active_limits};
use crate::solver::solve_visibility_task;
use num_bigint::{BigInt, BigUint};
use std::collections::BTreeMap;

fn sample_prov() -> Provenance {
    Provenance::new(
        vec![SourceRef::new("src", OriginKind::StaticAnalysis)],
        vec![],
    )
}

fn z(n: i64) -> ScalarLit {
    ScalarLit::Z(BigInt::from(n))
}

fn q(n: i64) -> ScalarLit {
    ScalarLit::Q {
        num: BigInt::from(n),
        den: BigInt::from(1),
    }
}

fn fp(n: u64, p: u64) -> ScalarLit {
    ScalarLit::Fp {
        value: BigUint::from(n),
        modulus: BigUint::from(p),
    }
}

fn wrap_affine(domain: CoeffDomain, af: VisibilityAffineSpec) -> CheckedVisibilityTask {
    validate_visibility_task(VisibilityTaskSpec {
        name: "T".to_owned(),
        coeff_domain: domain,
        provenance: sample_prov(),
        nonlinear_out_of_scope: false,
        unobserved_slots: Vec::new(),
        finite_table: None,
        affine: Some(af),
    })
    .expect("valid task")
}

#[test]
fn example_20_20_orbit_dependence_and_z_real_image_vs_ambient() {
    // 1. r(x, y) = x, e(x, y) = y on full plane -> refuted with counterexample
    let full = wrap_affine(
        CoeffDomain::Q,
        VisibilityAffineSpec {
            coords: vec!["x".into(), "y".into()],
            patches: vec![VisibilityAffinePatchSpec {
                id: "P".into(),
                coords: vec!["x".into(), "y".into()],
                base_point: vec![q(0), q(0)],
                direction_matrix: vec![vec![q(1), q(0)], vec![q(0), q(1)]],
                eval_matrix: vec![vec![q(0), q(1)]],
                eval_offset: vec![q(0)],
                pub_matrix: vec![vec![q(1), q(0)]],
            }],
            supports: vec![],
            shared_readouts: vec![],
            candidates: vec![],
        },
    );
    let r1 = solve_visibility_task(&full);
    assert_eq!(r1.verdict, Verdict::Refuted);
    let d1 = r1.visibility().cloned().unwrap();
    assert!(!d1.initial_locally_visible);
    assert!(
        d1.patches[0]
            .visibility_counterexample
            .as_ref()
            .is_some_and(|c| c.verified)
    );

    // 2. r(x, y) = x, e(x, y) = y on diagonal x = y -> established with factorization
    let diag = wrap_affine(
        CoeffDomain::Q,
        VisibilityAffineSpec {
            coords: vec!["x".into(), "y".into()],
            patches: vec![VisibilityAffinePatchSpec {
                id: "P".into(),
                coords: vec!["x".into(), "y".into()],
                base_point: vec![q(0), q(0)],
                direction_matrix: vec![vec![q(1)], vec![q(1)]],
                eval_matrix: vec![vec![q(0), q(1)]],
                eval_offset: vec![q(0)],
                pub_matrix: vec![vec![q(1), q(0)]],
            }],
            supports: vec![],
            shared_readouts: vec![],
            candidates: vec![],
        },
    );
    let r2 = solve_visibility_task(&diag);
    assert_eq!(r2.verdict, Verdict::Established);
    let d2 = r2.visibility().cloned().unwrap();
    assert!(d2.initial_locally_visible);
    assert!(
        d2.patches[0]
            .image_factorization
            .as_ref()
            .is_some_and(|f| f.verified)
    );

    // 3. Z: r(t) = 2t, e(t) = t -> locally_visible = true on 2Z, ambient_z_extension_exists = Some(false)
    let z_non_ext = wrap_affine(
        CoeffDomain::Z,
        VisibilityAffineSpec {
            coords: vec!["t".into()],
            patches: vec![VisibilityAffinePatchSpec {
                id: "P".into(),
                coords: vec!["t".into()],
                base_point: vec![z(0)],
                direction_matrix: vec![vec![z(1)]],
                eval_matrix: vec![vec![z(1)]],
                eval_offset: vec![z(0)],
                pub_matrix: vec![vec![z(2)]],
            }],
            supports: vec![],
            shared_readouts: vec![],
            candidates: vec![],
        },
    );
    let r3 = solve_visibility_task(&z_non_ext);
    assert_eq!(r3.verdict, Verdict::Established);
    let p3 = &r3.visibility().cloned().unwrap().patches[0];
    assert!(p3.locally_visible);
    assert_eq!(p3.ambient_z_extension_exists, Some(false));
    assert!(
        p3.image_factorization
            .as_ref()
            .unwrap()
            .ambient_linear
            .is_none()
    );

    // 4. Z: r(t) = 2t, e(t) = 4t -> ambient_z_extension_exists = Some(true), M = [[2]]
    let z_ext = wrap_affine(
        CoeffDomain::Z,
        VisibilityAffineSpec {
            coords: vec!["t".into()],
            patches: vec![VisibilityAffinePatchSpec {
                id: "P".into(),
                coords: vec!["t".into()],
                base_point: vec![z(0)],
                direction_matrix: vec![vec![z(1)]],
                eval_matrix: vec![vec![z(4)]],
                eval_offset: vec![z(0)],
                pub_matrix: vec![vec![z(2)]],
            }],
            supports: vec![],
            shared_readouts: vec![],
            candidates: vec![],
        },
    );
    let r4 = solve_visibility_task(&z_ext);
    assert_eq!(r4.verdict, Verdict::Established);
    let p4 = &r4.visibility().cloned().unwrap().patches[0];
    assert_eq!(p4.ambient_z_extension_exists, Some(true));
    assert_eq!(
        p4.image_factorization.as_ref().unwrap().ambient_linear,
        Some(vec![vec!["2".into()]])
    );
}

#[test]
fn example_20_23_across_fp_and_z_and_empty_fi_prop_20_26() {
    // F_5 版 Ex 20.23
    let ex23_fp = wrap_affine(
        CoeffDomain::Fp(BigUint::from(5u32)),
        VisibilityAffineSpec {
            coords: vec!["x".into(), "y".into()],
            patches: vec![
                VisibilityAffinePatchSpec {
                    id: "P1".into(),
                    coords: vec!["x".into(), "y".into()],
                    base_point: vec![fp(0, 5), fp(0, 5)],
                    direction_matrix: vec![vec![fp(1, 5), fp(0, 5)], vec![fp(0, 5), fp(1, 5)]],
                    eval_matrix: vec![vec![fp(1, 5), fp(1, 5)]],
                    eval_offset: vec![fp(0, 5)],
                    pub_matrix: vec![],
                },
                VisibilityAffinePatchSpec {
                    id: "P2".into(),
                    coords: vec!["x".into(), "y".into()],
                    base_point: vec![fp(0, 5), fp(0, 5)],
                    direction_matrix: vec![vec![fp(1, 5), fp(0, 5)], vec![fp(0, 5), fp(1, 5)]],
                    eval_matrix: vec![vec![fp(1, 5), fp(1, 5)]],
                    eval_offset: vec![fp(0, 5)],
                    pub_matrix: vec![],
                },
            ],
            supports: vec![],
            shared_readouts: vec![VisibilityAffineSharedSpec {
                id: "sum".into(),
                p1: "P1".into(),
                p2: "P2".into(),
                on_coords: vec!["x".into(), "y".into()],
                matrix: vec![vec![fp(1, 5), fp(1, 5)]],
            }],
            candidates: vec![
                VisibilityAffineCandidateSpec {
                    id: "cand_x".into(),
                    cost: Some(Rat::from_int(3)),
                    origin: sample_prov(),
                    kind: VisibilityAffineCandidateKind::Shared {
                        p1: "P1".into(),
                        p2: "P2".into(),
                        on_coords: vec!["x".into()],
                        matrix: vec![vec![fp(1, 5)]],
                    },
                },
                VisibilityAffineCandidateSpec {
                    id: "cand_y".into(),
                    cost: Some(Rat::from_int(1)),
                    origin: sample_prov(),
                    kind: VisibilityAffineCandidateKind::Shared {
                        p1: "P1".into(),
                        p2: "P2".into(),
                        on_coords: vec!["y".into()],
                        matrix: vec![vec![fp(1, 5)]],
                    },
                },
            ],
        },
    );
    let out_fp = solve_visibility_task(&ex23_fp);
    assert_eq!(out_fp.verdict, Verdict::Established);
    let v_fp = out_fp.visibility().cloned().unwrap();
    assert!(!v_fp.initial_shared_faithful);
    assert!(v_fp.false_match_counterexample.unwrap().verified);
    assert_eq!(
        v_fp.minimal_completions,
        vec![vec!["cand_x".to_owned()], vec!["cand_y".to_owned()]]
    );
    assert_eq!(v_fp.min_cost_completions[0].candidates, vec!["cand_y"]);

    // Z 版 Prop 20.26: P2 の局所解 F_2 が空 (2*t = 1 in Z) -> 大域解不要で shared_faithful = true
    let empty_f2_z = wrap_affine(
        CoeffDomain::Z,
        VisibilityAffineSpec {
            coords: vec!["x".into()],
            patches: vec![
                VisibilityAffinePatchSpec {
                    id: "P1".into(),
                    coords: vec!["x".into()],
                    base_point: vec![z(0)],
                    direction_matrix: vec![vec![z(1)]],
                    eval_matrix: vec![vec![z(1)]],
                    eval_offset: vec![z(0)],
                    pub_matrix: vec![vec![z(1)]],
                },
                VisibilityAffinePatchSpec {
                    id: "P2".into(),
                    coords: vec!["x".into()],
                    base_point: vec![z(0)],
                    direction_matrix: vec![vec![z(1)]],
                    eval_matrix: vec![vec![z(2)]],
                    eval_offset: vec![z(1)],
                    pub_matrix: vec![vec![z(2)]],
                },
            ],
            supports: vec![],
            shared_readouts: vec![],
            candidates: vec![],
        },
    );
    let out_z = solve_visibility_task(&empty_f2_z);
    assert_eq!(out_z.verdict, Verdict::Established);
    let v_z = out_z.visibility().cloned().unwrap();
    assert!(v_z.initial_shared_faithful);
    assert_eq!(v_z.empty_local_solution_patches, vec!["P2".to_owned()]);
}

#[test]
fn finite_table_three_way_collision_shared_completion_and_example_20_27() {
    // 1 パッチ内で同一 pub 値 "0" の 3 行が互いに異なる eval ("A", "B", "C") を持ち、
    // c1 が r1/r2 のみ分け、c2 が r2/r3 のみ分ける -> 全対 hyperedge により {c1, c2} が必須。
    let three_way = validate_visibility_task(VisibilityTaskSpec {
        name: "ThreeWay".into(),
        coeff_domain: CoeffDomain::Q,
        provenance: sample_prov(),
        nonlinear_out_of_scope: false,
        unobserved_slots: vec![],
        finite_table: Some(VisibilityTableSpec {
            coords: vec!["x".into()],
            patches: vec![VisibilityTablePatchSpec {
                id: "P1".into(),
                coords: vec!["x".into()],
                rows: vec![
                    VisibilityTableRowSpec {
                        id: "r1".into(),
                        values: vec!["1".into()],
                        eval: vec!["A".into()],
                        ok: true,
                        pub_vals: vec!["0".into()],
                    },
                    VisibilityTableRowSpec {
                        id: "r2".into(),
                        values: vec!["2".into()],
                        eval: vec!["B".into()],
                        ok: true,
                        pub_vals: vec!["0".into()],
                    },
                    VisibilityTableRowSpec {
                        id: "r3".into(),
                        values: vec!["3".into()],
                        eval: vec!["C".into()],
                        ok: true,
                        pub_vals: vec!["0".into()],
                    },
                ],
            }],
            supports: vec![VisibilitySupportSpec {
                kind: VisibilitySupportKind::LawSupport,
                id: "L1".into(),
                support: vec!["x".into()],
                patch: "P1".into(),
            }],
            shared_readouts: vec![],
            candidates: vec![
                VisibilityTableCandidateSpec {
                    id: "c1".into(),
                    cost: Some(Rat::from_int(1)),
                    origin: sample_prov(),
                    kind: VisibilityTableCandidateKind::Local {
                        patch: "P1".into(),
                        map: BTreeMap::from([
                            ("r1".into(), vec!["1".into()]),
                            ("r2".into(), vec!["0".into()]),
                            ("r3".into(), vec!["0".into()]),
                        ]),
                    },
                },
                VisibilityTableCandidateSpec {
                    id: "c2".into(),
                    cost: Some(Rat::from_int(2)),
                    origin: sample_prov(),
                    kind: VisibilityTableCandidateKind::Local {
                        patch: "P1".into(),
                        map: BTreeMap::from([
                            ("r1".into(), vec!["0".into()]),
                            ("r2".into(), vec!["0".into()]),
                            ("r3".into(), vec!["1".into()]),
                        ]),
                    },
                },
            ],
        }),
        affine: None,
    })
    .unwrap();
    let out3 = solve_visibility_task(&three_way);
    assert_eq!(out3.verdict, Verdict::Established);
    let d3 = out3.visibility().cloned().unwrap();
    assert_eq!(
        d3.minimal_completions,
        vec![vec!["c1".to_owned(), "c2".to_owned()]]
    );
    assert!(d3.reevaluation.matched);

    // Ex 20.27: 候補でも分けられない解消不能反例
    let impossible = validate_visibility_task(VisibilityTaskSpec {
        name: "Ex27".into(),
        coeff_domain: CoeffDomain::Q,
        provenance: sample_prov(),
        nonlinear_out_of_scope: false,
        unobserved_slots: vec![],
        finite_table: Some(VisibilityTableSpec {
            coords: vec!["x".into()],
            patches: vec![VisibilityTablePatchSpec {
                id: "P1".into(),
                coords: vec!["x".into()],
                rows: vec![
                    VisibilityTableRowSpec {
                        id: "r1".into(),
                        values: vec!["1".into()],
                        eval: vec!["A".into()],
                        ok: true,
                        pub_vals: vec!["0".into()],
                    },
                    VisibilityTableRowSpec {
                        id: "r2".into(),
                        values: vec!["2".into()],
                        eval: vec!["B".into()],
                        ok: true,
                        pub_vals: vec!["0".into()],
                    },
                ],
            }],
            supports: vec![],
            shared_readouts: vec![],
            candidates: vec![VisibilityTableCandidateSpec {
                id: "useless".into(),
                cost: None,
                origin: sample_prov(),
                kind: VisibilityTableCandidateKind::Local {
                    patch: "P1".into(),
                    map: BTreeMap::from([
                        ("r1".into(), vec!["same".into()]),
                        ("r2".into(), vec!["same".into()]),
                    ]),
                },
            }],
        }),
        affine: None,
    })
    .unwrap();
    let out_imp = solve_visibility_task(&impossible);
    assert_eq!(out_imp.verdict, Verdict::Refuted);
    let d_imp = out_imp.visibility().cloned().unwrap();
    assert!(!d_imp.completion_exists);
    assert!(d_imp.unresolved_counterexample.is_some());

    // 上限超過で Undetermined (ResourceLimitExceeded)
    let row_cap = ShigureLimits {
        max_visibility_table_rows: 1,
        ..ShigureLimits::default()
    };
    let over = with_active_limits(&row_cap, || solve_visibility_task(&impossible));
    assert!(matches!(
        over.verdict,
        Verdict::Undetermined(SilenceReason::ResourceLimitExceeded { ref limit_name, .. })
            if limit_name == "max_visibility_table_rows"
    ));

    // P1-2: 採用された補完候補の Origin が Provenance.origins へ統合される
    let cand_origin = SourceRef::new("ai_prop", OriginKind::LlmCandidate);
    let cand_task = validate_visibility_task(VisibilityTaskSpec {
        name: "CandOrigin".into(),
        coeff_domain: CoeffDomain::Q,
        provenance: sample_prov(),
        unobserved_slots: vec![],
        nonlinear_out_of_scope: false,
        finite_table: Some(VisibilityTableSpec {
            coords: vec!["x".into()],
            patches: vec![VisibilityTablePatchSpec {
                id: "P1".into(),
                coords: vec!["x".into()],
                rows: vec![
                    VisibilityTableRowSpec {
                        id: "r1".into(),
                        values: vec!["1".into()],
                        eval: vec!["A".into()],
                        ok: true,
                        pub_vals: vec!["0".into()],
                    },
                    VisibilityTableRowSpec {
                        id: "r2".into(),
                        values: vec!["2".into()],
                        eval: vec!["B".into()],
                        ok: true,
                        pub_vals: vec!["0".into()],
                    },
                ],
            }],
            supports: vec![],
            shared_readouts: vec![],
            candidates: vec![VisibilityTableCandidateSpec {
                id: "c_ai".into(),
                cost: Some(Rat::from_int(1)),
                origin: Provenance::new(vec![cand_origin.clone()], vec![]),
                kind: VisibilityTableCandidateKind::Local {
                    patch: "P1".into(),
                    map: BTreeMap::from([
                        ("r1".into(), vec!["1".into()]),
                        ("r2".into(), vec!["2".into()]),
                    ]),
                },
            }],
        }),
        affine: None,
    })
    .unwrap();
    let cand_out = solve_visibility_task(&cand_task);
    assert_eq!(cand_out.verdict, Verdict::Established);
    assert!(cand_out.provenance.origins.contains(&cand_origin));
}
