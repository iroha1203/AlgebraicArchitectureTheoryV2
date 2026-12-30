//! 開放修復制約 `open_repair` 計算核の単体テスト。

use archsig_shigure::ShigureLimits;
use archsig_shigure::ir::open_repair::{
    AmbientExtensionSpec, ClosedImpossibilitySpec, InternalReplaceSpec, InternalSideSpec,
    OpenRepairEdgeRole, OpenRepairEdgeSpec, OpenRepairFaceSpec, OpenRepairLawSpec,
    OpenRepairScopeSpec, OpenRepairTaskSpec, StrictIsoWitnessSpec, SubdivisionWitnessSpec,
    validate_open_repair_task,
};
use archsig_shigure::ir::provenance::{MathClause, OriginKind, Provenance, SourceRef};
use archsig_shigure::ir::result::{SilenceReason, Verdict};
use archsig_shigure::ir::term::{CoeffDomain, PolyExpr, ScalarLit};
use archsig_shigure::limits::with_active_limits;
use archsig_shigure::solver::solve_open_repair_task;
use num_bigint::BigUint;
use std::collections::BTreeMap;

fn test_provenance(path: &str) -> Provenance {
    Provenance::new(
        vec![SourceRef::new("o1", OriginKind::StaticAnalysis).with_location("s1", path, None)],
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

fn const_for(domain: &CoeffDomain, n: i64) -> PolyExpr {
    PolyExpr::Const(lit_for(domain, n))
}

fn build_thm1124_task(
    domain: CoeffDomain,
) -> archsig_shigure::ir::open_repair::CheckedOpenRepairTask {
    let zero = vec![lit_for(&domain, 0)];
    let two = vec![lit_for(&domain, 2)];
    validate_open_repair_task(OpenRepairTaskSpec {
        name: "Thm1124".to_owned(),
        coeff_domain: domain.clone(),
        provenance: test_provenance("src/mod_c.rs"),
        closed_impossibility: Some(ClosedImpossibilitySpec {
            kernel_dim: 1,
            vertices: vec!["u".into(), "v".into(), "w".into()],
            fixed_vertices: vec!["u".into()],
            permission_inclusion: true,
            edges: vec![
                OpenRepairEdgeSpec {
                    name: "e1".into(),
                    src: "u".into(),
                    dst: "v".into(),
                    role: OpenRepairEdgeRole::Fixed,
                    allowed_local: Some(false),
                    allowed_ambient: Some(false),
                    transport: None,
                },
                OpenRepairEdgeSpec {
                    name: "e2".into(),
                    src: "v".into(),
                    dst: "w".into(),
                    role: OpenRepairEdgeRole::Candidate,
                    allowed_local: Some(false),
                    allowed_ambient: Some(false),
                    transport: None,
                },
                OpenRepairEdgeSpec {
                    name: "e3".into(),
                    src: "u".into(),
                    dst: "w".into(),
                    role: OpenRepairEdgeRole::Candidate,
                    allowed_local: Some(true),
                    allowed_ambient: Some(true),
                    transport: None,
                },
            ],
            faces: vec![
                OpenRepairFaceSpec {
                    name: "f1".into(),
                    lhs_path: vec!["e1".into(), "e2".into()],
                    rhs_path: vec!["e3".into()],
                    fixed: false,
                    defect: zero.clone(),
                },
                OpenRepairFaceSpec {
                    name: "f2".into(),
                    lhs_path: vec!["e1".into(), "e2".into()],
                    rhs_path: vec!["e3".into()],
                    fixed: false,
                    defect: two,
                },
            ],
            ambient_extension: Some(AmbientExtensionSpec {
                extra_vertices: vec!["ext_z".into()],
                extra_fixed_vertices: vec!["ext_z".into()],
                extra_edges: vec![OpenRepairEdgeSpec {
                    name: "e_ext".into(),
                    src: "w".into(),
                    dst: "ext_z".into(),
                    role: OpenRepairEdgeRole::Candidate,
                    allowed_local: None,
                    allowed_ambient: Some(true),
                    transport: None,
                }],
                extra_faces: vec![OpenRepairFaceSpec {
                    name: "f_ext".into(),
                    lhs_path: vec!["e1".into(), "e2".into(), "e_ext".into()],
                    rhs_path: vec!["e3".into(), "e_ext".into()],
                    fixed: false,
                    defect: zero,
                }],
            }),
        }),
        internal_replace: None,
        unobserved_slots: Vec::new(),
    })
    .expect("valid Thm1124 task")
}

#[test]
fn thm11_24_closed_impossibility_and_ambient_pullback_q_and_f3() {
    let task_q = build_thm1124_task(CoeffDomain::Q);
    let out = solve_open_repair_task(&task_q);
    assert_eq!(out.verdict, Verdict::Refuted);
    assert!(
        out.provenance
            .clauses
            .contains(&MathClause::AatCh11Thm11Dot24)
    );
    let ci = out
        .open_repair()
        .as_ref()
        .expect("open_repair")
        .closed_impossibility
        .as_ref()
        .expect("ci");
    assert!(ci.impossibility_confirmed);
    assert_eq!(ci.dual_pairing.as_deref(), Some("1"));
    assert_eq!(ci.ambient_pullback_verified, Some(true));
    assert!(ci.reevaluation.matched);

    let task_f3 = build_thm1124_task(CoeffDomain::Fp(BigUint::from(3u32)));
    let out_f3 = solve_open_repair_task(&task_f3);
    assert_eq!(out_f3.verdict, Verdict::Refuted);
    let ci_f3 = out_f3
        .open_repair()
        .as_ref()
        .expect("open_repair")
        .closed_impossibility
        .as_ref()
        .expect("ci");
    assert!(ci_f3.impossibility_confirmed);
    assert_eq!(ci_f3.dual_pairing.as_deref(), Some("1"));
    assert_eq!(ci_f3.ambient_pullback_verified, Some(true));
}

#[test]
fn thm11_24_permission_inclusion_violation_returns_undetermined() {
    let make_perm_task = |permission_inclusion: bool| {
        validate_open_repair_task(OpenRepairTaskSpec {
            name: "PermFail".to_owned(),
            coeff_domain: CoeffDomain::Q,
            provenance: test_provenance("src/mod_c.rs"),
            closed_impossibility: Some(ClosedImpossibilitySpec {
                kernel_dim: 1,
                vertices: vec!["u".into(), "v".into()],
                fixed_vertices: vec!["u".into()],
                permission_inclusion,
                edges: vec![OpenRepairEdgeSpec {
                    name: "e1".into(),
                    src: "u".into(),
                    dst: "v".into(),
                    role: OpenRepairEdgeRole::Candidate,
                    allowed_local: Some(false),
                    allowed_ambient: Some(true),
                    transport: None,
                }],
                faces: vec![OpenRepairFaceSpec {
                    name: "f1".into(),
                    lhs_path: vec!["e1".into()],
                    rhs_path: vec!["e1".into()],
                    fixed: false,
                    defect: vec![lit_for(&CoeffDomain::Q, 1)],
                }],
                ambient_extension: None,
            }),
            internal_replace: None,
            unobserved_slots: Vec::new(),
        })
        .expect("valid PermFail task")
    };

    // 既定 permission_inclusion = true 時は辺ごとの包含違反（ambient_allowed && !local_allowed）を検知する。
    let out_edge = solve_open_repair_task(&make_perm_task(true));
    assert!(matches!(
        out_edge.verdict,
        Verdict::Undetermined(SilenceReason::ApplicabilityConditionNotMet { ref condition, ref detail })
        if condition == "permission_inclusion" && detail.contains("forbidden locally")
    ));

    // permission_inclusion = false 明示指定時の早期拒否分岐も検証する。
    let out_explicit = solve_open_repair_task(&make_perm_task(false));
    assert!(matches!(
        out_explicit.verdict,
        Verdict::Undetermined(SilenceReason::ApplicabilityConditionNotMet { ref condition, ref detail })
        if condition == "permission_inclusion" && detail.contains("explicitly false")
    ));
}

#[test]
fn cor11_25_f3_shared_equal_pinning_counterexample_and_x_eq_y_leak() {
    let f3 = CoeffDomain::Fp(BigUint::from(3u32));
    // Fp(3): z = y vs z = 2y => equal for both empty(y=0 => {0}) and full
    let build_f3_task = |after_poly: PolyExpr| {
        validate_open_repair_task(OpenRepairTaskSpec {
            name: "F3Equal".to_owned(),
            coeff_domain: f3.clone(),
            provenance: test_provenance("src/u.rs"),
            closed_impossibility: None,
            internal_replace: Some(InternalReplaceSpec {
                shared_vars: vec!["z".into()],
                shared_candidates: Vec::new(),
                external_vars: Vec::new(),
                nonlinear_out_of_scope: false,
                before_side: InternalSideSpec {
                    internal_vars: vec!["y".into()],
                    internal_candidates: vec!["y".into()],
                    laws: vec![OpenRepairLawSpec {
                        name: "l1".into(),
                        poly: PolyExpr::diff(PolyExpr::state("z"), PolyExpr::state("y")),
                    }],
                },
                after_side: InternalSideSpec {
                    internal_vars: vec!["y".into()],
                    internal_candidates: vec!["y".into()],
                    laws: vec![OpenRepairLawSpec {
                        name: "l2".into(),
                        poly: after_poly,
                    }],
                },
                scopes: vec![
                    OpenRepairScopeSpec {
                        name: "forbidden".into(),
                        shared_allowed: Vec::new(),
                        before_allowed: Vec::new(),
                        after_allowed: Vec::new(),
                    },
                    OpenRepairScopeSpec {
                        name: "allowed".into(),
                        shared_allowed: Vec::new(),
                        before_allowed: vec!["y".into()],
                        after_allowed: vec!["y".into()],
                    },
                ],
                subdivision: None,
                strict_iso: None,
            }),
            unobserved_slots: Vec::new(),
        })
        .expect("valid f3 task")
    };

    let task_eq = build_f3_task(PolyExpr::diff(
        PolyExpr::state("z"),
        PolyExpr::prod(const_for(&f3, 2), PolyExpr::state("y")),
    ));
    let out_eq = solve_open_repair_task(&task_eq);
    assert_eq!(out_eq.verdict, Verdict::Established);
    let ir_eq = out_eq
        .open_repair()
        .expect("detail")
        .internal_replace
        .as_ref()
        .expect("ir");
    assert!(ir_eq.all_shared_relations_equal);
    assert_eq!(ir_eq.groupoid_equivalent, None);
    assert!(
        !out_eq
            .provenance
            .clauses
            .contains(&MathClause::AatCh11Thm11Dot12)
    );

    // Unequal => pinning counterexample (z = y - 1)
    let task_diff = build_f3_task(PolyExpr::diff(
        PolyExpr::state("z"),
        PolyExpr::diff(PolyExpr::state("y"), const_for(&f3, 1)),
    ));
    let out_diff = solve_open_repair_task(&task_diff);
    assert_eq!(out_diff.verdict, Verdict::Refuted);
    let ir_diff = out_diff
        .open_repair()
        .expect("detail")
        .internal_replace
        .as_ref()
        .expect("ir");
    assert!(!ir_diff.all_shared_relations_equal);
    assert!(ir_diff.scope_results[0].pinning_counterexample.is_some());
    assert!(ir_diff.reevaluation.matched);

    // x = y omitted from shared_vars => closed cover failure
    let task_leak = validate_open_repair_task(OpenRepairTaskSpec {
        name: "BoundaryLeak".to_owned(),
        coeff_domain: CoeffDomain::Q,
        provenance: test_provenance("src/u.rs"),
        closed_impossibility: None,
        internal_replace: Some(InternalReplaceSpec {
            shared_vars: vec!["w".into()],
            shared_candidates: Vec::new(),
            external_vars: vec!["ext_y".into()],
            nonlinear_out_of_scope: false,
            before_side: InternalSideSpec {
                internal_vars: vec!["x".into()],
                internal_candidates: Vec::new(),
                laws: vec![OpenRepairLawSpec {
                    name: "l1".into(),
                    poly: PolyExpr::diff(PolyExpr::state("x"), PolyExpr::state("ext_y")),
                }],
            },
            after_side: InternalSideSpec {
                internal_vars: vec!["x".into()],
                internal_candidates: Vec::new(),
                laws: vec![OpenRepairLawSpec {
                    name: "l2".into(),
                    poly: PolyExpr::diff(PolyExpr::state("x"), const_for(&CoeffDomain::Q, 0)),
                }],
            },
            scopes: Vec::new(),
            subdivision: None,
            strict_iso: None,
        }),
        unobserved_slots: Vec::new(),
    })
    .expect("valid leak task");
    let out_leak = solve_open_repair_task(&task_leak);
    assert!(matches!(
        out_leak.verdict,
        Verdict::Undetermined(SilenceReason::ApplicabilityConditionNotMet { ref condition, .. })
        if condition == "closed_cover_law_dependency"
    ));
    let bc = out_leak
        .open_repair()
        .expect("detail")
        .internal_replace
        .as_ref()
        .expect("ir")
        .boundary_counterexample
        .as_ref()
        .expect("bc");
    assert_eq!(bc.leaked_external_vars, vec!["ext_y"]);
}

#[test]
fn thm11_12_subdivision_and_thm11_9_strict_iso_and_limits() {
    let build_sub_task = |new_vertex_fixed: bool| {
        validate_open_repair_task(OpenRepairTaskSpec {
            name: "SubCase".to_owned(),
            coeff_domain: CoeffDomain::Q,
            provenance: test_provenance("src/sub.rs"),
            closed_impossibility: None,
            internal_replace: Some(InternalReplaceSpec {
                shared_vars: vec!["z".into()],
                shared_candidates: Vec::new(),
                external_vars: Vec::new(),
                nonlinear_out_of_scope: false,
                before_side: InternalSideSpec {
                    internal_vars: vec!["e".into()],
                    internal_candidates: Vec::new(),
                    laws: vec![OpenRepairLawSpec {
                        name: "l1".into(),
                        poly: PolyExpr::diff(PolyExpr::state("z"), PolyExpr::state("e")),
                    }],
                },
                after_side: InternalSideSpec {
                    internal_vars: vec!["e1".into(), "e2".into()],
                    internal_candidates: Vec::new(),
                    laws: vec![OpenRepairLawSpec {
                        name: "l2".into(),
                        poly: PolyExpr::diff(
                            PolyExpr::state("z"),
                            PolyExpr::sum(
                                PolyExpr::state("e2"),
                                PolyExpr::prod(
                                    const_for(&CoeffDomain::Q, 2),
                                    PolyExpr::state("e1"),
                                ),
                            ),
                        ),
                    }],
                },
                scopes: Vec::new(),
                subdivision: Some(SubdivisionWitnessSpec {
                    replaced_edge: "e".into(),
                    split_edges: ["e1".into(), "e2".into()],
                    transport_factor: lit_for(&CoeffDomain::Q, 2),
                    new_vertex_fixed,
                }),
                strict_iso: None,
            }),
            unobserved_slots: Vec::new(),
        })
        .expect("valid sub task")
    };

    let out_sub = solve_open_repair_task(&build_sub_task(false));
    assert_eq!(out_sub.verdict, Verdict::Established);
    let ir_sub = out_sub
        .open_repair()
        .expect("d")
        .internal_replace
        .as_ref()
        .expect("ir");
    assert_eq!(ir_sub.subdivision_verified, Some(true));
    assert_eq!(ir_sub.groupoid_equivalent, Some(true));
    assert!(
        out_sub
            .provenance
            .clauses
            .contains(&MathClause::AatCh11Thm11Dot12)
    );
    assert!(
        out_sub
            .provenance
            .clauses
            .contains(&MathClause::AatCh11Thm11Dot9)
    );

    let out_fixed = solve_open_repair_task(&build_sub_task(true));
    assert_eq!(out_fixed.verdict, Verdict::Refuted);
    let ir_fixed = out_fixed
        .open_repair()
        .expect("d")
        .internal_replace
        .as_ref()
        .expect("ir");
    assert_eq!(ir_fixed.subdivision_verified, Some(false));
    assert_eq!(ir_fixed.groupoid_equivalent, Some(false));

    let task_iso = validate_open_repair_task(OpenRepairTaskSpec {
        name: "IsoCase".to_owned(),
        coeff_domain: CoeffDomain::Q,
        provenance: test_provenance("src/iso.rs"),
        closed_impossibility: None,
        internal_replace: Some(InternalReplaceSpec {
            shared_vars: vec!["z".into()],
            shared_candidates: Vec::new(),
            external_vars: Vec::new(),
            nonlinear_out_of_scope: false,
            before_side: InternalSideSpec {
                internal_vars: vec!["y".into()],
                internal_candidates: Vec::new(),
                laws: vec![OpenRepairLawSpec {
                    name: "l1".into(),
                    poly: PolyExpr::diff(PolyExpr::state("z"), PolyExpr::state("y")),
                }],
            },
            after_side: InternalSideSpec {
                internal_vars: vec!["w".into()],
                internal_candidates: Vec::new(),
                laws: vec![OpenRepairLawSpec {
                    name: "l2".into(),
                    poly: PolyExpr::diff(
                        PolyExpr::state("z"),
                        PolyExpr::sum(PolyExpr::state("w"), const_for(&CoeffDomain::Q, 1)),
                    ),
                }],
            },
            scopes: Vec::new(),
            subdivision: None,
            strict_iso: Some(StrictIsoWitnessSpec {
                forward: BTreeMap::from([(
                    "w".into(),
                    PolyExpr::diff(PolyExpr::state("y"), const_for(&CoeffDomain::Q, 1)),
                )]),
                backward: BTreeMap::from([(
                    "y".into(),
                    PolyExpr::sum(PolyExpr::state("w"), const_for(&CoeffDomain::Q, 1)),
                )]),
            }),
        }),
        unobserved_slots: Vec::new(),
    })
    .expect("valid iso task");
    let out_iso = solve_open_repair_task(&task_iso);
    assert_eq!(out_iso.verdict, Verdict::Established);
    let ir_iso = out_iso
        .open_repair()
        .expect("d")
        .internal_replace
        .as_ref()
        .expect("ir");
    assert_eq!(ir_iso.strict_iso_verified, Some(true));
    assert_eq!(ir_iso.groupoid_equivalent, Some(true));

    // P1 regression 1: strict_iso mutating shared boundary var z must be refuted
    let task_iso_bad = validate_open_repair_task(OpenRepairTaskSpec {
        name: "IsoBadShared".to_owned(),
        coeff_domain: CoeffDomain::Q,
        provenance: test_provenance("src/iso.rs"),
        closed_impossibility: None,
        internal_replace: Some(InternalReplaceSpec {
            shared_vars: vec!["z".into()],
            shared_candidates: Vec::new(),
            external_vars: Vec::new(),
            nonlinear_out_of_scope: false,
            before_side: InternalSideSpec {
                internal_vars: vec!["y".into()],
                internal_candidates: Vec::new(),
                laws: vec![OpenRepairLawSpec {
                    name: "l1".into(),
                    poly: PolyExpr::diff(PolyExpr::state("z"), PolyExpr::state("y")),
                }],
            },
            after_side: InternalSideSpec {
                internal_vars: vec!["w".into()],
                internal_candidates: Vec::new(),
                laws: vec![OpenRepairLawSpec {
                    name: "l2".into(),
                    poly: PolyExpr::diff(PolyExpr::state("z"), PolyExpr::state("w")),
                }],
            },
            scopes: Vec::new(),
            subdivision: None,
            strict_iso: Some(StrictIsoWitnessSpec {
                forward: BTreeMap::from([
                    (
                        "z".into(),
                        PolyExpr::sum(
                            PolyExpr::prod(const_for(&CoeffDomain::Q, 2), PolyExpr::state("z")),
                            const_for(&CoeffDomain::Q, 1),
                        ),
                    ),
                    ("w".into(), PolyExpr::state("y")),
                ]),
                backward: BTreeMap::from([
                    ("z".into(), const_for(&CoeffDomain::Q, 0)),
                    ("y".into(), PolyExpr::state("w")),
                ]),
            }),
        }),
        unobserved_slots: Vec::new(),
    })
    .expect("valid iso bad task");
    let out_iso_bad = solve_open_repair_task(&task_iso_bad);
    assert_eq!(out_iso_bad.verdict, Verdict::Refuted);
    let ir_iso_bad = out_iso_bad
        .open_repair()
        .expect("d")
        .internal_replace
        .as_ref()
        .expect("ir");
    assert_eq!(ir_iso_bad.strict_iso_verified, Some(false));
    assert_eq!(ir_iso_bad.groupoid_equivalent, Some(false));

    // P1 regression 2: subdivision with mismatched scope candidate permissions must be refuted
    let task_sub_bad = validate_open_repair_task(OpenRepairTaskSpec {
        name: "SubBadScope".to_owned(),
        coeff_domain: CoeffDomain::Q,
        provenance: test_provenance("src/sub.rs"),
        closed_impossibility: None,
        internal_replace: Some(InternalReplaceSpec {
            shared_vars: Vec::new(),
            shared_candidates: Vec::new(),
            external_vars: Vec::new(),
            nonlinear_out_of_scope: false,
            before_side: InternalSideSpec {
                internal_vars: vec!["e".into(), "c".into()],
                internal_candidates: vec!["c".into()],
                laws: vec![OpenRepairLawSpec {
                    name: "l1".into(),
                    poly: PolyExpr::diff(PolyExpr::state("e"), PolyExpr::state("c")),
                }],
            },
            after_side: InternalSideSpec {
                internal_vars: vec!["e1".into(), "e2".into(), "c".into()],
                internal_candidates: vec!["c".into()],
                laws: vec![OpenRepairLawSpec {
                    name: "l2".into(),
                    poly: PolyExpr::diff(
                        PolyExpr::sum(PolyExpr::state("e2"), PolyExpr::state("e1")),
                        PolyExpr::state("c"),
                    ),
                }],
            },
            scopes: vec![OpenRepairScopeSpec {
                name: "mismatched".into(),
                shared_allowed: Vec::new(),
                before_allowed: vec!["c".into()],
                after_allowed: Vec::new(),
            }],
            subdivision: Some(SubdivisionWitnessSpec {
                replaced_edge: "e".into(),
                split_edges: ["e1".into(), "e2".into()],
                transport_factor: lit_for(&CoeffDomain::Q, 1),
                new_vertex_fixed: false,
            }),
            strict_iso: None,
        }),
        unobserved_slots: Vec::new(),
    })
    .expect("valid sub bad scope task");
    let out_sub_bad = solve_open_repair_task(&task_sub_bad);
    assert_eq!(out_sub_bad.verdict, Verdict::Refuted);
    let ir_sub_bad = out_sub_bad
        .open_repair()
        .expect("d")
        .internal_replace
        .as_ref()
        .expect("ir");
    assert_eq!(ir_sub_bad.subdivision_verified, Some(false));
    assert_eq!(ir_sub_bad.groupoid_equivalent, Some(false));

    // P2 regression 3+4: locally consistent closed_impossibility with singular ambient_extension transport
    // returns Undetermined and records ApplicabilityCheck failed for invertible_kernel_transport
    let task_amb_sing = validate_open_repair_task(OpenRepairTaskSpec {
        name: "AmbSing".to_owned(),
        coeff_domain: CoeffDomain::Q,
        provenance: test_provenance("src/ci.rs"),
        closed_impossibility: Some(ClosedImpossibilitySpec {
            kernel_dim: 1,
            vertices: vec!["u".into(), "v".into()],
            fixed_vertices: Vec::new(),
            permission_inclusion: true,
            edges: vec![OpenRepairEdgeSpec {
                name: "e1".into(),
                src: "u".into(),
                dst: "v".into(),
                role: OpenRepairEdgeRole::Candidate,
                allowed_local: Some(true),
                allowed_ambient: Some(true),
                transport: None,
            }],
            faces: vec![OpenRepairFaceSpec {
                name: "f1".into(),
                lhs_path: vec!["e1".into()],
                rhs_path: vec!["e1".into()],
                fixed: false,
                defect: vec![lit_for(&CoeffDomain::Q, 0)],
            }],
            ambient_extension: Some(AmbientExtensionSpec {
                extra_vertices: vec!["w".into()],
                extra_fixed_vertices: Vec::new(),
                extra_edges: vec![OpenRepairEdgeSpec {
                    name: "e2".into(),
                    src: "v".into(),
                    dst: "w".into(),
                    role: OpenRepairEdgeRole::Candidate,
                    allowed_local: None,
                    allowed_ambient: Some(true),
                    transport: Some(vec![vec![lit_for(&CoeffDomain::Q, 0)]]),
                }],
                extra_faces: Vec::new(),
            }),
        }),
        internal_replace: None,
        unobserved_slots: Vec::new(),
    })
    .expect("valid amb sing task");
    let out_amb_sing = solve_open_repair_task(&task_amb_sing);
    assert!(matches!(
        out_amb_sing.verdict,
        Verdict::Undetermined(SilenceReason::ApplicabilityConditionNotMet { ref condition, .. })
            if condition == "invertible_kernel_transport"
    ));
    assert!(
        out_amb_sing
            .applicability
            .iter()
            .any(|c| c.condition == "invertible_kernel_transport" && !c.satisfied)
    );

    // Round 2 P1 regression: 0-var vs 1-var strict_iso dimension mismatch must be refuted
    let f3 = CoeffDomain::Fp(BigUint::from(3u32));
    let dim_cases = [
        (
            "IsoDim0to1",
            vec![],
            vec!["w".into()],
            BTreeMap::from([("w".into(), const_for(&f3, 0))]),
            BTreeMap::new(),
        ),
        (
            "IsoDim1to0",
            vec!["y".into()],
            vec![],
            BTreeMap::new(),
            BTreeMap::from([("y".into(), const_for(&f3, 0))]),
        ),
    ];
    for (name, before_vars, after_vars, forward, backward) in dim_cases {
        let task_dim = validate_open_repair_task(OpenRepairTaskSpec {
            name: name.to_owned(),
            coeff_domain: f3.clone(),
            provenance: test_provenance("src/iso.rs"),
            closed_impossibility: None,
            internal_replace: Some(InternalReplaceSpec {
                shared_vars: Vec::new(),
                shared_candidates: Vec::new(),
                external_vars: Vec::new(),
                nonlinear_out_of_scope: false,
                before_side: InternalSideSpec {
                    internal_vars: before_vars,
                    internal_candidates: Vec::new(),
                    laws: Vec::new(),
                },
                after_side: InternalSideSpec {
                    internal_vars: after_vars,
                    internal_candidates: Vec::new(),
                    laws: Vec::new(),
                },
                scopes: Vec::new(),
                subdivision: None,
                strict_iso: Some(StrictIsoWitnessSpec { forward, backward }),
            }),
            unobserved_slots: Vec::new(),
        })
        .expect("valid iso dim task");
        let out_dim = solve_open_repair_task(&task_dim);
        assert_eq!(out_dim.verdict, Verdict::Refuted, "{name}");
        let ir_dim = out_dim
            .open_repair()
            .expect("d")
            .internal_replace
            .as_ref()
            .expect("ir");
        assert_eq!(ir_dim.strict_iso_verified, Some(false), "{name}");
        assert_eq!(ir_dim.groupoid_equivalent, Some(false), "{name}");
    }

    let tiny = ShigureLimits {
        max_open_repair_cells: 1,
        ..ShigureLimits::default()
    };
    let out_lim = with_active_limits(&tiny, || solve_open_repair_task(&task_iso));
    assert!(matches!(
        out_lim.verdict,
        Verdict::Undetermined(SilenceReason::ResourceLimitExceeded { .. })
    ));
}
