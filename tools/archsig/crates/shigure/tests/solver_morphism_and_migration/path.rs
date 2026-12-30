use crate::common::clit;
use archsig_shigure::ir::change::{ChangeSpec, NamedPoly, ParamDecl};
use archsig_shigure::ir::morphism::{MorphismDirection, StateMorphism};
use archsig_shigure::ir::path::{
    CheckedPathTask, ModelEndpoint, OneStepRule, PathKind, PathQueryMode, PathSpec,
    ProtocolExecutionSpec,
};
use archsig_shigure::ir::presentation::{
    ComparisonPair, CoordDecl, LawKind, ObservationDecl, OperationDecl, PhaseDecl, Presentation,
    SortDecl, StateComparison, StateLaw, TranslatedStep, TranslatedWord, WordTranslation,
};
use archsig_shigure::ir::provenance::{MathClause, OriginKind, Provenance, SourceRef};
use archsig_shigure::ir::result::Verdict;
use archsig_shigure::ir::result::morphism_flow::PathOutcomeKind;
use archsig_shigure::ir::term::{CoeffDomain, PolyExpr, ScalarLit};
use archsig_shigure::solver::solve_path_task;
use std::collections::BTreeMap;

fn orig(id: &str) -> SourceRef {
    SourceRef::new(id, OriginKind::HumanAdopted).with_location(
        "path-test",
        "path.law",
        Some((1, 20)),
    )
}

fn slit(d: &CoeffDomain, n: i64) -> ScalarLit {
    match d {
        CoeffDomain::Z => ScalarLit::int(n),
        CoeffDomain::Q => ScalarLit::rat(n, 1).expect("rat"),
        CoeffDomain::Fp(m) => ScalarLit::fp(num_bigint::BigInt::from(n), m.clone()).expect("fp"),
    }
}

fn p5_ledger_pres(
    name: &str,
    domain: CoeffDomain,
    delta: PolyExpr,
    mu: PolyExpr,
    rho: PolyExpr,
) -> Presentation {
    // Idle 公開取引 transact_u = begin ; apply_u ; finish_rho の原式展開（G-140 P5 / line 278）
    let one = clit(&domain, 1);
    let b_after_apply = PolyExpr::state("B") + (one.clone() - delta.clone()) * PolyExpr::arg("u");
    let c_after_apply = PolyExpr::state("C") + delta * PolyExpr::arg("u");
    let b_next = b_after_apply + mu.clone() * PolyExpr::state("C");
    let c_next = c_after_apply.clone()
        - mu * ((one - rho.clone()) * c_after_apply + rho * PolyExpr::state("C"));
    Presentation {
        name: name.into(),
        coeff_domain: domain.clone(),
        sorts: vec![SortDecl {
            name: "D".into(),
            rank: 1,
            coeff_domain: domain,
            provenance: Some(orig("d")),
        }],
        phases: vec![PhaseDecl {
            name: "Idle".into(),
            coords: vec![CoordDecl::symbolic("B", "D"), CoordDecl::symbolic("C", "D")],
            state_laws: vec![],
            provenance: None,
        }],
        operations: vec![OperationDecl {
            name: "transact".into(),
            source_phase: "Idle".into(),
            target_phase: "Idle".into(),
            args: vec![("u".into(), "D".into())],
            domain_laws: vec![],
            updates: BTreeMap::from([("B".into(), b_next), ("C".into(), c_next)]),
            provenance: None,
        }],
        observations: vec![ObservationDecl {
            name: "read".into(),
            phase: "Idle".into(),
            components: vec![PolyExpr::state("B") + PolyExpr::state("C")],
            provenance: None,
        }],
        provenance: Provenance::new(vec![orig(name)], vec![MathClause::G140P5Dot1]),
    }
}

fn ledger_idle_morph(
    name: &str,
    domain: &CoeffDomain,
    first_coord: PolyExpr,
    second_coord: PolyExpr,
) -> StateMorphism {
    let bc = PolyExpr::state("B") + PolyExpr::state("C");
    let _ = domain;
    StateMorphism {
        source: name.into(),
        target: name.into(),
        state_comparisons: vec![StateComparison {
            after_phase: "Idle".into(),
            before_phase: "Idle".into(),
            map: BTreeMap::from([
                ("B".into(), first_coord * bc.clone()),
                ("C".into(), second_coord * bc),
            ]),
            provenance: None,
        }],
        word_translation: WordTranslation {
            entries: vec![TranslatedWord {
                after_operation: "transact".into(),
                steps: vec![TranslatedStep {
                    before_operation: "transact".into(),
                    arg_exprs: vec![PolyExpr::arg("u")],
                }],
                provenance: None,
            }],
        },
        provenance: None,
    }
}

#[test]
fn path_p51_ledger_four_valid_and_two_rejected_at_step2_over_q_and_z() {
    for domain in [CoeffDomain::Q, CoeffDomain::Z] {
        let pres = p5_ledger_pres(
            "L",
            domain.clone(),
            PolyExpr::param("delta"),
            PolyExpr::param("mu"),
            PolyExpr::param("rho"),
        );
        let one = clit(&domain, 1);
        let zero = clit(&domain, 0);
        let delta_morph = ledger_idle_morph("L", &domain, one.clone(), zero);
        let keep_delta_morph = ledger_idle_morph(
            "L",
            &domain,
            one - PolyExpr::param("delta"),
            PolyExpr::param("delta"),
        );
        let rules = vec![
            OneStepRule {
                name: "toggle_delta".into(),
                from_vertex: "V".into(),
                to_vertex: "V".into(),
                param_guards: vec![NamedPoly {
                    name: "d0".into(),
                    expr: PolyExpr::param("delta"),
                    provenance: None,
                }],
                param_updates: BTreeMap::from([("delta".into(), clit(&domain, 1))]),
                morphism: delta_morph,
                eval_condition: None,
                provenance: None,
            },
            OneStepRule {
                name: "toggle_mu".into(),
                from_vertex: "V".into(),
                to_vertex: "V".into(),
                param_guards: vec![NamedPoly {
                    name: "m0".into(),
                    expr: PolyExpr::param("mu"),
                    provenance: None,
                }],
                param_updates: BTreeMap::from([("mu".into(), clit(&domain, 1))]),
                morphism: keep_delta_morph.clone(),
                eval_condition: None,
                provenance: None,
            },
            OneStepRule {
                name: "toggle_rho".into(),
                from_vertex: "V".into(),
                to_vertex: "V".into(),
                param_guards: vec![NamedPoly {
                    name: "r0".into(),
                    expr: PolyExpr::param("rho"),
                    provenance: None,
                }],
                param_updates: BTreeMap::from([("rho".into(), clit(&domain, 1))]),
                morphism: keep_delta_morph,
                eval_condition: None,
                provenance: None,
            },
        ];
        let spec = PathSpec {
            name: "p51".into(),
            kind: PathKind::FixedProtocolChangePath,
            direction: MorphismDirection::TimeOrder,
            query_mode: PathQueryMode::Find,
            length: Some(3),
            vertices: BTreeMap::from([("V".into(), pres)]),
            rules,
            start: Some(ModelEndpoint {
                vertex: "V".into(),
                param_values: BTreeMap::from([
                    ("delta".into(), slit(&domain, 0)),
                    ("mu".into(), slit(&domain, 0)),
                    ("rho".into(), slit(&domain, 0)),
                ]),
            }),
            end: Some(ModelEndpoint {
                vertex: "V".into(),
                param_values: BTreeMap::from([
                    ("delta".into(), slit(&domain, 1)),
                    ("mu".into(), slit(&domain, 1)),
                    ("rho".into(), slit(&domain, 1)),
                ]),
            }),
            protocol: None,
            change_spec: ChangeSpec {
                name: "H".into(),
                coeff_domain: domain.clone(),
                parameters: vec![
                    ParamDecl {
                        name: "delta".into(),
                        coeff_domain: domain.clone(),
                        provenance: None,
                    },
                    ParamDecl {
                        name: "mu".into(),
                        coeff_domain: domain.clone(),
                        provenance: None,
                    },
                    ParamDecl {
                        name: "rho".into(),
                        coeff_domain: domain.clone(),
                        provenance: None,
                    },
                ],
                fixed: vec![],
                editable: vec![],
                provenance: Provenance::new(vec![orig("h")], vec![MathClause::G140P5Dot1]),
            },
            eval_condition: None,
            provenance: Provenance::new(vec![orig("p51")], vec![MathClause::G140P5Dot1]),
        };

        let out = solve_path_task(&CheckedPathTask::validate(spec).unwrap());
        assert_eq!(out.verdict, Verdict::Established, "domain={domain:?}");
        let detail = out.path().cloned().unwrap();
        assert_eq!(detail.path_kind, PathOutcomeKind::FixedProtocolChangePath);
        assert_eq!(
            detail.valid_paths.len(),
            4,
            "domain={domain:?}, valid={:?}, rejected={:?}",
            detail
                .valid_paths
                .iter()
                .map(|p| &p.steps)
                .collect::<Vec<_>>(),
            detail.rejected_candidates
        );
        let mut valid_seqs: Vec<Vec<String>> =
            detail.valid_paths.iter().map(|p| p.steps.clone()).collect();
        valid_seqs.sort();
        assert_eq!(
            valid_seqs,
            vec![
                vec!["toggle_delta", "toggle_rho", "toggle_mu"],
                vec!["toggle_mu", "toggle_rho", "toggle_delta"],
                vec!["toggle_rho", "toggle_delta", "toggle_mu"],
                vec!["toggle_rho", "toggle_mu", "toggle_delta"],
            ]
        );
        for p in &detail.valid_paths {
            assert!(p.reeval.matched);
        }
        let step2_rejected: Vec<_> = detail
            .rejected_candidates
            .iter()
            .filter(|c| {
                c.steps == ["toggle_delta", "toggle_mu", "toggle_rho"]
                    || c.steps == ["toggle_mu", "toggle_delta", "toggle_rho"]
            })
            .collect();
        assert_eq!(step2_rejected.len(), 2);
        for rej in step2_rejected {
            assert_eq!(rej.failed_step, 2);
            assert_eq!(rej.intermediate_state["delta"], "1");
            assert_eq!(rej.intermediate_state["mu"], "1");
            assert_eq!(rej.intermediate_state["rho"], "0");
            assert!(
                rej.residuals.iter().any(|r| r == "1" || r == "-1"),
                "residuals={:?}",
                rej.residuals
            );
        }
    }
}

#[test]
fn path_p52_enlarged_protocol_execution_paths_and_distinct_kind() {
    let q = CoeffDomain::Q;
    let one = clit(&q, 1);
    let old = Presentation {
        name: "Old".into(),
        coeff_domain: q.clone(),
        sorts: vec![SortDecl {
            name: "D".into(),
            rank: 1,
            coeff_domain: q.clone(),
            provenance: Some(orig("d")),
        }],
        phases: vec![PhaseDecl {
            name: "Single".into(),
            coords: vec![CoordDecl::symbolic("x", "D")],
            state_laws: vec![],
            provenance: None,
        }],
        operations: vec![OperationDecl {
            name: "apply".into(),
            source_phase: "Single".into(),
            target_phase: "Single".into(),
            args: vec![("u".into(), "D".into())],
            domain_laws: vec![],
            updates: BTreeMap::from([("x".into(), PolyExpr::state("x") + PolyExpr::arg("u"))]),
            provenance: None,
        }],
        observations: vec![ObservationDecl {
            name: "read".into(),
            phase: "Single".into(),
            components: vec![PolyExpr::state("x")],
            provenance: None,
        }],
        provenance: Provenance::new(vec![orig("old")], vec![MathClause::G140P5Dot2]),
    };

    let d = PolyExpr::state("delta");
    let m = PolyExpr::state("mu");
    let r = PolyExpr::state("rho");
    let f = m.clone() * d.clone() * (one.clone() - r.clone());
    let g_rho =
        m.clone() * (one.clone() - r.clone()) * (PolyExpr::state("h") - PolyExpr::state("C"));
    let finish_c = PolyExpr::state("C")
        - m.clone()
            * ((one.clone() - r.clone()) * PolyExpr::state("C") + r.clone() * PolyExpr::state("h"));
    let after = Presentation {
        name: "Enlarged".into(),
        coeff_domain: q.clone(),
        sorts: vec![SortDecl {
            name: "D".into(),
            rank: 1,
            coeff_domain: q.clone(),
            provenance: Some(orig("d")),
        }],
        phases: vec![
            PhaseDecl {
                name: "Idle".into(),
                coords: vec![
                    CoordDecl::symbolic("delta", "D"),
                    CoordDecl::symbolic("mu", "D"),
                    CoordDecl::symbolic("rho", "D"),
                    CoordDecl::symbolic("B", "D"),
                    CoordDecl::symbolic("C", "D"),
                ],
                state_laws: vec![StateLaw {
                    name: "f_zero".into(),
                    kind: LawKind::Representation,
                    polynomial: f,
                    provenance: None,
                }],
                provenance: None,
            },
            PhaseDecl {
                name: "Busy".into(),
                coords: vec![
                    CoordDecl::symbolic("delta", "D"),
                    CoordDecl::symbolic("mu", "D"),
                    CoordDecl::symbolic("rho", "D"),
                    CoordDecl::symbolic("B", "D"),
                    CoordDecl::symbolic("C", "D"),
                    CoordDecl::symbolic("h", "D"),
                ],
                state_laws: vec![
                    StateLaw {
                        name: "f_zero".into(),
                        kind: LawKind::Representation,
                        polynomial: m.clone() * d.clone() * (one.clone() - r.clone()),
                        provenance: None,
                    },
                    StateLaw {
                        name: "busy_law".into(),
                        kind: LawKind::Representation,
                        polynomial: g_rho,
                        provenance: None,
                    },
                ],
                provenance: None,
            },
        ],
        operations: vec![
            OperationDecl {
                name: "begin".into(),
                source_phase: "Idle".into(),
                target_phase: "Busy".into(),
                args: vec![],
                domain_laws: vec![],
                updates: BTreeMap::from([
                    ("delta".into(), d.clone()),
                    ("mu".into(), m.clone()),
                    ("rho".into(), r.clone()),
                    ("B".into(), PolyExpr::state("B")),
                    ("C".into(), PolyExpr::state("C")),
                    ("h".into(), PolyExpr::state("C")),
                ]),
                provenance: None,
            },
            OperationDecl {
                name: "apply".into(),
                source_phase: "Busy".into(),
                target_phase: "Busy".into(),
                args: vec![("u".into(), "D".into())],
                domain_laws: vec![],
                updates: BTreeMap::from([
                    ("delta".into(), d.clone()),
                    ("mu".into(), m.clone()),
                    ("rho".into(), r.clone()),
                    (
                        "B".into(),
                        PolyExpr::state("B") + (one.clone() - d.clone()) * PolyExpr::arg("u"),
                    ),
                    (
                        "C".into(),
                        PolyExpr::state("C") + d.clone() * PolyExpr::arg("u"),
                    ),
                    ("h".into(), PolyExpr::state("h")),
                ]),
                provenance: None,
            },
            OperationDecl {
                name: "finish".into(),
                source_phase: "Busy".into(),
                target_phase: "Idle".into(),
                args: vec![],
                domain_laws: vec![],
                updates: BTreeMap::from([
                    ("delta".into(), d.clone()),
                    ("mu".into(), m.clone()),
                    ("rho".into(), r.clone()),
                    (
                        "B".into(),
                        PolyExpr::state("B") + m.clone() * PolyExpr::state("h"),
                    ),
                    ("C".into(), finish_c),
                ]),
                provenance: None,
            },
            OperationDecl {
                name: "toggle_delta".into(),
                source_phase: "Idle".into(),
                target_phase: "Idle".into(),
                args: vec![],
                domain_laws: vec![
                    StateLaw {
                        name: "d0".into(),
                        kind: LawKind::Representation,
                        polynomial: d.clone(),
                        provenance: None,
                    },
                    StateLaw {
                        name: "post_f".into(),
                        kind: LawKind::Representation,
                        polynomial: m.clone() * (one.clone() - r.clone()),
                        provenance: None,
                    },
                ],
                updates: BTreeMap::from([
                    ("delta".into(), one.clone()),
                    ("mu".into(), m.clone()),
                    ("rho".into(), r.clone()),
                    ("B".into(), PolyExpr::state("B")),
                    ("C".into(), PolyExpr::state("C")),
                ]),
                provenance: None,
            },
            OperationDecl {
                name: "toggle_mu".into(),
                source_phase: "Idle".into(),
                target_phase: "Idle".into(),
                args: vec![],
                domain_laws: vec![
                    StateLaw {
                        name: "m0".into(),
                        kind: LawKind::Representation,
                        polynomial: m.clone(),
                        provenance: None,
                    },
                    StateLaw {
                        name: "post_f".into(),
                        kind: LawKind::Representation,
                        polynomial: d.clone() * (one.clone() - r.clone()),
                        provenance: None,
                    },
                ],
                updates: BTreeMap::from([
                    ("delta".into(), d.clone()),
                    ("mu".into(), one.clone()),
                    ("rho".into(), r.clone()),
                    ("B".into(), PolyExpr::state("B")),
                    ("C".into(), PolyExpr::state("C")),
                ]),
                provenance: None,
            },
            OperationDecl {
                name: "toggle_rho".into(),
                source_phase: "Idle".into(),
                target_phase: "Idle".into(),
                args: vec![],
                domain_laws: vec![StateLaw {
                    name: "r0".into(),
                    kind: LawKind::Representation,
                    polynomial: r.clone(),
                    provenance: None,
                }],
                updates: BTreeMap::from([
                    ("delta".into(), d),
                    ("mu".into(), m),
                    ("rho".into(), one.clone()),
                    ("B".into(), PolyExpr::state("B")),
                    ("C".into(), PolyExpr::state("C")),
                ]),
                provenance: None,
            },
        ],
        observations: vec![
            ObservationDecl {
                name: "read".into(),
                phase: "Idle".into(),
                components: vec![PolyExpr::state("B") + PolyExpr::state("C")],
                provenance: None,
            },
            ObservationDecl {
                name: "read".into(),
                phase: "Busy".into(),
                components: vec![PolyExpr::state("B") + PolyExpr::state("C")],
                provenance: None,
            },
        ],
        provenance: Provenance::new(vec![orig("enl")], vec![MathClause::G140P5Dot2]),
    };

    let cmp = ComparisonPair {
        before: old,
        after,
        state_comparisons: vec![
            StateComparison {
                after_phase: "Idle".into(),
                before_phase: "Single".into(),
                map: BTreeMap::from([("x".into(), PolyExpr::state("B") + PolyExpr::state("C"))]),
                provenance: None,
            },
            StateComparison {
                after_phase: "Busy".into(),
                before_phase: "Single".into(),
                map: BTreeMap::from([("x".into(), PolyExpr::state("B") + PolyExpr::state("C"))]),
                provenance: None,
            },
        ],
        word_translation: WordTranslation {
            entries: vec![
                TranslatedWord {
                    after_operation: "begin".into(),
                    steps: vec![],
                    provenance: None,
                },
                TranslatedWord {
                    after_operation: "apply".into(),
                    steps: vec![TranslatedStep {
                        before_operation: "apply".into(),
                        arg_exprs: vec![PolyExpr::arg("u")],
                    }],
                    provenance: None,
                },
                TranslatedWord {
                    after_operation: "finish".into(),
                    steps: vec![],
                    provenance: None,
                },
                TranslatedWord {
                    after_operation: "toggle_delta".into(),
                    steps: vec![],
                    provenance: None,
                },
                TranslatedWord {
                    after_operation: "toggle_mu".into(),
                    steps: vec![],
                    provenance: None,
                },
                TranslatedWord {
                    after_operation: "toggle_rho".into(),
                    steps: vec![],
                    provenance: None,
                },
            ],
        },
    };

    let spec = PathSpec {
        name: "p52".into(),
        kind: PathKind::EnlargedProtocolExecutionPath,
        direction: MorphismDirection::TimeOrder,
        query_mode: PathQueryMode::Find,
        length: Some(3),
        vertices: BTreeMap::new(),
        rules: vec![],
        start: None,
        end: None,
        protocol: Some(ProtocolExecutionSpec {
            comparison: cmp,
            start_phase: "Idle".into(),
            start_laws: vec![
                StateLaw {
                    name: "s_d".into(),
                    kind: LawKind::Representation,
                    polynomial: PolyExpr::state("delta"),
                    provenance: None,
                },
                StateLaw {
                    name: "s_m".into(),
                    kind: LawKind::Representation,
                    polynomial: PolyExpr::state("mu"),
                    provenance: None,
                },
                StateLaw {
                    name: "s_r".into(),
                    kind: LawKind::Representation,
                    polynomial: PolyExpr::state("rho"),
                    provenance: None,
                },
            ],
            end_phase: "Idle".into(),
            end_laws: vec![
                StateLaw {
                    name: "e_d".into(),
                    kind: LawKind::Representation,
                    polynomial: PolyExpr::state("delta") - one.clone(),
                    provenance: None,
                },
                StateLaw {
                    name: "e_m".into(),
                    kind: LawKind::Representation,
                    polynomial: PolyExpr::state("mu") - one.clone(),
                    provenance: None,
                },
                StateLaw {
                    name: "e_r".into(),
                    kind: LawKind::Representation,
                    polynomial: PolyExpr::state("rho") - one,
                    provenance: None,
                },
            ],
            allowed_ops: vec![
                "toggle_delta".into(),
                "toggle_mu".into(),
                "toggle_rho".into(),
            ],
        }),
        change_spec: ChangeSpec {
            name: "H".into(),
            coeff_domain: q,
            parameters: vec![],
            fixed: vec![],
            editable: vec![],
            provenance: Provenance::new(vec![orig("h")], vec![MathClause::G140P5Dot2]),
        },
        eval_condition: None,
        provenance: Provenance::new(vec![orig("p52")], vec![MathClause::G140P5Dot2]),
    };

    let out = solve_path_task(&CheckedPathTask::validate(spec).unwrap());
    assert_eq!(out.verdict, Verdict::Established);
    let detail = out.path().cloned().unwrap();
    assert_eq!(
        detail.path_kind,
        PathOutcomeKind::EnlargedProtocolExecutionPath
    );
    assert_eq!(detail.protocol_preservation_verified, Some(true));
    assert_eq!(detail.valid_paths.len(), 4);
    assert!(
        detail.rejected_candidates.iter().any(|c| c.failed_step == 2
            && c.intermediate_state["rho"] == "0"
            && c.residuals == ["1"])
    );
}

mod extra {
    use super::{clit, orig, slit};
    use archsig_shigure::ir::change::{
        ChangeSpec, EvalCondition, NamedPoly, ParamDecl, PointDomain,
    };
    use archsig_shigure::ir::morphism::{MorphismDirection, StateMorphism};
    use archsig_shigure::ir::path::{
        CheckedPathTask, ModelEndpoint, OneStepRule, PathKind, PathQueryMode, PathSpec,
        ProtocolExecutionSpec,
    };
    use archsig_shigure::ir::presentation::{
        ComparisonPair, CoordDecl, LawKind, ObservationDecl, OperationDecl, PhaseDecl,
        Presentation, SortDecl, StateComparison, StateLaw, TranslatedStep, TranslatedWord,
        WordTranslation,
    };
    use archsig_shigure::ir::provenance::{MathClause, Provenance};
    use archsig_shigure::ir::result::{SilenceReason, Verdict};
    use archsig_shigure::ir::term::{CoeffDomain, PolyExpr};
    use archsig_shigure::solver::solve_path_task;
    use std::collections::BTreeMap;

    #[test]
    fn path_zero_concatenate_subdivide_f31_and_silence() {
        let q = CoeffDomain::Q;
        let v0 = Presentation {
            name: "P0".into(),
            coeff_domain: q.clone(),
            sorts: vec![SortDecl {
                name: "D".into(),
                rank: 1,
                coeff_domain: q.clone(),
                provenance: Some(orig("d")),
            }],
            phases: vec![PhaseDecl {
                name: "S".into(),
                coords: vec![CoordDecl::symbolic("x", "D")],
                state_laws: vec![],
                provenance: None,
            }],
            operations: vec![OperationDecl {
                name: "step".into(),
                source_phase: "S".into(),
                target_phase: "S".into(),
                args: vec![("u".into(), "D".into())],
                domain_laws: vec![],
                updates: BTreeMap::from([("x".into(), PolyExpr::state("x") + PolyExpr::arg("u"))]),
                provenance: None,
            }],
            observations: vec![],
            provenance: Provenance::new(vec![orig("v0")], vec![MathClause::G140F2]),
        };
        let shift_m = |shift: PolyExpr| StateMorphism {
            source: "P0".into(),
            target: "P0".into(),
            state_comparisons: vec![StateComparison {
                after_phase: "S".into(),
                before_phase: "S".into(),
                map: BTreeMap::from([("x".into(), PolyExpr::state("x") + shift)]),
                provenance: None,
            }],
            word_translation: WordTranslation {
                entries: vec![TranslatedWord {
                    after_operation: "step".into(),
                    steps: vec![TranslatedStep {
                        before_operation: "step".into(),
                        arg_exprs: vec![PolyExpr::arg("u")],
                    }],
                    provenance: None,
                }],
            },
            provenance: None,
        };

        let r_one = OneStepRule {
            name: "add1".into(),
            from_vertex: "V".into(),
            to_vertex: "V".into(),
            param_guards: vec![],
            param_updates: BTreeMap::new(),
            morphism: shift_m(clit(&q, 1)),
            eval_condition: None,
            provenance: None,
        };
        let concat_spec = PathSpec {
            name: "concat_non_closed".into(),
            kind: PathKind::FixedProtocolChangePath,
            direction: MorphismDirection::StateMap,
            query_mode: PathQueryMode::Concatenate {
                first: vec!["add1".into()],
                second: vec!["add1".into()],
            },
            length: None,
            vertices: BTreeMap::from([("V".into(), v0.clone())]),
            rules: vec![r_one.clone()],
            start: Some(ModelEndpoint {
                vertex: "V".into(),
                param_values: BTreeMap::new(),
            }),
            end: Some(ModelEndpoint {
                vertex: "V".into(),
                param_values: BTreeMap::new(),
            }),
            protocol: None,
            change_spec: ChangeSpec {
                name: "H".into(),
                coeff_domain: q.clone(),
                parameters: vec![],
                fixed: vec![],
                editable: vec![],
                provenance: Provenance::new(vec![orig("h")], vec![MathClause::G140F2]),
            },
            eval_condition: None,
            provenance: Provenance::new(vec![orig("c")], vec![MathClause::G140F2]),
        };
        let out_c = solve_path_task(&CheckedPathTask::validate(concat_spec).unwrap());
        assert_eq!(out_c.verdict, Verdict::Established);
        assert_eq!(
            out_c.path().cloned().unwrap().valid_paths[0].composite_is_one_step,
            Some(false)
        );

        let r_a1 = OneStepRule {
            name: "s1".into(),
            from_vertex: "V".into(),
            to_vertex: "V".into(),
            param_guards: vec![],
            param_updates: BTreeMap::new(),
            morphism: shift_m(PolyExpr::param("a1")),
            eval_condition: None,
            provenance: None,
        };
        let r_a2 = OneStepRule {
            name: "s2".into(),
            from_vertex: "V".into(),
            to_vertex: "V".into(),
            param_guards: vec![],
            param_updates: BTreeMap::new(),
            morphism: shift_m(PolyExpr::param("a2")),
            eval_condition: None,
            provenance: None,
        };
        let sub_spec = PathSpec {
            name: "sub2".into(),
            kind: PathKind::FixedProtocolChangePath,
            direction: MorphismDirection::StateMap,
            query_mode: PathQueryMode::Subdivide {
                target_edge: shift_m(clit(&q, 2)),
            },
            length: Some(2),
            vertices: BTreeMap::from([("V".into(), v0.clone())]),
            rules: vec![r_a1, r_a2],
            start: Some(ModelEndpoint {
                vertex: "V".into(),
                param_values: BTreeMap::new(),
            }),
            end: Some(ModelEndpoint {
                vertex: "V".into(),
                param_values: BTreeMap::new(),
            }),
            protocol: None,
            change_spec: ChangeSpec {
                name: "H".into(),
                coeff_domain: q.clone(),
                parameters: vec![
                    ParamDecl {
                        name: "a1".into(),
                        coeff_domain: q.clone(),
                        provenance: None,
                    },
                    ParamDecl {
                        name: "a2".into(),
                        coeff_domain: q.clone(),
                        provenance: None,
                    },
                ],
                fixed: vec![],
                editable: vec![],
                provenance: Provenance::new(vec![orig("h")], vec![MathClause::G140F3]),
            },
            eval_condition: None,
            provenance: Provenance::new(vec![orig("sub")], vec![MathClause::G140F3]),
        };
        let out_sub = solve_path_task(&CheckedPathTask::validate(sub_spec).unwrap());
        assert_eq!(out_sub.verdict, Verdict::Established);
        assert!(!out_sub.path().cloned().unwrap().valid_paths.is_empty());

        let mut bad_target = shift_m(clit(&q, 2));
        bad_target.word_translation.entries[0].steps.clear();
        let bad_sub_spec = PathSpec {
            name: "sub_bad_wt".into(),
            kind: PathKind::FixedProtocolChangePath,
            direction: MorphismDirection::StateMap,
            query_mode: PathQueryMode::Subdivide {
                target_edge: bad_target,
            },
            length: Some(2),
            vertices: BTreeMap::from([("V".into(), v0.clone())]),
            rules: vec![r_one.clone()],
            start: Some(ModelEndpoint {
                vertex: "V".into(),
                param_values: BTreeMap::new(),
            }),
            end: Some(ModelEndpoint {
                vertex: "V".into(),
                param_values: BTreeMap::new(),
            }),
            protocol: None,
            change_spec: ChangeSpec {
                name: "H".into(),
                coeff_domain: q.clone(),
                parameters: vec![],
                fixed: vec![],
                editable: vec![],
                provenance: Provenance::new(vec![orig("h")], vec![MathClause::G140F3]),
            },
            eval_condition: None,
            provenance: Provenance::new(vec![orig("subbad")], vec![MathClause::G140F3]),
        };
        assert_eq!(
            solve_path_task(&CheckedPathTask::validate(bad_sub_spec).unwrap()).verdict,
            Verdict::Refuted
        );

        let z0_ok = PathSpec {
            name: "zero_ok".into(),
            kind: PathKind::FixedProtocolChangePath,
            direction: MorphismDirection::StateMap,
            query_mode: PathQueryMode::Find,
            length: Some(0),
            vertices: BTreeMap::from([("V".into(), v0.clone())]),
            rules: vec![],
            start: Some(ModelEndpoint {
                vertex: "V".into(),
                param_values: BTreeMap::from([("k".into(), slit(&q, 1))]),
            }),
            end: Some(ModelEndpoint {
                vertex: "V".into(),
                param_values: BTreeMap::from([("k".into(), slit(&q, 1))]),
            }),
            protocol: None,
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
                provenance: Provenance::new(vec![orig("h")], vec![MathClause::G140F2]),
            },
            eval_condition: None,
            provenance: Provenance::new(vec![orig("z0")], vec![MathClause::G140F2]),
        };
        let out_z0 = solve_path_task(&CheckedPathTask::validate(z0_ok).unwrap());
        assert_eq!(out_z0.verdict, Verdict::Established);
        assert!(
            out_z0.path().cloned().unwrap().valid_paths[0]
                .steps
                .is_empty()
        );

        let z0_bad = PathSpec {
            name: "zero_bad".into(),
            kind: PathKind::FixedProtocolChangePath,
            direction: MorphismDirection::StateMap,
            query_mode: PathQueryMode::Find,
            length: Some(0),
            vertices: BTreeMap::from([("V".into(), v0.clone())]),
            rules: vec![],
            start: Some(ModelEndpoint {
                vertex: "V".into(),
                param_values: BTreeMap::from([("k".into(), slit(&q, 0))]),
            }),
            end: Some(ModelEndpoint {
                vertex: "V".into(),
                param_values: BTreeMap::from([("k".into(), slit(&q, 1))]),
            }),
            protocol: None,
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
                provenance: Provenance::new(vec![orig("h")], vec![MathClause::G140F2]),
            },
            eval_condition: None,
            provenance: Provenance::new(vec![orig("z0b")], vec![MathClause::G140F2]),
        };
        assert_eq!(
            solve_path_task(&CheckedPathTask::validate(z0_bad).unwrap()).verdict,
            Verdict::Refuted
        );

        let f31_spec = PathSpec {
            name: "f31_curve_only".into(),
            kind: PathKind::FixedProtocolChangePath,
            direction: MorphismDirection::StateMap,
            query_mode: PathQueryMode::Find,
            length: Some(1),
            vertices: BTreeMap::from([("V".into(), v0.clone())]),
            rules: vec![OneStepRule {
                name: "id".into(),
                from_vertex: "V".into(),
                to_vertex: "V".into(),
                param_guards: vec![],
                param_updates: BTreeMap::new(),
                morphism: shift_m(clit(&q, 0)),
                eval_condition: None,
                provenance: None,
            }],
            start: Some(ModelEndpoint {
                vertex: "V".into(),
                param_values: BTreeMap::from([("k".into(), slit(&q, 0))]),
            }),
            end: Some(ModelEndpoint {
                vertex: "V".into(),
                param_values: BTreeMap::from([("k".into(), slit(&q, 1))]),
            }),
            protocol: None,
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
                provenance: Provenance::new(vec![orig("h")], vec![MathClause::G140F3Dot1]),
            },
            eval_condition: None,
            provenance: Provenance::new(vec![orig("f31")], vec![MathClause::G140F3Dot1]),
        };
        assert_eq!(
            solve_path_task(&CheckedPathTask::validate(f31_spec).unwrap()).verdict,
            Verdict::Refuted
        );

        let unbounded = CheckedPathTask::validate(PathSpec {
            name: "unbounded".into(),
            kind: PathKind::FixedProtocolChangePath,
            direction: MorphismDirection::StateMap,
            query_mode: PathQueryMode::Find,
            length: None,
            vertices: BTreeMap::from([("V".into(), v0)]),
            rules: vec![r_one],
            start: Some(ModelEndpoint {
                vertex: "V".into(),
                param_values: BTreeMap::new(),
            }),
            end: Some(ModelEndpoint {
                vertex: "V".into(),
                param_values: BTreeMap::new(),
            }),
            protocol: None,
            change_spec: ChangeSpec {
                name: "H".into(),
                coeff_domain: q,
                parameters: vec![],
                fixed: vec![],
                editable: vec![],
                provenance: Provenance::new(vec![orig("h")], vec![MathClause::G140F2]),
            },
            eval_condition: None,
            provenance: Provenance::new(vec![orig("unb")], vec![MathClause::G140F2]),
        })
        .unwrap();
        let out_unb = solve_path_task(&unbounded);
        assert!(matches!(
            out_unb.verdict,
            Verdict::Undetermined(SilenceReason::UnboundedSearchOutOfScope { .. })
        ));
    }

    #[test]
    fn path_review_regressions_m01_m02_m04() {
        let q = CoeffDomain::Q;
        let z = CoeffDomain::Z;

        // M-01: Z + IntegerPoints + nonlinear start_laws [x^2 - 2] at length 0 must be Undetermined
        let z_pres = Presentation {
            name: "ZPres".into(),
            coeff_domain: z.clone(),
            sorts: vec![SortDecl {
                name: "D".into(),
                rank: 1,
                coeff_domain: z.clone(),
                provenance: Some(orig("d")),
            }],
            phases: vec![PhaseDecl {
                name: "Idle".into(),
                coords: vec![CoordDecl::symbolic("x", "D")],
                state_laws: vec![],
                provenance: None,
            }],
            operations: vec![OperationDecl {
                name: "noop".into(),
                source_phase: "Idle".into(),
                target_phase: "Idle".into(),
                args: vec![],
                domain_laws: vec![],
                updates: BTreeMap::from([("x".into(), PolyExpr::state("x"))]),
                provenance: None,
            }],
            observations: vec![],
            provenance: Provenance::new(vec![orig("zp")], vec![MathClause::G140P5Dot2]),
        };
        let mut z_after = z_pres.clone();
        z_after.name = "ZPresAfter".into();
        let m01_path = PathSpec {
            name: "m01_z_nl_start_domain".into(),
            kind: PathKind::EnlargedProtocolExecutionPath,
            direction: MorphismDirection::TimeOrder,
            query_mode: PathQueryMode::Find,
            length: Some(0),
            vertices: BTreeMap::new(),
            rules: vec![],
            start: None,
            end: None,
            protocol: Some(ProtocolExecutionSpec {
                comparison: ComparisonPair {
                    before: z_pres,
                    after: z_after,
                    state_comparisons: vec![StateComparison {
                        after_phase: "Idle".into(),
                        before_phase: "Idle".into(),
                        map: BTreeMap::from([("x".into(), PolyExpr::state("x"))]),
                        provenance: None,
                    }],
                    word_translation: WordTranslation {
                        entries: vec![TranslatedWord {
                            after_operation: "noop".into(),
                            steps: vec![],
                            provenance: None,
                        }],
                    },
                },
                start_phase: "Idle".into(),
                start_laws: vec![StateLaw {
                    name: "x2_2".into(),
                    kind: LawKind::Representation,
                    polynomial: PolyExpr::pow(PolyExpr::state("x"), 2) - clit(&z, 2),
                    provenance: None,
                }],
                end_phase: "Idle".into(),
                end_laws: vec![],
                allowed_ops: vec!["noop".into()],
            }),
            change_spec: ChangeSpec {
                name: "H".into(),
                coeff_domain: z.clone(),
                parameters: vec![],
                fixed: vec![],
                editable: vec![],
                provenance: Provenance::new(vec![orig("h")], vec![MathClause::G140P5Dot2]),
            },
            eval_condition: Some(EvalCondition {
                name: "intpts".into(),
                evaluations: vec![],
                equations: vec![],
                invertibles: vec![],
                point_domain: PointDomain::IntegerPoints,
                provenance: Provenance::new(vec![orig("intpts")], vec![MathClause::G141D4]),
            }),
            provenance: Provenance::new(vec![orig("m01")], vec![MathClause::G140P5Dot2]),
        };
        // x^2 - 2 = 0 (Z, IntegerPoints) は補題 C.12 の mod 4 局所不能により厳密に Refuted。
        assert_eq!(
            solve_path_task(&CheckedPathTask::validate(m01_path.clone()).unwrap()).verdict,
            Verdict::Refuted
        );

        // 局所不能のない Hasse 反例 (x^2 - 17)(x^2 - 13)(x^2 - 221) = 0 は M-01 の通り Undetermined を維持。
        let x = PolyExpr::state("x");
        let hasse_expr = (PolyExpr::pow(x.clone(), 2) - clit(&z, 17))
            * (PolyExpr::pow(x.clone(), 2) - clit(&z, 13))
            * (PolyExpr::pow(x, 2) - clit(&z, 221));
        let mut m01_hasse = m01_path;
        m01_hasse.protocol.as_mut().unwrap().start_laws[0].polynomial = hasse_expr;
        assert!(matches!(
            solve_path_task(&CheckedPathTask::validate(m01_hasse).unwrap()).verdict,
            Verdict::Undetermined(SilenceReason::NonLinearRationalOrIntegerExistence {
                point_domain: PointDomain::IntegerPoints,
                ..
            })
        ));

        // M-02: Concatenate with free param `p` must NOT report composite_is_one_step: true
        // for rules whose updates/guards/invertibles only hold on a strict subset.
        let v_free = Presentation {
            name: "P".into(),
            coeff_domain: q.clone(),
            sorts: vec![SortDecl {
                name: "D".into(),
                rank: 1,
                coeff_domain: q.clone(),
                provenance: Some(orig("d")),
            }],
            phases: vec![PhaseDecl {
                name: "S".into(),
                coords: vec![CoordDecl::symbolic("x", "D")],
                state_laws: vec![],
                provenance: None,
            }],
            operations: vec![OperationDecl {
                name: "step".into(),
                source_phase: "S".into(),
                target_phase: "S".into(),
                args: vec![("u".into(), "D".into())],
                domain_laws: vec![],
                updates: BTreeMap::from([("x".into(), PolyExpr::state("x") + PolyExpr::arg("u"))]),
                provenance: None,
            }],
            observations: vec![],
            provenance: Provenance::new(vec![orig("vf")], vec![MathClause::G140F2]),
        };
        let id_m = StateMorphism {
            source: "P".into(),
            target: "P".into(),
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
                        arg_exprs: vec![PolyExpr::arg("u")],
                    }],
                    provenance: None,
                }],
            },
            provenance: None,
        };
        let r_inc1 = OneStepRule {
            name: "inc1".into(),
            from_vertex: "V".into(),
            to_vertex: "V".into(),
            param_guards: vec![],
            param_updates: BTreeMap::from([("p".into(), PolyExpr::param("p") + clit(&q, 1))]),
            morphism: id_m.clone(),
            eval_condition: None,
            provenance: None,
        };
        let r_narrow_upd = OneStepRule {
            name: "dbl".into(),
            from_vertex: "V".into(),
            to_vertex: "V".into(),
            param_guards: vec![],
            param_updates: BTreeMap::from([("p".into(), clit(&q, 2) * PolyExpr::param("p"))]),
            morphism: id_m.clone(),
            eval_condition: None,
            provenance: None,
        };
        let r_narrow_inv = OneStepRule {
            name: "inv_narrow".into(),
            from_vertex: "V".into(),
            to_vertex: "V".into(),
            param_guards: vec![],
            param_updates: BTreeMap::from([("p".into(), PolyExpr::param("p") + clit(&q, 2))]),
            morphism: id_m.clone(),
            eval_condition: Some(EvalCondition {
                name: "inv_p".into(),
                evaluations: vec![],
                equations: vec![],
                invertibles: vec![NamedPoly {
                    name: "p_nz".into(),
                    expr: PolyExpr::param("p"),
                    provenance: None,
                }],
                point_domain: PointDomain::AlgebraicClosure,
                provenance: Provenance::new(vec![orig("inv_p")], vec![MathClause::G140F2]),
            }),
            provenance: None,
        };
        let concat_free_false = PathSpec {
            name: "concat_free_false".into(),
            kind: PathKind::FixedProtocolChangePath,
            direction: MorphismDirection::StateMap,
            query_mode: PathQueryMode::Concatenate {
                first: vec!["inc1".into()],
                second: vec!["inc1".into()],
            },
            length: None,
            vertices: BTreeMap::from([("V".into(), v_free.clone())]),
            rules: vec![r_inc1.clone(), r_narrow_upd, r_narrow_inv],
            start: Some(ModelEndpoint {
                vertex: "V".into(),
                param_values: BTreeMap::new(),
            }),
            end: Some(ModelEndpoint {
                vertex: "V".into(),
                param_values: BTreeMap::new(),
            }),
            protocol: None,
            change_spec: ChangeSpec {
                name: "H".into(),
                coeff_domain: q.clone(),
                parameters: vec![ParamDecl {
                    name: "p".into(),
                    coeff_domain: q.clone(),
                    provenance: None,
                }],
                fixed: vec![],
                editable: vec![],
                provenance: Provenance::new(vec![orig("h")], vec![MathClause::G140F2]),
            },
            eval_condition: None,
            provenance: Provenance::new(vec![orig("m02f")], vec![MathClause::G140F2]),
        };
        let out_m02f = solve_path_task(&CheckedPathTask::validate(concat_free_false).unwrap());
        assert_eq!(out_m02f.verdict, Verdict::Established);
        assert_eq!(
            out_m02f.path().cloned().unwrap().valid_paths[0].composite_is_one_step,
            Some(false)
        );

        let r_global_add2 = OneStepRule {
            name: "add2".into(),
            from_vertex: "V".into(),
            to_vertex: "V".into(),
            param_guards: vec![],
            param_updates: BTreeMap::from([("p".into(), PolyExpr::param("p") + clit(&q, 2))]),
            morphism: id_m,
            eval_condition: None,
            provenance: None,
        };
        let concat_free_true = PathSpec {
            name: "concat_free_true".into(),
            kind: PathKind::FixedProtocolChangePath,
            direction: MorphismDirection::StateMap,
            query_mode: PathQueryMode::Concatenate {
                first: vec!["inc1".into()],
                second: vec!["inc1".into()],
            },
            length: None,
            vertices: BTreeMap::from([("V".into(), v_free)]),
            rules: vec![r_inc1, r_global_add2],
            start: Some(ModelEndpoint {
                vertex: "V".into(),
                param_values: BTreeMap::new(),
            }),
            end: Some(ModelEndpoint {
                vertex: "V".into(),
                param_values: BTreeMap::new(),
            }),
            protocol: None,
            change_spec: ChangeSpec {
                name: "H".into(),
                coeff_domain: q.clone(),
                parameters: vec![ParamDecl {
                    name: "p".into(),
                    coeff_domain: q.clone(),
                    provenance: None,
                }],
                fixed: vec![],
                editable: vec![],
                provenance: Provenance::new(vec![orig("h")], vec![MathClause::G140F2]),
            },
            eval_condition: None,
            provenance: Provenance::new(vec![orig("m02t")], vec![MathClause::G140F2]),
        };
        let out_m02t = solve_path_task(&CheckedPathTask::validate(concat_free_true).unwrap());
        assert_eq!(out_m02t.verdict, Verdict::Established);
        assert_eq!(
            out_m02t.path().cloned().unwrap().valid_paths[0].composite_is_one_step,
            Some(true)
        );

        // M-04: EnlargedProtocolExecutionPath narrowing free param `a` + parameter-free `before`
        let old_m04 = Presentation {
            name: "OldM04".into(),
            coeff_domain: q.clone(),
            sorts: vec![SortDecl {
                name: "D".into(),
                rank: 1,
                coeff_domain: q.clone(),
                provenance: Some(orig("d")),
            }],
            phases: vec![PhaseDecl {
                name: "Idle".into(),
                coords: vec![CoordDecl::symbolic("x", "D")],
                state_laws: vec![],
                provenance: None,
            }],
            operations: vec![OperationDecl {
                name: "apply".into(),
                source_phase: "Idle".into(),
                target_phase: "Idle".into(),
                args: vec![("u".into(), "D".into())],
                domain_laws: vec![],
                updates: BTreeMap::from([("x".into(), PolyExpr::state("x") + PolyExpr::arg("u"))]),
                provenance: None,
            }],
            observations: vec![],
            provenance: Provenance::new(vec![orig("om04")], vec![MathClause::G140P5Dot2]),
        };
        let mut after_m04 = old_m04.clone();
        after_m04.name = "AfterM04".into();
        after_m04.operations.push(OperationDecl {
            name: "noop".into(),
            source_phase: "Idle".into(),
            target_phase: "Idle".into(),
            args: vec![],
            domain_laws: vec![],
            updates: BTreeMap::from([("x".into(), PolyExpr::state("x"))]),
            provenance: None,
        });
        let m04_narrow = PathSpec {
            name: "m04_narrow_end_law".into(),
            kind: PathKind::EnlargedProtocolExecutionPath,
            direction: MorphismDirection::TimeOrder,
            query_mode: PathQueryMode::Find,
            length: Some(1),
            vertices: BTreeMap::new(),
            rules: vec![],
            start: None,
            end: None,
            protocol: Some(ProtocolExecutionSpec {
                comparison: ComparisonPair {
                    before: old_m04.clone(),
                    after: after_m04,
                    state_comparisons: vec![StateComparison {
                        after_phase: "Idle".into(),
                        before_phase: "Idle".into(),
                        map: BTreeMap::from([("x".into(), PolyExpr::state("x"))]),
                        provenance: None,
                    }],
                    word_translation: WordTranslation {
                        entries: vec![
                            TranslatedWord {
                                after_operation: "apply".into(),
                                steps: vec![TranslatedStep {
                                    before_operation: "apply".into(),
                                    arg_exprs: vec![PolyExpr::arg("u")],
                                }],
                                provenance: None,
                            },
                            TranslatedWord {
                                after_operation: "noop".into(),
                                steps: vec![],
                                provenance: None,
                            },
                        ],
                    },
                },
                start_phase: "Idle".into(),
                start_laws: vec![],
                end_phase: "Idle".into(),
                end_laws: vec![StateLaw {
                    name: "fix_a".into(),
                    kind: LawKind::Representation,
                    polynomial: PolyExpr::param("a") - clit(&q, 1),
                    provenance: None,
                }],
                allowed_ops: vec!["noop".into()],
            }),
            change_spec: ChangeSpec {
                name: "H".into(),
                coeff_domain: q.clone(),
                parameters: vec![ParamDecl {
                    name: "a".into(),
                    coeff_domain: q.clone(),
                    provenance: None,
                }],
                fixed: vec![],
                editable: vec![],
                provenance: Provenance::new(vec![orig("h")], vec![MathClause::G140P5Dot2]),
            },
            eval_condition: None,
            provenance: Provenance::new(vec![orig("m04n")], vec![MathClause::G140P5Dot2]),
        };
        let out_m04n = solve_path_task(&CheckedPathTask::validate(m04_narrow).unwrap());
        assert_eq!(out_m04n.verdict, Verdict::Established);
        let vp_m04 = &out_m04n.path().cloned().unwrap().valid_paths[0];
        assert!(vp_m04.reeval.matched);
        assert_eq!(
            vp_m04.parameter_assignments.get("a").map(String::as_str),
            Some("1")
        );

        let mut bad_before = old_m04;
        bad_before.operations[0].updates.insert(
            "x".into(),
            PolyExpr::state("x") + PolyExpr::param("a") * PolyExpr::arg("u"),
        );
        let mut bad_after = bad_before.clone();
        bad_after.name = "BadAfter".into();
        let m04_param_before = PathSpec {
            name: "m04_param_before".into(),
            kind: PathKind::EnlargedProtocolExecutionPath,
            direction: MorphismDirection::TimeOrder,
            query_mode: PathQueryMode::Find,
            length: Some(0),
            vertices: BTreeMap::new(),
            rules: vec![],
            start: None,
            end: None,
            protocol: Some(ProtocolExecutionSpec {
                comparison: ComparisonPair {
                    before: bad_before,
                    after: bad_after,
                    state_comparisons: vec![StateComparison {
                        after_phase: "Idle".into(),
                        before_phase: "Idle".into(),
                        map: BTreeMap::from([("x".into(), PolyExpr::state("x"))]),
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
                },
                start_phase: "Idle".into(),
                start_laws: vec![],
                end_phase: "Idle".into(),
                end_laws: vec![],
                allowed_ops: vec!["apply".into()],
            }),
            change_spec: ChangeSpec {
                name: "H".into(),
                coeff_domain: q,
                parameters: vec![ParamDecl {
                    name: "a".into(),
                    coeff_domain: CoeffDomain::Q,
                    provenance: None,
                }],
                fixed: vec![],
                editable: vec![],
                provenance: Provenance::new(vec![orig("h")], vec![MathClause::G140E1E2]),
            },
            eval_condition: None,
            provenance: Provenance::new(vec![orig("m04b")], vec![MathClause::G140E1E2]),
        };
        assert!(matches!(
            solve_path_task(&CheckedPathTask::validate(m04_param_before).unwrap()).verdict,
            Verdict::Undetermined(SilenceReason::ApplicabilityConditionNotMet { ref condition, .. })
                if condition == "before_presentation_must_be_parameter_free"
        ));
    }

    #[test]
    fn path_r02_r03_coupled_start_law_projection_and_z_fractional_subst() {
        let z = CoeffDomain::Z;
        let base_p = Presentation {
            name: "ZR03Old".into(),
            coeff_domain: z.clone(),
            sorts: vec![SortDecl {
                name: "D".into(),
                rank: 1,
                coeff_domain: z.clone(),
                provenance: Some(orig("d")),
            }],
            phases: vec![PhaseDecl {
                name: "Idle".into(),
                coords: vec![CoordDecl::symbolic("x", "D")],
                state_laws: vec![],
                provenance: None,
            }],
            operations: vec![OperationDecl {
                name: "noop".into(),
                source_phase: "Idle".into(),
                target_phase: "Idle".into(),
                args: vec![],
                domain_laws: vec![],
                updates: BTreeMap::from([("x".into(), PolyExpr::state("x"))]),
                provenance: None,
            }],
            observations: vec![],
            provenance: Provenance::new(vec![orig("zr03")], vec![MathClause::G140P5Dot2]),
        };
        let mut after_p = base_p.clone();
        after_p.name = "ZR03New".into();

        let spec = PathSpec {
            name: "r02_r03_coupled_z_frac".into(),
            kind: PathKind::EnlargedProtocolExecutionPath,
            direction: MorphismDirection::TimeOrder,
            query_mode: PathQueryMode::Find,
            length: Some(1),
            vertices: BTreeMap::new(),
            rules: vec![],
            start: None,
            end: None,
            protocol: Some(ProtocolExecutionSpec {
                comparison: ComparisonPair {
                    before: base_p,
                    after: after_p,
                    state_comparisons: vec![StateComparison {
                        after_phase: "Idle".into(),
                        before_phase: "Idle".into(),
                        map: BTreeMap::from([("x".into(), PolyExpr::state("x"))]),
                        provenance: None,
                    }],
                    word_translation: WordTranslation {
                        entries: vec![TranslatedWord {
                            after_operation: "noop".into(),
                            steps: vec![],
                            provenance: None,
                        }],
                    },
                },
                start_phase: "Idle".into(),
                start_laws: vec![
                    StateLaw {
                        name: "x1".into(),
                        kind: LawKind::Representation,
                        polynomial: PolyExpr::state("x") - clit(&z, 1),
                        provenance: None,
                    },
                    StateLaw {
                        name: "coupled_frac".into(),
                        kind: LawKind::Representation,
                        polynomial: clit(&z, 2) * PolyExpr::param("a") * PolyExpr::state("x")
                            - clit(&z, 1),
                        provenance: None,
                    },
                ],
                end_phase: "Idle".into(),
                end_laws: vec![],
                allowed_ops: vec!["noop".into()],
            }),
            change_spec: ChangeSpec {
                name: "H".into(),
                coeff_domain: z,
                parameters: vec![ParamDecl {
                    name: "a".into(),
                    coeff_domain: CoeffDomain::Z,
                    provenance: None,
                }],
                fixed: vec![],
                editable: vec![],
                provenance: Provenance::new(vec![orig("h")], vec![MathClause::G140P5Dot2]),
            },
            eval_condition: None,
            provenance: Provenance::new(vec![orig("r02r03")], vec![MathClause::G140P5Dot2]),
        };
        let out = solve_path_task(&CheckedPathTask::validate(spec).unwrap());
        assert_eq!(out.verdict, Verdict::Established, "out={out:?}");
        let vp = &out.path().cloned().unwrap().valid_paths[0];
        assert!(
            vp.free_parameters.is_empty(),
            "free={:?}",
            vp.free_parameters
        );
        assert_eq!(
            vp.parameter_assignments.get("a").map(String::as_str),
            Some("1/2")
        );
        assert!(vp.reeval.matched);
    }

    #[test]
    fn sort_rank_one_required_fails_closed() {
        let q = CoeffDomain::Q;
        let pres = |name: &str| Presentation {
            name: name.into(),
            coeff_domain: q.clone(),
            sorts: vec![SortDecl {
                name: "D".into(),
                rank: 2,
                coeff_domain: q.clone(),
                provenance: Some(orig("d")),
            }],
            phases: vec![PhaseDecl {
                name: "Idle".into(),
                coords: vec![CoordDecl::symbolic("x", "D")],
                state_laws: vec![],
                provenance: Some(orig("p")),
            }],
            operations: vec![OperationDecl {
                name: "noop".into(),
                source_phase: "Idle".into(),
                target_phase: "Idle".into(),
                args: vec![],
                domain_laws: vec![],
                updates: BTreeMap::from([("x".into(), PolyExpr::state("x"))]),
                provenance: None,
            }],
            observations: vec![ObservationDecl {
                name: "obs".into(),
                phase: "Idle".into(),
                components: vec![PolyExpr::state("x")],
                provenance: None,
            }],
            provenance: Provenance::new(vec![orig(name)], vec![MathClause::G140F1]),
        };
        let before = pres("BeforeR2");
        let after = pres("AfterR2");
        let comparison = StateMorphism {
            source: "AfterR2".into(),
            target: "BeforeR2".into(),
            state_comparisons: vec![StateComparison {
                after_phase: "Idle".into(),
                before_phase: "Idle".into(),
                map: BTreeMap::from([("x".into(), PolyExpr::state("x"))]),
                provenance: None,
            }],
            word_translation: WordTranslation {
                entries: vec![TranslatedWord {
                    after_operation: "noop".into(),
                    steps: vec![TranslatedStep {
                        before_operation: "noop".into(),
                        arg_exprs: vec![],
                    }],
                    provenance: None,
                }],
            },
            provenance: None,
        }
        .to_comparison_pair(&after, &before);
        let spec = PathSpec {
            name: "rank2".into(),
            kind: PathKind::EnlargedProtocolExecutionPath,
            direction: MorphismDirection::TimeOrder,
            query_mode: PathQueryMode::Find,
            length: Some(1),
            vertices: BTreeMap::new(),
            rules: vec![],
            start: None,
            end: None,
            protocol: Some(ProtocolExecutionSpec {
                comparison,
                start_phase: "Idle".into(),
                start_laws: vec![],
                end_phase: "Idle".into(),
                end_laws: vec![],
                allowed_ops: vec!["noop".into()],
            }),
            change_spec: ChangeSpec {
                name: "H".into(),
                coeff_domain: q,
                parameters: vec![],
                fixed: vec![],
                editable: vec![],
                provenance: Provenance::new(vec![orig("h")], vec![MathClause::G140F1]),
            },
            eval_condition: None,
            provenance: Provenance::new(vec![orig("r2")], vec![MathClause::G140F1]),
        };
        let out = solve_path_task(&CheckedPathTask::validate(spec).unwrap());
        assert!(matches!(
            out.verdict,
            Verdict::Undetermined(SilenceReason::ApplicabilityConditionNotMet { ref condition, .. })
                if condition == "sort_rank_one_required"
        ));
    }

    #[test]
    fn z_points_unit_invertible_universal_ring_open_silence_and_free_params() {
        let run_single_param_path = |domain: CoeffDomain,
                                     obs_after: PolyExpr,
                                     params: Vec<&str>,
                                     eval_cond: EvalCondition| {
            let pres = |name: &str, obs: PolyExpr| Presentation {
                name: name.into(),
                coeff_domain: domain.clone(),
                sorts: vec![SortDecl {
                    name: "D".into(),
                    rank: 1,
                    coeff_domain: domain.clone(),
                    provenance: Some(orig("d")),
                }],
                phases: vec![PhaseDecl {
                    name: "Idle".into(),
                    coords: vec![CoordDecl::symbolic("x", "D")],
                    state_laws: vec![],
                    provenance: Some(orig("p")),
                }],
                operations: vec![OperationDecl {
                    name: "noop".into(),
                    source_phase: "Idle".into(),
                    target_phase: "Idle".into(),
                    args: vec![],
                    domain_laws: vec![],
                    updates: BTreeMap::from([("x".into(), PolyExpr::state("x"))]),
                    provenance: None,
                }],
                observations: vec![ObservationDecl {
                    name: "obs".into(),
                    phase: "Idle".into(),
                    components: vec![obs],
                    provenance: None,
                }],
                provenance: Provenance::new(vec![orig(name)], vec![MathClause::G140F1]),
            };
            let before = pres("Before", PolyExpr::state("x"));
            let after = pres("After", obs_after);
            let comparison = StateMorphism {
                source: "After".into(),
                target: "Before".into(),
                state_comparisons: vec![StateComparison {
                    after_phase: "Idle".into(),
                    before_phase: "Idle".into(),
                    map: BTreeMap::from([("x".into(), PolyExpr::state("x"))]),
                    provenance: None,
                }],
                word_translation: WordTranslation {
                    entries: vec![TranslatedWord {
                        after_operation: "noop".into(),
                        steps: vec![TranslatedStep {
                            before_operation: "noop".into(),
                            arg_exprs: vec![],
                        }],
                        provenance: None,
                    }],
                },
                provenance: None,
            }
            .to_comparison_pair(&after, &before);
            let spec = PathSpec {
                name: "param_path".into(),
                kind: PathKind::EnlargedProtocolExecutionPath,
                direction: MorphismDirection::TimeOrder,
                query_mode: PathQueryMode::Find,
                length: Some(1),
                vertices: BTreeMap::new(),
                rules: vec![],
                start: None,
                end: None,
                protocol: Some(ProtocolExecutionSpec {
                    comparison,
                    start_phase: "Idle".into(),
                    start_laws: vec![],
                    end_phase: "Idle".into(),
                    end_laws: vec![],
                    allowed_ops: vec!["noop".into()],
                }),
                change_spec: ChangeSpec {
                    name: "H".into(),
                    coeff_domain: domain.clone(),
                    parameters: params
                        .into_iter()
                        .map(|p| ParamDecl {
                            name: p.into(),
                            coeff_domain: domain.clone(),
                            provenance: None,
                        })
                        .collect(),
                    fixed: vec![],
                    editable: vec![],
                    provenance: Provenance::new(vec![orig("h")], vec![MathClause::G140F1]),
                },
                eval_condition: Some(eval_cond),
                provenance: Provenance::new(vec![orig("t")], vec![MathClause::G140F1]),
            };
            solve_path_task(&CheckedPathTask::validate(spec).unwrap())
        };

        // 1. Z_points + open D(k): 2*k - 2 = 0 => k = 1 in Z^x => Established; 2*k - 4 = 0 => k = 2 not in Z^x => Refuted.
        let z = CoeffDomain::Z;
        let z_open = EvalCondition {
            name: "d_k".into(),
            evaluations: vec![],
            equations: vec![],
            invertibles: vec![NamedPoly {
                name: "inv_k".into(),
                expr: PolyExpr::param("k"),
                provenance: None,
            }],
            point_domain: PointDomain::IntegerPoints,
            provenance: Provenance::new(vec![orig("ev")], vec![MathClause::G141D4]),
        };
        let out_z_ok = run_single_param_path(
            z.clone(),
            PolyExpr::state("x")
                + (clit(&z, 2) * PolyExpr::param("k") - clit(&z, 2)) * PolyExpr::state("x"),
            vec!["k"],
            z_open.clone(),
        );
        assert_eq!(
            out_z_ok.verdict,
            Verdict::Established,
            "out_z_ok={out_z_ok:?}"
        );
        let vp_z = &out_z_ok.path().unwrap().valid_paths[0];
        assert_eq!(
            vp_z.parameter_assignments.get("k").map(String::as_str),
            Some("1")
        );
        assert!(vp_z.reeval.matched);

        let out_z_bad = run_single_param_path(
            z.clone(),
            PolyExpr::state("x")
                + (clit(&z, 2) * PolyExpr::param("k") - clit(&z, 4)) * PolyExpr::state("x"),
            vec!["k"],
            z_open,
        );
        assert_eq!(
            out_z_bad.verdict,
            Verdict::Refuted,
            "out_z_bad={out_z_bad:?}"
        );

        // 2. UniversalRing with non-empty invertibles fails closed with `universal_ring_closed_equations_only`.
        let q = CoeffDomain::Q;
        let out_ur_open = run_single_param_path(
            q.clone(),
            PolyExpr::state("x") + (PolyExpr::param("k") - clit(&q, 1)) * PolyExpr::state("x"),
            vec!["k"],
            EvalCondition {
                name: "ur_open".into(),
                evaluations: vec![],
                equations: vec![],
                invertibles: vec![NamedPoly {
                    name: "inv_k".into(),
                    expr: PolyExpr::param("k"),
                    provenance: None,
                }],
                point_domain: PointDomain::UniversalRing,
                provenance: Provenance::new(vec![orig("ev_ur")], vec![MathClause::G141D1]),
            },
        );
        assert!(matches!(
            out_ur_open.verdict,
            Verdict::Undetermined(SilenceReason::ApplicabilityConditionNotMet { ref condition, .. })
                if condition == "universal_ring_closed_equations_only"
        ));

        // 3. Nonlinear constraint k^2 + 1 = 0 excludes `k` from `free_parameters` while keeping `free_p`.
        let out_free = run_single_param_path(
            q.clone(),
            PolyExpr::state("x")
                + (PolyExpr::pow(PolyExpr::param("k"), 2) + clit(&q, 1)) * PolyExpr::state("x"),
            vec!["k", "free_p"],
            EvalCondition {
                name: "closure".into(),
                evaluations: vec![],
                equations: vec![],
                invertibles: vec![],
                point_domain: PointDomain::AlgebraicClosure,
                provenance: Provenance::new(vec![orig("ev_cl")], vec![MathClause::G140G2]),
            },
        );
        assert_eq!(
            out_free.verdict,
            Verdict::Established,
            "out_free={out_free:?}"
        );
        let vp_free = &out_free.path().unwrap().valid_paths[0];
        assert_eq!(vp_free.free_parameters, vec!["free_p".to_owned()]);
    }

    #[test]
    fn nilpotent_quotient_reeval_and_geometric_cover() {
        let q = CoeffDomain::Q;
        let k2p1 = PolyExpr::pow(PolyExpr::param("k"), 2) + clit(&q, 1);
        let before = Presentation {
            name: "NilpBefore".into(),
            coeff_domain: q.clone(),
            sorts: vec![SortDecl {
                name: "D".into(),
                rank: 1,
                coeff_domain: q.clone(),
                provenance: Some(orig("d")),
            }],
            phases: vec![PhaseDecl {
                name: "Active".into(),
                coords: vec![CoordDecl::symbolic("x", "D")],
                state_laws: vec![],
                provenance: Some(orig("p")),
            }],
            operations: vec![OperationDecl {
                name: "apply".into(),
                source_phase: "Active".into(),
                target_phase: "Active".into(),
                args: vec![("u".into(), "D".into())],
                domain_laws: vec![],
                updates: BTreeMap::from([("x".into(), PolyExpr::state("x") + PolyExpr::arg("u"))]),
                provenance: None,
            }],
            observations: vec![ObservationDecl {
                name: "read".into(),
                phase: "Active".into(),
                components: vec![PolyExpr::state("x")],
                provenance: None,
            }],
            provenance: Provenance::new(vec![orig("b")], vec![MathClause::G140F1]),
        };
        let after = Presentation {
            name: "NilpAfter".into(),
            coeff_domain: q.clone(),
            sorts: vec![SortDecl {
                name: "D".into(),
                rank: 1,
                coeff_domain: q.clone(),
                provenance: Some(orig("d2")),
            }],
            phases: vec![PhaseDecl {
                name: "Active".into(),
                coords: vec![CoordDecl::symbolic("x", "D"), CoordDecl::symbolic("y", "D")],
                state_laws: vec![StateLaw {
                    name: "k_y_zero".into(),
                    kind: LawKind::Representation,
                    polynomial: PolyExpr::param("k") * PolyExpr::state("y"),
                    provenance: None,
                }],
                provenance: Some(orig("p2")),
            }],
            operations: vec![OperationDecl {
                name: "apply".into(),
                source_phase: "Active".into(),
                target_phase: "Active".into(),
                args: vec![("u".into(), "D".into())],
                domain_laws: vec![],
                updates: BTreeMap::from([
                    (
                        "x".into(),
                        PolyExpr::state("x") + PolyExpr::arg("u") + PolyExpr::pow(k2p1.clone(), 2),
                    ),
                    ("y".into(), PolyExpr::state("y")),
                ]),
                provenance: None,
            }],
            observations: vec![ObservationDecl {
                name: "read".into(),
                phase: "Active".into(),
                components: vec![
                    PolyExpr::state("x") + PolyExpr::state("y") + k2p1 * PolyExpr::state("x"),
                ],
                provenance: None,
            }],
            provenance: Provenance::new(vec![orig("a")], vec![MathClause::G140F1]),
        };
        let comparison = StateMorphism {
            source: "NilpAfter".into(),
            target: "NilpBefore".into(),
            state_comparisons: vec![StateComparison {
                after_phase: "Active".into(),
                before_phase: "Active".into(),
                map: BTreeMap::from([("x".into(), PolyExpr::state("x"))]),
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
        .to_comparison_pair(&after, &before);
        let spec = PathSpec {
            name: "nilp_reeval".into(),
            kind: PathKind::EnlargedProtocolExecutionPath,
            direction: MorphismDirection::TimeOrder,
            query_mode: PathQueryMode::Find,
            length: Some(1),
            vertices: BTreeMap::new(),
            rules: vec![],
            start: None,
            end: None,
            protocol: Some(ProtocolExecutionSpec {
                comparison,
                start_phase: "Active".into(),
                start_laws: vec![],
                end_phase: "Active".into(),
                end_laws: vec![],
                allowed_ops: vec!["apply".into()],
            }),
            change_spec: ChangeSpec {
                name: "H_nilp".into(),
                coeff_domain: q,
                parameters: vec![ParamDecl {
                    name: "k".into(),
                    coeff_domain: CoeffDomain::Q,
                    provenance: None,
                }],
                fixed: vec![],
                editable: vec![],
                provenance: Provenance::new(vec![orig("h")], vec![MathClause::G140G2]),
            },
            eval_condition: Some(EvalCondition {
                name: "closure".into(),
                evaluations: vec![],
                equations: vec![],
                invertibles: vec![],
                point_domain: PointDomain::AlgebraicClosure,
                provenance: Provenance::new(vec![orig("ev")], vec![MathClause::G140G2]),
            }),
            provenance: Provenance::new(vec![orig("np")], vec![MathClause::G140G2]),
        };
        let out = solve_path_task(&CheckedPathTask::validate(spec).unwrap());
        assert_eq!(out.verdict, Verdict::Established, "out={out:?}");
        let vp = &out.path().unwrap().valid_paths[0];
        assert!(vp.parameter_assignments.is_empty());
        assert!(vp.free_parameters.is_empty());
        assert!(
            vp.reeval.checked && vp.reeval.matched,
            "reeval={:?}",
            vp.reeval
        );
    }

    #[test]
    fn quotient_implicit_open_silence_and_rational_multistratum_fallback() {
        let q = CoeffDomain::Q;
        let mk_before = || Presentation {
            name: "QBefore".into(),
            coeff_domain: q.clone(),
            sorts: vec![SortDecl {
                name: "D".into(),
                rank: 1,
                coeff_domain: q.clone(),
                provenance: Some(orig("d")),
            }],
            phases: vec![PhaseDecl {
                name: "Active".into(),
                coords: vec![CoordDecl::symbolic("x", "D")],
                state_laws: vec![],
                provenance: Some(orig("p")),
            }],
            operations: vec![OperationDecl {
                name: "apply".into(),
                source_phase: "Active".into(),
                target_phase: "Active".into(),
                args: vec![("u".into(), "D".into())],
                domain_laws: vec![],
                updates: BTreeMap::from([("x".into(), PolyExpr::state("x") + PolyExpr::arg("u"))]),
                provenance: None,
            }],
            observations: vec![ObservationDecl {
                name: "read".into(),
                phase: "Active".into(),
                components: vec![PolyExpr::state("x")],
                provenance: None,
            }],
            provenance: Provenance::new(vec![orig("b")], vec![MathClause::G141D5]),
        };
        let mk_path =
            |after: Presentation, params: Vec<&str>, eval_condition: Option<EvalCondition>| {
                let before = mk_before();
                let comparison = StateMorphism {
                    source: after.name.clone(),
                    target: before.name.clone(),
                    state_comparisons: vec![StateComparison {
                        after_phase: "Active".into(),
                        before_phase: "Active".into(),
                        map: BTreeMap::from([("x".into(), PolyExpr::state("x"))]),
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
                .to_comparison_pair(&after, &before);
                let spec = PathSpec {
                    name: "q_path".into(),
                    kind: PathKind::EnlargedProtocolExecutionPath,
                    direction: MorphismDirection::TimeOrder,
                    query_mode: PathQueryMode::Find,
                    length: Some(1),
                    vertices: BTreeMap::new(),
                    rules: vec![],
                    start: None,
                    end: None,
                    protocol: Some(ProtocolExecutionSpec {
                        comparison,
                        start_phase: "Active".into(),
                        start_laws: vec![],
                        end_phase: "Active".into(),
                        end_laws: vec![],
                        allowed_ops: vec!["apply".into()],
                    }),
                    change_spec: ChangeSpec {
                        name: "H".into(),
                        coeff_domain: q.clone(),
                        parameters: params
                            .into_iter()
                            .map(|p| ParamDecl {
                                name: p.into(),
                                coeff_domain: CoeffDomain::Q,
                                provenance: None,
                            })
                            .collect(),
                        fixed: vec![],
                        editable: vec![],
                        provenance: Provenance::new(vec![orig("h")], vec![MathClause::G141D5]),
                    },
                    eval_condition,
                    provenance: Provenance::new(vec![orig("t")], vec![MathClause::G141D5]),
                };
                solve_path_task(&CheckedPathTask::validate(spec).unwrap())
            };

        // Case A: SingleOpenQuot (`a*y = 0, read = x + y` => implicit open D(a)).
        let after_open = Presentation {
            name: "SingleOpenQuot".into(),
            coeff_domain: q.clone(),
            sorts: vec![SortDecl {
                name: "D".into(),
                rank: 1,
                coeff_domain: q.clone(),
                provenance: Some(orig("d2")),
            }],
            phases: vec![PhaseDecl {
                name: "Active".into(),
                coords: vec![CoordDecl::symbolic("x", "D"), CoordDecl::symbolic("y", "D")],
                state_laws: vec![StateLaw {
                    name: "ay_zero".into(),
                    kind: LawKind::Representation,
                    polynomial: PolyExpr::param("a") * PolyExpr::state("y"),
                    provenance: None,
                }],
                provenance: Some(orig("p2")),
            }],
            operations: vec![OperationDecl {
                name: "apply".into(),
                source_phase: "Active".into(),
                target_phase: "Active".into(),
                args: vec![("u".into(), "D".into())],
                domain_laws: vec![],
                updates: BTreeMap::from([
                    ("x".into(), PolyExpr::state("x") + PolyExpr::arg("u")),
                    ("y".into(), PolyExpr::state("y")),
                ]),
                provenance: None,
            }],
            observations: vec![ObservationDecl {
                name: "read".into(),
                phase: "Active".into(),
                components: vec![PolyExpr::state("x") + PolyExpr::state("y")],
                provenance: None,
            }],
            provenance: Provenance::new(vec![orig("ao")], vec![MathClause::G141D5]),
        };
        let out_no_eval = mk_path(after_open.clone(), vec!["a"], None);
        assert!(matches!(
            out_no_eval.verdict,
            Verdict::Undetermined(SilenceReason::QuotientIdealOutOfScope { .. })
        ));
        assert!(
            out_no_eval
                .applicability
                .iter()
                .any(|c| c.condition == "no_unreported_open_condition" && !c.satisfied),
            "checks={:?}",
            out_no_eval.applicability
        );

        let out_with_da = mk_path(
            after_open,
            vec!["a"],
            Some(EvalCondition {
                name: "d_a".into(),
                evaluations: vec![],
                equations: vec![],
                invertibles: vec![NamedPoly {
                    name: "inv_a".into(),
                    expr: PolyExpr::param("a"),
                    provenance: None,
                }],
                point_domain: PointDomain::AlgebraicClosure,
                provenance: Provenance::new(vec![orig("ev_da")], vec![MathClause::G141D5]),
            }),
        );
        assert_eq!(
            out_with_da.verdict,
            Verdict::Established,
            "out={out_with_da:?}"
        );
        assert!(out_with_da.path().unwrap().valid_paths[0].reeval.matched);

        // Case B: MultiStratumQ over `RationalPoints` skips nonlinear head stratum V(k^2+1, a)
        // and succeeds on second stratum V(a-1) ∩ D(k^2+1).
        let k2p1 = PolyExpr::pow(PolyExpr::param("k"), 2) + clit(&q, 1);
        let after_multi = Presentation {
            name: "MultiStratumQ".into(),
            coeff_domain: q.clone(),
            sorts: vec![SortDecl {
                name: "D".into(),
                rank: 1,
                coeff_domain: q.clone(),
                provenance: Some(orig("d3")),
            }],
            phases: vec![PhaseDecl {
                name: "Active".into(),
                coords: vec![CoordDecl::symbolic("x", "D"), CoordDecl::symbolic("y", "D")],
                state_laws: vec![StateLaw {
                    name: "k2p1_y".into(),
                    kind: LawKind::Representation,
                    polynomial: k2p1.clone() * PolyExpr::state("y"),
                    provenance: None,
                }],
                provenance: Some(orig("p3")),
            }],
            operations: vec![OperationDecl {
                name: "apply".into(),
                source_phase: "Active".into(),
                target_phase: "Active".into(),
                args: vec![("u".into(), "D".into())],
                domain_laws: vec![],
                updates: BTreeMap::from([
                    ("x".into(), PolyExpr::state("x") + PolyExpr::arg("u")),
                    ("y".into(), PolyExpr::state("y")),
                ]),
                provenance: None,
            }],
            observations: vec![ObservationDecl {
                name: "read".into(),
                phase: "Active".into(),
                components: vec![
                    PolyExpr::state("x")
                        + PolyExpr::param("a") * PolyExpr::state("y")
                        + k2p1 * (PolyExpr::param("a") - clit(&q, 1)),
                ],
                provenance: None,
            }],
            provenance: Provenance::new(vec![orig("am")], vec![MathClause::G141D5]),
        };
        let out_multi = mk_path(
            after_multi,
            vec!["a", "k"],
            Some(EvalCondition {
                name: "q_pts".into(),
                evaluations: vec![],
                equations: vec![],
                invertibles: vec![],
                point_domain: PointDomain::RationalPoints,
                provenance: Provenance::new(vec![orig("ev_q")], vec![MathClause::G141D5]),
            }),
        );
        assert_eq!(out_multi.verdict, Verdict::Established, "out={out_multi:?}");
        let vp_m = &out_multi.path().unwrap().valid_paths[0];
        assert_eq!(
            vp_m.parameter_assignments.get("a").map(String::as_str),
            Some("1")
        );
        assert!(vp_m.reeval.matched);
    }
}
