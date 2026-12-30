//! AAT 第24章 問題24.8・補題24.2(1)：有限制御区分多項式操作の昇鎖・記号引数・双対数・上限テスト。

use crate::common::{lit_for, sample_prov, sv as pv};
use archsig_shigure::ir::result::{SilenceReason, Verdict};
use archsig_shigure::ir::safe_scheme::{
    SafeSchemeControlLocationSpec, SafeSchemeControlTransitionSpec, SafeSchemeDualStateSpec,
    SafeSchemeInitialStateSpec, SafeSchemeLawSpec, SafeSchemeTaskSpec, validate_safe_scheme_task,
};
use archsig_shigure::ir::term::{CoeffDomain, PolyExpr};
use archsig_shigure::limits::{ShigureLimits, with_active_limits};
use archsig_shigure::solver::solve_safe_scheme_task;
use num_bigint::BigUint;
use std::collections::BTreeMap;

fn pa(s: &str) -> PolyExpr {
    PolyExpr::ArgVar(s.to_owned())
}

#[test]
fn finite_control_multi_location_established_and_counterexample_across_q_z_fp5() {
    for domain in [
        CoeffDomain::Q,
        CoeffDomain::Z,
        CoeffDomain::Fp(BigUint::from(5u32)),
    ] {
        // Draft --(confirm)--> Confirmed --(ship)--> Shipped --(settle)--> Settled
        // Only Settled requires balance - expected == 0 (i.e. unpaid == 0), while Draft allows adjustment!
        // Safe machine: `confirm` sets total' = total, `pay` sets paid' = total, `settle` moves Confirmed -> Settled with settled law total - paid == 0.
        let one = PolyExpr::Const(lit_for(&domain, 1));
        let ok_spec = SafeSchemeTaskSpec {
            name: format!("ControlSafe_{domain}"),
            coeff_domain: domain.clone(),
            provenance: sample_prov(),
            vars: vec!["total".into(), "paid".into()],
            laws: vec![],
            operations: vec![],
            control_locations: vec![
                SafeSchemeControlLocationSpec {
                    id: "Draft".into(),
                    laws: vec![],
                },
                SafeSchemeControlLocationSpec {
                    id: "Paid".into(),
                    laws: vec![],
                },
                SafeSchemeControlLocationSpec {
                    id: "Settled".into(),
                    laws: vec![SafeSchemeLawSpec {
                        name: "balanced".into(),
                        poly: PolyExpr::Sub(
                            std::sync::Arc::new(pv("total")),
                            std::sync::Arc::new(pv("paid")),
                        ),
                    }],
                },
            ],
            control_transitions: vec![
                SafeSchemeControlTransitionSpec {
                    name: "bump".into(),
                    from_location: "Draft".into(),
                    to_location: "Draft".into(),
                    arg_vars: vec![],
                    updates: BTreeMap::from([
                        (
                            "total".into(),
                            PolyExpr::Add(
                                std::sync::Arc::new(pv("total")),
                                std::sync::Arc::new(one.clone()),
                            ),
                        ),
                        ("paid".into(), pv("paid")),
                    ]),
                },
                SafeSchemeControlTransitionSpec {
                    name: "pay_full".into(),
                    from_location: "Draft".into(),
                    to_location: "Paid".into(),
                    arg_vars: vec![],
                    updates: BTreeMap::from([
                        ("total".into(), pv("total")),
                        ("paid".into(), pv("total")),
                    ]),
                },
                SafeSchemeControlTransitionSpec {
                    name: "settle".into(),
                    from_location: "Paid".into(),
                    to_location: "Settled".into(),
                    arg_vars: vec![],
                    updates: BTreeMap::from([
                        ("total".into(), pv("total")),
                        ("paid".into(), pv("paid")),
                    ]),
                },
            ],
            initial_states: vec![SafeSchemeInitialStateSpec {
                id: "s0".into(),
                control_location: Some("Draft".into()),
                values: BTreeMap::from([
                    ("total".into(), lit_for(&domain, 10)),
                    ("paid".into(), lit_for(&domain, 0)),
                ]),
            }],
            dual_states: vec![],
            unobserved_slots: vec![],
        };
        let checked_ok = validate_safe_scheme_task(ok_spec).unwrap();
        let out_ok = solve_safe_scheme_task(&checked_ok);
        assert_eq!(
            out_ok.verdict,
            Verdict::Established,
            "domain={domain}: {out_ok:?}"
        );
        let d_ok = out_ok.safe_scheme().unwrap();
        assert!(d_ok.reevaluation.matched);
        assert!(d_ok.closure_identities.iter().all(|c| c.verified));
        assert_eq!(d_ok.control_location_count, Some(3));
        assert_eq!(d_ok.control_transition_count, Some(3));

        // Broken 3-step transition: Draft -> Confirmed -> Shipped -> Settled where `confirm` under-pays by 1.
        let bad_spec = SafeSchemeTaskSpec {
            name: format!("ControlBroken_{domain}"),
            coeff_domain: domain.clone(),
            provenance: sample_prov(),
            vars: vec!["x".into(), "y".into()],
            laws: vec![],
            operations: vec![],
            control_locations: vec![
                SafeSchemeControlLocationSpec {
                    id: "Draft".into(),
                    laws: vec![],
                },
                SafeSchemeControlLocationSpec {
                    id: "Confirmed".into(),
                    laws: vec![],
                },
                SafeSchemeControlLocationSpec {
                    id: "Shipped".into(),
                    laws: vec![],
                },
                SafeSchemeControlLocationSpec {
                    id: "Settled".into(),
                    laws: vec![SafeSchemeLawSpec {
                        name: "zero_y".into(),
                        poly: pv("y"),
                    }],
                },
            ],
            control_transitions: vec![
                SafeSchemeControlTransitionSpec {
                    name: "confirm".into(),
                    from_location: "Draft".into(),
                    to_location: "Confirmed".into(),
                    arg_vars: vec![],
                    updates: BTreeMap::from([
                        (
                            "x".into(),
                            PolyExpr::Add(
                                std::sync::Arc::new(pv("x")),
                                std::sync::Arc::new(one.clone()),
                            ),
                        ),
                        ("y".into(), pv("y")),
                    ]),
                },
                SafeSchemeControlTransitionSpec {
                    name: "ship".into(),
                    from_location: "Confirmed".into(),
                    to_location: "Shipped".into(),
                    arg_vars: vec![],
                    updates: BTreeMap::from([
                        ("x".into(), pv("x")),
                        (
                            "y".into(),
                            PolyExpr::Add(
                                std::sync::Arc::new(pv("y")),
                                std::sync::Arc::new(one.clone()),
                            ),
                        ),
                    ]),
                },
                SafeSchemeControlTransitionSpec {
                    name: "settle".into(),
                    from_location: "Shipped".into(),
                    to_location: "Settled".into(),
                    arg_vars: vec![],
                    updates: BTreeMap::from([("x".into(), pv("x")), ("y".into(), pv("y"))]),
                },
            ],
            initial_states: vec![SafeSchemeInitialStateSpec {
                id: "ord0".into(),
                control_location: Some("Draft".into()),
                values: BTreeMap::from([
                    ("x".into(), lit_for(&domain, 0)),
                    ("y".into(), lit_for(&domain, 0)),
                ]),
            }],
            dual_states: vec![],
            unobserved_slots: vec![],
        };
        let checked_bad = validate_safe_scheme_task(bad_spec).unwrap();
        let out_bad = solve_safe_scheme_task(&checked_bad);
        assert_eq!(out_bad.verdict, Verdict::Refuted);
        let d_bad = out_bad.safe_scheme().unwrap();
        assert_eq!(d_bad.stabilizing_word_length, 3);
        let st_bad = &d_bad.initial_state_results[0];
        assert_eq!(
            st_bad.counterexample_word.as_deref(),
            Some(&["confirm".into(), "ship".into(), "settle".into()][..])
        );
        assert_eq!(st_bad.reached_control_location.as_deref(), Some("Settled"));
        assert!(st_bad.verified);
        assert!(d_bad.reevaluation.matched);
    }
}

#[test]
fn finite_control_symbolic_args_dual_probe_and_enum_limit() {
    // 1. Symbolic argument preservation vs violation with witness extraction
    let sym_ok = SafeSchemeTaskSpec {
        name: "SymSafe".into(),
        coeff_domain: CoeffDomain::Q,
        provenance: sample_prov(),
        vars: vec!["bal".into(), "tot".into()],
        laws: vec![],
        operations: vec![],
        control_locations: vec![SafeSchemeControlLocationSpec {
            id: "Active".into(),
            laws: vec![SafeSchemeLawSpec {
                name: "inv".into(),
                poly: PolyExpr::Sub(
                    std::sync::Arc::new(pv("bal")),
                    std::sync::Arc::new(pv("tot")),
                ),
            }],
        }],
        control_transitions: vec![SafeSchemeControlTransitionSpec {
            name: "deposit".into(),
            from_location: "Active".into(),
            to_location: "Active".into(),
            arg_vars: vec!["u".into()],
            updates: BTreeMap::from([
                (
                    "bal".into(),
                    PolyExpr::Add(std::sync::Arc::new(pv("bal")), std::sync::Arc::new(pa("u"))),
                ),
                (
                    "tot".into(),
                    PolyExpr::Add(std::sync::Arc::new(pv("tot")), std::sync::Arc::new(pa("u"))),
                ),
            ]),
        }],
        initial_states: vec![SafeSchemeInitialStateSpec {
            id: "a1".into(),
            control_location: Some("Active".into()),
            values: BTreeMap::from([
                ("bal".into(), lit_for(&CoeffDomain::Q, 5)),
                ("tot".into(), lit_for(&CoeffDomain::Q, 5)),
            ]),
        }],
        dual_states: vec![],
        unobserved_slots: vec![],
    };
    let out_sym_ok = solve_safe_scheme_task(&validate_safe_scheme_task(sym_ok).unwrap());
    assert_eq!(out_sym_ok.verdict, Verdict::Established);
    assert!(out_sym_ok.safe_scheme().unwrap().reevaluation.matched);

    let sym_bad = SafeSchemeTaskSpec {
        name: "SymBad".into(),
        coeff_domain: CoeffDomain::Q,
        provenance: sample_prov(),
        vars: vec!["x".into()],
        laws: vec![],
        operations: vec![],
        control_locations: vec![SafeSchemeControlLocationSpec {
            id: "Open".into(),
            laws: vec![SafeSchemeLawSpec {
                name: "zero".into(),
                poly: pv("x"),
            }],
        }],
        control_transitions: vec![SafeSchemeControlTransitionSpec {
            name: "add".into(),
            from_location: "Open".into(),
            to_location: "Open".into(),
            arg_vars: vec!["u".into()],
            updates: BTreeMap::from([(
                "x".into(),
                PolyExpr::Add(std::sync::Arc::new(pv("x")), std::sync::Arc::new(pa("u"))),
            )]),
        }],
        initial_states: vec![SafeSchemeInitialStateSpec {
            id: "s0".into(),
            control_location: Some("Open".into()),
            values: BTreeMap::from([("x".into(), lit_for(&CoeffDomain::Q, 0))]),
        }],
        dual_states: vec![],
        unobserved_slots: vec![],
    };
    let out_sym_bad = solve_safe_scheme_task(&validate_safe_scheme_task(sym_bad).unwrap());
    assert_eq!(out_sym_bad.verdict, Verdict::Refuted);
    let st = &out_sym_bad.safe_scheme().unwrap().initial_state_results[0];
    assert!(st.verified);
    let args = st.counterexample_args.as_ref().expect("peeled arg witness");
    assert_eq!(args.len(), 1);
    assert_ne!(args[0].get("u").map(String::as_str), Some("0"));

    // 2. Dual-number probe preserved without radical reduction across transition
    let dual_task = SafeSchemeTaskSpec {
        name: "DualControl".into(),
        coeff_domain: CoeffDomain::Q,
        provenance: sample_prov(),
        vars: vec!["x".into()],
        laws: vec![],
        operations: vec![],
        control_locations: vec![
            SafeSchemeControlLocationSpec {
                id: "Init".into(),
                laws: vec![],
            },
            SafeSchemeControlLocationSpec {
                id: "Done".into(),
                laws: vec![SafeSchemeLawSpec {
                    name: "sq".into(),
                    poly: PolyExpr::Pow(std::sync::Arc::new(pv("x")), 2),
                }],
            },
        ],
        control_transitions: vec![SafeSchemeControlTransitionSpec {
            name: "step".into(),
            from_location: "Init".into(),
            to_location: "Done".into(),
            arg_vars: vec![],
            updates: BTreeMap::from([(
                "x".into(),
                PolyExpr::Add(
                    std::sync::Arc::new(PolyExpr::Pow(std::sync::Arc::new(pv("x")), 2)),
                    std::sync::Arc::new(pv("x")),
                ),
            )]),
        }],
        initial_states: vec![],
        dual_states: vec![
            SafeSchemeDualStateSpec {
                id: "d_eps".into(),
                control_location: Some("Init".into()),
                values: BTreeMap::from([(
                    "x".into(),
                    (lit_for(&CoeffDomain::Q, 0), lit_for(&CoeffDomain::Q, 1)),
                )]),
            },
            SafeSchemeDualStateSpec {
                id: "d_one_eps".into(),
                control_location: Some("Init".into()),
                values: BTreeMap::from([(
                    "x".into(),
                    (lit_for(&CoeffDomain::Q, 1), lit_for(&CoeffDomain::Q, 1)),
                )]),
            },
        ],
        unobserved_slots: vec![],
    };
    let out_dual = solve_safe_scheme_task(&validate_safe_scheme_task(dual_task).unwrap());
    assert_eq!(out_dual.verdict, Verdict::Refuted);
    let dd = out_dual.safe_scheme().unwrap();
    assert!(dd.non_reduced_preserved);
    assert!(dd.dual_state_results[0].safe_for_all_words);
    assert!(!dd.dual_state_results[1].safe_for_all_words);
    assert!(dd.reevaluation.matched);

    // 3. Location limit exceeded -> ResourceLimitExceeded
    let checked_ok = validate_safe_scheme_task(SafeSchemeTaskSpec {
        name: "LocLimit".into(),
        coeff_domain: CoeffDomain::Q,
        provenance: sample_prov(),
        vars: vec!["x".into()],
        laws: vec![],
        operations: vec![],
        control_locations: vec![
            SafeSchemeControlLocationSpec {
                id: "L1".into(),
                laws: vec![],
            },
            SafeSchemeControlLocationSpec {
                id: "L2".into(),
                laws: vec![],
            },
        ],
        control_transitions: vec![],
        initial_states: vec![],
        dual_states: vec![],
        unobserved_slots: vec![],
    })
    .unwrap();
    let lim = ShigureLimits {
        max_enum_points: 1,
        ..ShigureLimits::default()
    };
    let over = with_active_limits(&lim, || solve_safe_scheme_task(&checked_ok));
    assert!(matches!(
        over.verdict,
        Verdict::Undetermined(SilenceReason::ResourceLimitExceeded { ref limit_name, .. })
            if limit_name == "max_enum_points"
    ));

    // 4. Exhaustive Fp(2) vanishing polynomial (u^2 + u) must fail closed as FiniteEnumerationOutOfScope
    let frob_fp2 = validate_safe_scheme_task(SafeSchemeTaskSpec {
        name: "FrobFp2".into(),
        coeff_domain: CoeffDomain::Fp(BigUint::from(2u32)),
        provenance: sample_prov(),
        vars: vec!["x".into()],
        laws: vec![],
        operations: vec![],
        control_locations: vec![
            SafeSchemeControlLocationSpec {
                id: "Init".into(),
                laws: vec![],
            },
            SafeSchemeControlLocationSpec {
                id: "Done".into(),
                laws: vec![SafeSchemeLawSpec {
                    name: "zero".into(),
                    poly: pv("x"),
                }],
            },
        ],
        control_transitions: vec![SafeSchemeControlTransitionSpec {
            name: "frob".into(),
            from_location: "Init".into(),
            to_location: "Done".into(),
            arg_vars: vec!["u".into()],
            updates: BTreeMap::from([(
                "x".into(),
                PolyExpr::Add(
                    std::sync::Arc::new(pv("x")),
                    std::sync::Arc::new(PolyExpr::Add(
                        std::sync::Arc::new(PolyExpr::Pow(std::sync::Arc::new(pa("u")), 2)),
                        std::sync::Arc::new(pa("u")),
                    )),
                ),
            )]),
        }],
        initial_states: vec![SafeSchemeInitialStateSpec {
            id: "c0".into(),
            control_location: Some("Init".into()),
            values: BTreeMap::from([(
                "x".into(),
                lit_for(&CoeffDomain::Fp(BigUint::from(2u32)), 0),
            )]),
        }],
        dual_states: vec![],
        unobserved_slots: vec![],
    })
    .unwrap();
    let out_frob = solve_safe_scheme_task(&frob_fp2);
    assert!(matches!(
        out_frob.verdict,
        Verdict::Undetermined(SilenceReason::FiniteEnumerationOutOfScope { ref detail })
            if detail.contains("vanishes on all concrete argument points")
    ));

    // 5. Q witness search truncated by max_enum_points must fail closed with ResourceLimitExceeded
    let q_trunc = validate_safe_scheme_task(SafeSchemeTaskSpec {
        name: "QTrunc".into(),
        coeff_domain: CoeffDomain::Q,
        provenance: sample_prov(),
        vars: vec!["x".into()],
        laws: vec![],
        operations: vec![],
        control_locations: vec![SafeSchemeControlLocationSpec {
            id: "L".into(),
            laws: vec![SafeSchemeLawSpec {
                name: "zero".into(),
                poly: pv("x"),
            }],
        }],
        control_transitions: vec![SafeSchemeControlTransitionSpec {
            name: "poly".into(),
            from_location: "L".into(),
            to_location: "L".into(),
            arg_vars: vec!["u".into()],
            updates: BTreeMap::from([(
                "x".into(),
                PolyExpr::Add(
                    std::sync::Arc::new(pv("x")),
                    std::sync::Arc::new(PolyExpr::Sub(
                        std::sync::Arc::new(PolyExpr::Pow(std::sync::Arc::new(pa("u")), 2)),
                        std::sync::Arc::new(pa("u")),
                    )),
                ),
            )]),
        }],
        initial_states: vec![SafeSchemeInitialStateSpec {
            id: "s0".into(),
            control_location: Some("L".into()),
            values: BTreeMap::from([("x".into(), lit_for(&CoeffDomain::Q, 0))]),
        }],
        dual_states: vec![],
        unobserved_slots: vec![],
    })
    .unwrap();
    let lim2 = ShigureLimits {
        max_enum_points: 2,
        ..ShigureLimits::default()
    };
    let out_trunc = with_active_limits(&lim2, || solve_safe_scheme_task(&q_trunc));
    assert!(matches!(
        out_trunc.verdict,
        Verdict::Undetermined(SilenceReason::ResourceLimitExceeded { ref limit_name, .. })
            if limit_name == "max_enum_points"
    ));

    // 6. Backtracking over Fp(2): f(u, v) = (1 - u)*(v^2 + v) + u vanishes at u=0 for all v in Fp(2),
    // so backtracking must advance to u=1, v=0 and refute cleanly with a concrete witness.
    let fp2_backtrack = validate_safe_scheme_task(SafeSchemeTaskSpec {
        name: "Fp2Backtrack".into(),
        coeff_domain: CoeffDomain::Fp(BigUint::from(2u32)),
        provenance: sample_prov(),
        vars: vec!["x".into()],
        laws: vec![],
        operations: vec![],
        control_locations: vec![SafeSchemeControlLocationSpec {
            id: "L".into(),
            laws: vec![SafeSchemeLawSpec {
                name: "zero".into(),
                poly: pv("x"),
            }],
        }],
        control_transitions: vec![SafeSchemeControlTransitionSpec {
            name: "step2".into(),
            from_location: "L".into(),
            to_location: "L".into(),
            arg_vars: vec!["u".into(), "v".into()],
            updates: BTreeMap::from([(
                "x".into(),
                PolyExpr::Add(
                    std::sync::Arc::new(pv("x")),
                    std::sync::Arc::new(PolyExpr::Add(
                        std::sync::Arc::new(PolyExpr::Mul(
                            std::sync::Arc::new(PolyExpr::Sub(
                                std::sync::Arc::new(PolyExpr::Const(lit_for(
                                    &CoeffDomain::Fp(BigUint::from(2u32)),
                                    1,
                                ))),
                                std::sync::Arc::new(pa("u")),
                            )),
                            std::sync::Arc::new(PolyExpr::Add(
                                std::sync::Arc::new(PolyExpr::Pow(std::sync::Arc::new(pa("v")), 2)),
                                std::sync::Arc::new(pa("v")),
                            )),
                        )),
                        std::sync::Arc::new(pa("u")),
                    )),
                ),
            )]),
        }],
        initial_states: vec![SafeSchemeInitialStateSpec {
            id: "s0".into(),
            control_location: Some("L".into()),
            values: BTreeMap::from([(
                "x".into(),
                lit_for(&CoeffDomain::Fp(BigUint::from(2u32)), 0),
            )]),
        }],
        dual_states: vec![],
        unobserved_slots: vec![],
    })
    .unwrap();
    let out_bt = solve_safe_scheme_task(&fp2_backtrack);
    assert_eq!(out_bt.verdict, Verdict::Refuted);
    let ss_bt = out_bt.safe_scheme().unwrap();
    assert!(ss_bt.reevaluation.matched);
    let st_bt = &ss_bt.initial_state_results[0];
    assert!(st_bt.verified);
    let bt_args = st_bt.counterexample_args.as_ref().expect("bt args");
    assert_eq!(bt_args[0].get("u").map(String::as_str), Some("1"));
}
