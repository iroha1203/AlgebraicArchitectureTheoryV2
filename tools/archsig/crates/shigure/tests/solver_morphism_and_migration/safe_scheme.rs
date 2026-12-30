//! AAT 第24章（§24.1–24.6: 例 24.5・例 24.6・命題 24.7）最大安全状態スキーム計算核テスト。

use crate::common::{cz as c_z, q_lit as c_q, sample_prov, sv as pv};
use archsig_shigure::ir::result::{SilenceReason, Verdict};
use archsig_shigure::ir::safe_scheme::{
    SafeSchemeDualStateSpec, SafeSchemeInitialStateSpec, SafeSchemeLawSpec, SafeSchemeOpSpec,
    SafeSchemeTaskSpec, validate_safe_scheme_task,
};
use archsig_shigure::ir::term::{CoeffDomain, PolyExpr, ScalarLit};
use archsig_shigure::limits::{ShigureLimits, with_active_limits};
use archsig_shigure::solver::solve_safe_scheme_task;
use num_bigint::{BigInt, BigUint};
use std::collections::BTreeMap;

fn run_task(spec: SafeSchemeTaskSpec) -> archsig_shigure::ir::result::SolverOutcome {
    let checked = validate_safe_scheme_task(spec).expect("valid safe_scheme task");
    solve_safe_scheme_task(&checked)
}

#[test]
fn ch24_ex24_5_affine_stabilizes_at_word_len_1_across_q_z_fp5() {
    for domain in [
        CoeffDomain::Q,
        CoeffDomain::Z,
        CoeffDomain::Fp(BigUint::from(5u32)),
    ] {
        let lit = |n: u64| match &domain {
            CoeffDomain::Q => c_q(n as i64),
            CoeffDomain::Z => ScalarLit::Z(BigInt::from(n)),
            CoeffDomain::Fp(p) => ScalarLit::Fp {
                value: BigUint::from(n),
                modulus: p.clone(),
            },
        };
        let op_fix = SafeSchemeOpSpec {
            name: "f".into(),
            guard: None,
            updates: BTreeMap::from([(
                "x".into(),
                PolyExpr::Sub(
                    std::sync::Arc::new(PolyExpr::Mul(
                        std::sync::Arc::new(PolyExpr::Const(lit(2))),
                        std::sync::Arc::new(pv("x")),
                    )),
                    std::sync::Arc::new(PolyExpr::Const(lit(1))),
                ),
            )]),
        };
        let law_fix = SafeSchemeLawSpec {
            name: "l1".into(),
            poly: PolyExpr::Sub(
                std::sync::Arc::new(pv("x")),
                std::sync::Arc::new(PolyExpr::Const(lit(1))),
            ),
        };
        let out = run_task(SafeSchemeTaskSpec {
            name: "Ex245".into(),
            coeff_domain: domain.clone(),
            provenance: sample_prov(),
            vars: vec!["x".into()],
            laws: vec![law_fix],
            operations: vec![op_fix],
            control_locations: vec![],
            control_transitions: vec![],
            initial_states: vec![SafeSchemeInitialStateSpec {
                id: "safe_one".into(),
                control_location: None,
                values: BTreeMap::from([("x".into(), lit(1))]),
            }],
            dual_states: vec![],
            unobserved_slots: vec![],
        });
        assert_eq!(out.verdict, Verdict::Established);
        let d = out.safe_scheme().cloned().unwrap();
        assert!(d.stabilizing_word_length <= 1);
        assert!(d.reevaluation.matched);
        assert!(!d.scheme_is_empty);
    }
}

#[test]
fn ch24_non_commuting_counterexample_word_and_scheme_emptiness() {
    // f1(x, y) = (x + 1, y), f2(x, y) = (2*x, y + 1), law l1: x - 1 = 0?
    // Initial state s_late = (x = 0, y = 0) with law x = 0:
    // l1(0, 0) = 0 -> ok at |w|=0; f2(0,0) = (0,0), f1(f2(0,0)) = (1,0) -> x = 1 != 0? Wait l1(f1(0,0)) = 1 != 0 at len 1!
    // Make op f1(x, y) = (y, y + 1), op f2(x, y) = (x + 1, y):
    // law l1: x = 0.
    // s0 = (x = 0, y = 0):
    // l1(0,0) = 0 (len 0 OK).
    // (l1 o f1)(x,y) = y (fails only if y!=0); (l1 o f2)(x,y) = x + 1 (fails at (0,0)! len 1).
    // Better: 2-step violation: f1(x, y) = (y, x), f2(x, y) = (x + 1, y), law l1: x = 0, s0 = (x=0, y=0):
    // len 0: l1(0,0)=0. len 1 via f2: l1(1,0)=1 -> len 1!
    // What about non-commuting len 2 vs reverse order?
    // law l1: x - 2*y = 0, s0 = (x=0, y=0):
    // f1(x, y) = (x, y + 1); f2(x, y) = (2*x, y + 1) -> f1(f2(0,0)) = f1(0,1) = (0,2), f2(f1(0,0)) = f2(0,1) = (0,2)...
    // Instead: f_swap(x, y) = (y, x), f_bump(x, y) = (x, x + y), law l1: y = 0, ops swap, bump; s0 = (1, 0):
    // len 0: y=0 OK! bump(1,0) = (1,1) -> len 1! What if bump only touches z: vars [x, y, z]:
    // f1: (x, y, z) -> (z, y, x)  [Wait f1 moves z->x], f2: (x, y, z) -> (x, y, 1) ... len 2 is [l1 o f1 o f2] for l1: x = 0!
    // Actually: for s0=(0, 1): f1(x,y) = (y - 1, y), f2(x,y) = (x, x + 2), law: x = 0!
    // At s0 = (0, 1):
    // len 0: x = 0 (OK!)
    // f1(0, 1) = (0, 1) -> x = 0 (OK!)
    // f2(0, 1) = (0, 2) -> x = 0 (OK!)
    // f1(f2(0, 1)) = f1(0, 2) = (1, 2) -> x = 1 != 0! (len 2 counterexample ["f1", "f2"], while ["f2", "f1"](0,1) = (0, 2) -> x=0!)
    let out = run_task(SafeSchemeTaskSpec {
        name: "NonComm".into(),
        coeff_domain: CoeffDomain::Q,
        provenance: sample_prov(),
        vars: vec!["x".into(), "y".into()],
        laws: vec![SafeSchemeLawSpec {
            name: "l1".into(),
            poly: pv("x"),
        }],
        operations: vec![
            SafeSchemeOpSpec {
                name: "f1".into(),
                guard: None,
                updates: BTreeMap::from([
                    (
                        "x".into(),
                        PolyExpr::Sub(
                            std::sync::Arc::new(pv("y")),
                            std::sync::Arc::new(PolyExpr::Const(c_q(1))),
                        ),
                    ),
                    ("y".into(), pv("y")),
                ]),
            },
            SafeSchemeOpSpec {
                name: "f2".into(),
                guard: None,
                updates: BTreeMap::from([
                    ("x".into(), pv("x")),
                    (
                        "y".into(),
                        PolyExpr::Add(
                            std::sync::Arc::new(pv("x")),
                            std::sync::Arc::new(PolyExpr::Const(c_q(2))),
                        ),
                    ),
                ]),
            },
        ],
        control_locations: vec![],
        control_transitions: vec![],
        initial_states: vec![SafeSchemeInitialStateSpec {
            id: "s0".into(),
            control_location: None,
            values: BTreeMap::from([("x".into(), c_q(0)), ("y".into(), c_q(1))]),
        }],
        dual_states: vec![],
        unobserved_slots: vec![],
    });
    assert_eq!(out.verdict, Verdict::Refuted);
    let d = out.safe_scheme().cloned().unwrap();
    let st = &d.initial_state_results[0];
    assert!(st.initial_laws_satisfied);
    assert!(!st.safe_for_all_words);
    assert_eq!(
        st.counterexample_word.as_deref(),
        Some(&["f1".to_owned(), "f2".to_owned()][..])
    );
    assert_eq!(st.residual_value.as_deref(), Some("1"));
    assert!(st.verified);
    assert!(d.reevaluation.matched);

    // Empty scheme + witness: law x = 0, op x -> x + 1 -> 1 in (x, x + 1)
    let empty_out = run_task(SafeSchemeTaskSpec {
        name: "EmptyScheme".into(),
        coeff_domain: CoeffDomain::Z,
        provenance: sample_prov(),
        vars: vec!["x".into()],
        laws: vec![SafeSchemeLawSpec {
            name: "l1".into(),
            poly: pv("x"),
        }],
        operations: vec![SafeSchemeOpSpec {
            name: "inc".into(),
            guard: None,
            updates: BTreeMap::from([(
                "x".into(),
                PolyExpr::Add(std::sync::Arc::new(pv("x")), std::sync::Arc::new(c_z(1))),
            )]),
        }],
        control_locations: vec![],
        control_transitions: vec![],
        initial_states: vec![],
        dual_states: vec![],
        unobserved_slots: vec![],
    });
    assert_eq!(empty_out.verdict, Verdict::Established);
    let ed = empty_out.safe_scheme().cloned().unwrap();
    assert!(ed.scheme_is_empty);
    assert!(ed.empty_witness.as_ref().is_some_and(|w| w.verified));
}

#[test]
fn ch24_ex24_6_non_reduced_dual_point_prop24_7_q0_m0_and_limits() {
    // Ex 24.6: I_0 = (x^2), f(x) = x^2 + x -> preserves (x^2) with cofactor x^2 + 2x + 1 over both Q & Z;
    // dual_state d_eps: x = 0 + 1*eps is SAFE; s_one: x = 1 is UNSAFE.
    for dom in [CoeffDomain::Q, CoeffDomain::Z] {
        let zero_lit = if dom == CoeffDomain::Z {
            ScalarLit::Z(BigInt::from(0))
        } else {
            c_q(0)
        };
        let one_lit = if dom == CoeffDomain::Z {
            ScalarLit::Z(BigInt::from(1))
        } else {
            c_q(1)
        };
        let out = run_task(SafeSchemeTaskSpec {
            name: "Ex246".into(),
            coeff_domain: dom,
            provenance: sample_prov(),
            vars: vec!["x".into()],
            laws: vec![SafeSchemeLawSpec {
                name: "sq".into(),
                poly: PolyExpr::Pow(std::sync::Arc::new(pv("x")), 2),
            }],
            operations: vec![SafeSchemeOpSpec {
                name: "nl".into(),
                guard: None,
                updates: BTreeMap::from([(
                    "x".into(),
                    PolyExpr::Add(
                        std::sync::Arc::new(PolyExpr::Pow(std::sync::Arc::new(pv("x")), 2)),
                        std::sync::Arc::new(pv("x")),
                    ),
                )]),
            }],
            control_locations: vec![],
            control_transitions: vec![],
            initial_states: vec![SafeSchemeInitialStateSpec {
                id: "s_zero".into(),
                control_location: None,
                values: BTreeMap::from([("x".into(), zero_lit.clone())]),
            }],
            dual_states: vec![
                SafeSchemeDualStateSpec {
                    id: "d_eps".into(),
                    control_location: None,
                    values: BTreeMap::from([("x".into(), (zero_lit.clone(), one_lit.clone()))]),
                },
                SafeSchemeDualStateSpec {
                    id: "d_one_eps".into(),
                    control_location: None,
                    values: BTreeMap::from([("x".into(), (one_lit.clone(), one_lit.clone()))]),
                },
            ],
            unobserved_slots: vec![],
        });
        assert_eq!(out.verdict, Verdict::Refuted);
        let d = out.safe_scheme().cloned().unwrap();
        assert!(d.non_reduced_preserved);
        assert_eq!(d.stabilizing_word_length, 0);
        assert!(d.dual_state_results[0].safe_for_all_words);
        assert!(!d.dual_state_results[1].safe_for_all_words);
        assert!(d.reevaluation.matched);
    }

    // Prop 24.7 guarded operation -> Undetermined (ApplicabilityConditionNotMet)
    let guarded = run_task(SafeSchemeTaskSpec {
        name: "Prop247".into(),
        coeff_domain: CoeffDomain::Z,
        provenance: sample_prov(),
        vars: vec!["x".into(), "y".into()],
        laws: vec![SafeSchemeLawSpec {
            name: "l".into(),
            poly: pv("y"),
        }],
        operations: vec![SafeSchemeOpSpec {
            name: "step".into(),
            guard: Some("x > 0".into()),
            updates: BTreeMap::from([("x".into(), pv("x")), ("y".into(), pv("y"))]),
        }],
        control_locations: vec![],
        control_transitions: vec![],
        initial_states: vec![],
        dual_states: vec![],
        unobserved_slots: vec![],
    });
    assert!(matches!(
        guarded.verdict,
        Verdict::Undetermined(SilenceReason::GuardedOperationRequiresModelCheck { ref guarded_operations, .. })
            if guarded_operations == &vec!["step".to_owned()]
    ));

    // q = 0 (no laws) and m = 0 (no operations)
    let q0 = run_task(SafeSchemeTaskSpec {
        name: "Q0".into(),
        coeff_domain: CoeffDomain::Q,
        provenance: sample_prov(),
        vars: vec!["x".into()],
        laws: vec![],
        operations: vec![],
        control_locations: vec![],
        control_transitions: vec![],
        initial_states: vec![SafeSchemeInitialStateSpec {
            id: "any".into(),
            control_location: None,
            values: BTreeMap::from([("x".into(), c_q(7))]),
        }],
        dual_states: vec![],
        unobserved_slots: vec![],
    });
    assert_eq!(q0.verdict, Verdict::Established);
    assert_eq!(
        q0.safe_scheme().cloned().unwrap().stabilizing_word_length,
        0
    );

    // Limits: max_safe_scheme_word_length=1 on a 2-step chain -> ResourceLimitExceeded
    let chain = validate_safe_scheme_task(SafeSchemeTaskSpec {
        name: "Chain".into(),
        coeff_domain: CoeffDomain::Q,
        provenance: sample_prov(),
        vars: vec!["x".into(), "y".into(), "z".into()],
        laws: vec![SafeSchemeLawSpec {
            name: "lx".into(),
            poly: pv("x"),
        }],
        operations: vec![SafeSchemeOpSpec {
            name: "shift".into(),
            guard: None,
            updates: BTreeMap::from([
                ("x".into(), pv("y")),
                ("y".into(), pv("z")),
                ("z".into(), pv("z")),
            ]),
        }],
        control_locations: vec![],
        control_transitions: vec![],
        initial_states: vec![],
        dual_states: vec![],
        unobserved_slots: vec![],
    })
    .unwrap();
    let lim = ShigureLimits {
        max_safe_scheme_word_length: 1,
        ..ShigureLimits::default()
    };
    let over = with_active_limits(&lim, || solve_safe_scheme_task(&chain));
    assert!(matches!(
        over.verdict,
        Verdict::Undetermined(SilenceReason::ResourceLimitExceeded { ref limit_name, .. })
            if limit_name == "max_safe_scheme_word_length"
    ));

    // Non-principal Z[x] with rational denominator: laws 2*x=0, y=0; op x -> x, y -> 2*x + y -> actually x+y in Q[2x, y] requires (1/2)*(2x)+1*y!
    let z_non_princ = run_task(SafeSchemeTaskSpec {
        name: "ZNonPrincipal".into(),
        coeff_domain: CoeffDomain::Z,
        provenance: sample_prov(),
        vars: vec!["x".into(), "y".into()],
        laws: vec![
            SafeSchemeLawSpec {
                name: "l1".into(),
                poly: PolyExpr::Mul(std::sync::Arc::new(c_z(2)), std::sync::Arc::new(pv("x"))),
            },
            SafeSchemeLawSpec {
                name: "l2".into(),
                poly: pv("y"),
            },
        ],
        operations: vec![SafeSchemeOpSpec {
            name: "mix".into(),
            guard: None,
            updates: BTreeMap::from([
                ("x".into(), pv("x")),
                (
                    "y".into(),
                    PolyExpr::Add(
                        std::sync::Arc::new(pv("x")),
                        std::sync::Arc::new(PolyExpr::Pow(std::sync::Arc::new(pv("y")), 2)),
                    ),
                ),
            ]),
        }],
        control_locations: vec![],
        control_transitions: vec![],
        initial_states: vec![],
        dual_states: vec![],
        unobserved_slots: vec![],
    });
    // Non-principal Z[x] with rational denominator: in Q[x,y], (2x, y) already contains x + y^2 (word_len 0),
    // whereas in Z[x,y], StrongGroebnerBasisZ detects x + y^2 ∉ (2x, y), extends the filtration to (2x, y, x + y^2) = (x, y),
    // and stabilizes at word_len = 1 (with empty initial_states, Established).
    assert_eq!(z_non_princ.verdict, Verdict::Established);
    let ss_zn = z_non_princ.safe_scheme().unwrap();
    assert_eq!(ss_zn.stabilizing_word_length, 1);
    assert!(ss_zn.reevaluation.matched);
}
