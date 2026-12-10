//! Issue #7005 Wave 2（S-1・S-2・S-4・P-12）回帰テスト:
//! - S-1: 自由パラメータとパラメータ参照 `goal` の連立求解および fail-closed `undetermined`
//! - S-2: 完全パッチ照会（未指定 `allow` スロットの欠測 baseline -> `unobserved_dependency` + `missing_slots`、
//!   baseline 固定された未指定連動スロットとの競合帰属）
//! - S-4: `why-not` の実 `applicability_checks`・独立再評価・偽 `verified=true` 禁止
//! - P-12: `=missing` 割当、`invertible` 違反分類（`why_not_goal_violated`）、`max_fp_points` 上限超過

use crate::common;

use archsig_common::control::Control;
use archsig_compiler::{
    CompileCtx, SolveMode, SolveRequest, WhyNotAssignment, compile_and_run_solve,
};
use archsig_ir::{IrRat, IrValue, Verdict, WireJson, validate_finding_detail};
use common::{TempDir, compile_inline};
use std::path::Path;

fn make_ctx<'a>(
    ir: &'a archsig_ir::UnifiedIr,
    state_dir: Option<&'a Path>,
    control: &'a Control,
) -> CompileCtx<'a> {
    common::test_ctx_with_state(ir, state_dir, control)
}

fn wire_field<'a>(w: &'a WireJson, key: &str) -> Option<&'a WireJson> {
    match w {
        WireJson::Obj(m) => m.get(key),
        _ => None,
    }
}

fn assert_valid(env: &archsig_ir::ResponseEnvelope) {
    assert!(
        env.validate(true).is_ok(),
        "invalid envelope: {:?}",
        env.issues
    );
    for f in &env.findings {
        validate_finding_detail(f)
            .unwrap_or_else(|e| panic!("finding `{}` detail failed: {e}", f.code));
    }
}

#[test]
fn s1_free_parameters_joint_goal_solve_and_fail_closed_undetermined() {
    let tmp = TempDir::new("i7005_s1");
    let schema = r#"
schema Alg version 1 {
  entity Pair "pair" {
    x: Z "x";
    y: Z "y";
    f: Fp(5) "f";
  }
}
"#;
    let law = r#"
law L using Alg {
  invariant required any(a: Pair) { a.y == a.y }
  change c_eq(a: Pair, p: Z, q: Z) {
    allow a.x = p + q;
    goal p == q;
  }
  change c_ineq(a: Pair, p: Z, q: Z) {
    allow a.x = p + q;
    goal p > 10;
  }
}
"#;
    let map = r#"
archmap M using Alg {
  origin o1 observed via static_analysis @ "src/main.rs:1";
  snapshot s0 by o1 {
    subject a1: Pair { x = 0; y = 1; f = 0 mod 5; }
  }
}
"#;
    let ir = compile_inline(schema, law, map);
    let ctrl = Control::unlimited();
    let ctx = make_ctx(&ir, Some(&tmp.path), &ctrl);

    // 1. Issue #7005 S-1 再現入力: a1.x = 2, 4, 6 は p = q = 1, 2, 3 で成立 (Established + reevaluation_verified=true)
    for val in [2i64, 4, 6] {
        let (env, ev) = compile_and_run_solve(
            &ctx,
            &SolveRequest {
                change: "L.c_eq".to_owned(),
                snapshot: Some("s0".to_owned()),
                mode: SolveMode::WhyNot {
                    assignments: vec![WhyNotAssignment {
                        subject: "a1".to_owned(),
                        field: "x".to_owned(),
                        value: Some(IrValue::Int(val.into())),
                        raw_repr: format!("a1.x={val}"),
                    }],
                },
                ..SolveRequest::default()
            },
        )
        .unwrap();
        assert_eq!(
            env.verdict,
            Verdict::Established,
            "a1.x={val} must be established, findings={:?}",
            env.findings
        );
        assert_valid(&env);
        let ps = env.proof_scope.as_ref().unwrap();
        assert!(
            ps.reevaluation_verified,
            "established candidate must be independently re-evaluated"
        );
        assert_eq!(
            wire_field(&ev.reevaluation, "checked"),
            Some(&WireJson::Bool(true))
        );
        assert_eq!(
            wire_field(&ev.reevaluation, "verified"),
            Some(&WireJson::Bool(true))
        );
    }

    // 2. a1.x = 3 は整数で p + q = 3 かつ p == q が不能 -> Refuted (`why_not_goal_violated`)
    let (odd, odd_ev) = compile_and_run_solve(
        &ctx,
        &SolveRequest {
            change: "L.c_eq".to_owned(),
            snapshot: Some("s0".to_owned()),
            mode: SolveMode::WhyNot {
                assignments: vec![WhyNotAssignment {
                    subject: "a1".to_owned(),
                    field: "x".to_owned(),
                    value: Some(IrValue::Int(3.into())),
                    raw_repr: "a1.x=3".to_owned(),
                }],
            },
            ..SolveRequest::default()
        },
    )
    .unwrap();
    assert_eq!(odd.verdict, Verdict::Refuted);
    assert_valid(&odd);
    assert!(
        odd.findings
            .iter()
            .any(|f| f.code == "why_not_goal_violated")
    );
    // S-4: Refuted では未実施の独立再評価を verified=true と偽らない。
    assert!(!odd.proof_scope.as_ref().unwrap().reevaluation_verified);
    assert_eq!(
        wire_field(&odd_ev.reevaluation, "checked"),
        Some(&WireJson::Bool(false))
    );
    // R2-3: 連立求解で厳密反証できた JointGoalUnsat では fixed_views_and_goals を skipped (passed=false) にしない。
    assert!(odd.proof_scope.as_ref().unwrap().applicability_satisfied);
    assert!(
        odd_ev
            .applicability_checks
            .iter()
            .any(|c| c.name == "fixed_views_and_goals" && c.passed)
    );

    // 3. 自由パラメータ + 非等式 `goal p > 10` で特殊解 (2,0) が不成立でも誤った Refuted にせず Undetermined
    let (ineq, _) = compile_and_run_solve(
        &ctx,
        &SolveRequest {
            change: "L.c_ineq".to_owned(),
            snapshot: Some("s0".to_owned()),
            mode: SolveMode::WhyNot {
                assignments: vec![WhyNotAssignment {
                    subject: "a1".to_owned(),
                    field: "x".to_owned(),
                    value: Some(IrValue::Int(2.into())),
                    raw_repr: "a1.x=2".to_owned(),
                }],
            },
            ..SolveRequest::default()
        },
    )
    .unwrap();
    assert_eq!(
        ineq.verdict,
        Verdict::Undetermined,
        "free-parameter inequality goal must not falsely refute: {:?}",
        ineq.findings
    );
    assert_valid(&ineq);

    // 4. Fp(5) 自由パラメータ: a1.f = 4 mod 5 は (p=2, q=2) で p == q 成立 -> Established
    let fp5_ir = compile_inline(
        r#"schema Fp5Sch version 1 { entity Cell "c" { f: Fp(5) "f"; } }"#,
        r#"law Fp5Law using Fp5Sch {
  invariant required ok(c: Cell) { c.f == c.f }
  change c_fp(c: Cell, p: Fp(5), q: Fp(5)) {
    allow c.f = p + q;
    goal p == q;
  }
}"#,
        r#"archmap Fp5Map using Fp5Sch {
  origin o1 observed via static_analysis @ "src/main.rs:1";
  snapshot s0 by o1 { subject c1: Cell { f = 0 mod 5; } }
}"#,
    );
    let ctx_fp5 = make_ctx(&fp5_ir, Some(&tmp.path), &ctrl);
    let (fp_ok, _) = compile_and_run_solve(
        &ctx_fp5,
        &SolveRequest {
            change: "Fp5Law.c_fp".to_owned(),
            snapshot: Some("s0".to_owned()),
            mode: SolveMode::WhyNot {
                assignments: vec![WhyNotAssignment {
                    subject: "c1".to_owned(),
                    field: "f".to_owned(),
                    value: Some(IrValue::Fp {
                        value: 4u32.into(),
                        modulus: 5u32.into(),
                    }),
                    raw_repr: "c1.f=4 mod 5".to_owned(),
                }],
            },
            ..SolveRequest::default()
        },
    )
    .unwrap();
    assert_eq!(
        fp_ok.verdict,
        Verdict::Established,
        "Fp(5) c1.f=4 has p=q=2 witness, findings={:?}",
        fp_ok.findings
    );
    assert_valid(&fp_ok);
}

#[test]
fn s2_p12_s4_pinned_slot_attribution_missing_baseline_missing_assign_and_limits() {
    let tmp = TempDir::new("i7005_s2_p12");
    let schema = r#"
schema Alg version 1 {
  entity Pair "pair" {
    x: Z "x";
    y: Z "y";
    f: Fp(7) "f";
  }
}
"#;
    let law = r#"
law L using Alg {
  invariant required trivial(a: Pair) { a.x == a.x }
  change coupled(a: Pair, p: Z) {
    allow a.x = 2 * p;
    allow a.y = p + 1;
  }
  change guarded(a: Pair) when a.x > 100 {
    fix a.y;
    allow a.x = 5;
  }
}
"#;
    let map = r#"
archmap M using Alg {
  origin o1 observed via static_analysis @ "src/main.rs:1";
  snapshot s0 by o1 {
    subject a1: Pair { x = 0; y = 1; f = 0 mod 7; }
  }
  snapshot s_miss_y by o1 {
    subject a1: Pair { x = 0; f = 0 mod 7; }
  }
}
"#;
    let ir = compile_inline(schema, law, map);
    let ctrl = Control::unlimited();
    let ctx = make_ctx(&ir, Some(&tmp.path), &ctrl);

    // 1. S-2 再現: baseline x=0, y=1 に --why-not a1.y=3 -> 未指定固定スロット a1.x=0 との競合を帰属
    let (pinned_ref, _) = compile_and_run_solve(
        &ctx,
        &SolveRequest {
            change: "L.coupled".to_owned(),
            snapshot: Some("s0".to_owned()),
            mode: SolveMode::WhyNot {
                assignments: vec![WhyNotAssignment {
                    subject: "a1".to_owned(),
                    field: "y".to_owned(),
                    value: Some(IrValue::Int(3.into())),
                    raw_repr: "a1.y=3".to_owned(),
                }],
            },
            ..SolveRequest::default()
        },
    )
    .unwrap();
    assert_eq!(pinned_ref.verdict, Verdict::Refuted);
    assert_valid(&pinned_ref);
    let allow_f = pinned_ref
        .findings
        .iter()
        .find(|f| f.code == "why_not_allow_out_of_scope")
        .expect("must emit why_not_allow_out_of_scope");
    assert_eq!(
        wire_field(&allow_f.detail, "subject"),
        Some(&WireJson::Str("a1".to_owned()))
    );
    assert_eq!(
        wire_field(&allow_f.detail, "field"),
        Some(&WireJson::Str("x".to_owned())),
        "conflict must be attributed to pinned unspecified slot `x`, detail={:?}",
        allow_f.detail
    );
    assert_eq!(
        wire_field(&allow_f.detail, "pinned_unspecified_slots"),
        Some(&WireJson::Arr(vec![WireJson::Str("a1.x=0".to_owned())]))
    );

    // 2. S-2 欠測 baseline: s_miss_y（y が未観測）で --why-not a1.x=2 -> 無制約 Established にせず Undetermined + missing_slots=[a1.y]
    let (miss_undet, _) = compile_and_run_solve(
        &ctx,
        &SolveRequest {
            change: "L.coupled".to_owned(),
            snapshot: Some("s_miss_y".to_owned()),
            mode: SolveMode::WhyNot {
                assignments: vec![WhyNotAssignment {
                    subject: "a1".to_owned(),
                    field: "x".to_owned(),
                    value: Some(IrValue::Int(2.into())),
                    raw_repr: "a1.x=2".to_owned(),
                }],
            },
            ..SolveRequest::default()
        },
    )
    .unwrap();
    assert_eq!(
        miss_undet.verdict,
        Verdict::Undetermined,
        "missing baseline on unspecified allow slot must return undetermined, findings={:?}",
        miss_undet.findings
    );
    assert_valid(&miss_undet);
    assert!(
        miss_undet
            .missing_slots
            .iter()
            .any(|m| m.subject == "a1" && m.field == "y"),
        "missing_slots must include a1.y: {:?}",
        miss_undet.missing_slots
    );

    // 3. S-2 単調性: s_miss_y でも a1.x=1 は 2*p=1 が整数不能なので依然 Refuted
    let (miss_ref, _) = compile_and_run_solve(
        &ctx,
        &SolveRequest {
            change: "L.coupled".to_owned(),
            snapshot: Some("s_miss_y".to_owned()),
            mode: SolveMode::WhyNot {
                assignments: vec![WhyNotAssignment {
                    subject: "a1".to_owned(),
                    field: "x".to_owned(),
                    value: Some(IrValue::Int(1.into())),
                    raw_repr: "a1.x=1".to_owned(),
                }],
            },
            ..SolveRequest::default()
        },
    )
    .unwrap();
    assert_eq!(miss_ref.verdict, Verdict::Refuted);
    assert_valid(&miss_ref);

    // 4. P-12: `=missing` 割当は代数 allow 上で Refuted (`assigned == "missing"`)
    let (assign_miss, _) = compile_and_run_solve(
        &ctx,
        &SolveRequest {
            change: "L.coupled".to_owned(),
            snapshot: Some("s0".to_owned()),
            mode: SolveMode::WhyNot {
                assignments: vec![WhyNotAssignment {
                    subject: "a1".to_owned(),
                    field: "x".to_owned(),
                    value: None,
                    raw_repr: "a1.x=missing".to_owned(),
                }],
            },
            ..SolveRequest::default()
        },
    )
    .unwrap();
    assert_eq!(assign_miss.verdict, Verdict::Refuted);
    assert_valid(&assign_miss);
    assert!(assign_miss.findings.iter().any(|f| {
        f.code == "why_not_allow_out_of_scope"
            && wire_field(&f.detail, "assigned") == Some(&WireJson::Str("missing".to_owned()))
    }));

    // 5. P-12: `max_fp_points` 上限超過 -> Undetermined (`resource_limit_exceeded`) + `adjust_limit`
    let fp_schema = r#"
schema FpSch version 1 {
  entity Cell "c" { f: Fp(7) "f"; }
}
"#;
    let fp_law = r#"
law FpLimLaw using FpSch {
  invariant required ok(c: Cell) { c.f == c.f }
  change big_fp(c: Cell, p: Fp(7), q: Fp(7), r: Fp(7)) {
    allow c.f = p + q + r;
  }
}
"#;
    let fp_map = r#"
archmap FpMap using FpSch {
  origin o1 observed via static_analysis @ "src/main.rs:1";
  snapshot s0 by o1 { subject c1: Cell { f = 0 mod 7; } }
}
"#;
    let mut ir_small = compile_inline(fp_schema, fp_law, fp_map);
    ir_small.limits.max_fp_points = 10;
    let ctx_small = make_ctx(&ir_small, Some(&tmp.path), &ctrl);
    let (fp_lim, _) = compile_and_run_solve(
        &ctx_small,
        &SolveRequest {
            change: "FpLimLaw.big_fp".to_owned(),
            snapshot: Some("s0".to_owned()),
            mode: SolveMode::WhyNot {
                assignments: vec![WhyNotAssignment {
                    subject: "c1".to_owned(),
                    field: "f".to_owned(),
                    value: Some(IrValue::Fp {
                        value: 1u32.into(),
                        modulus: 7u32.into(),
                    }),
                    raw_repr: "c1.f=1 mod 7".to_owned(),
                }],
            },
            ..SolveRequest::default()
        },
    )
    .unwrap();
    assert_eq!(fp_lim.verdict, Verdict::Undetermined);
    assert_valid(&fp_lim);
    assert!(
        fp_lim
            .findings
            .iter()
            .any(|f| f.code == "resource_limit_exceeded"),
        "expected resource_limit_exceeded, got {:?}",
        fp_lim.findings
    );
    assert!(!fp_lim.next_actions.is_empty());

    // 6. S-4: `when` ガード不成立 + `fix` 違反 -> Refuted でも `applicability_satisfied == false`
    let (when_fix, when_ev) = compile_and_run_solve(
        &ctx,
        &SolveRequest {
            change: "L.guarded".to_owned(),
            snapshot: Some("s0".to_owned()),
            mode: SolveMode::WhyNot {
                assignments: vec![WhyNotAssignment {
                    subject: "a1".to_owned(),
                    field: "y".to_owned(),
                    value: Some(IrValue::Int(99.into())),
                    raw_repr: "a1.y=99".to_owned(),
                }],
            },
            ..SolveRequest::default()
        },
    )
    .unwrap();
    assert_eq!(when_fix.verdict, Verdict::Refuted);
    assert!(
        !when_fix
            .proof_scope
            .as_ref()
            .unwrap()
            .applicability_satisfied,
        "failed when-guard must yield applicability_satisfied=false even when verdict=Refuted"
    );
    assert!(
        when_ev
            .applicability_checks
            .iter()
            .any(|c| c.name == "when_guard_applicable" && !c.passed)
    );
}

#[test]
fn wave2_review_regressions_q_invertible_discrete_overlay_skipped_and_pinned() {
    let tmp = TempDir::new("i7005_w2_rev");
    let ctrl = Control::unlimited();

    // 1. F-6: Q ドメインでの自由パラメータ非等式 (why_not.rs:624 を実際に踏んで nonlinear_point_existence_out_of_scope)、
    //    Q 連立 goal、および invertible 違反 (why_not_goal_violated + goal_kind == "invertible")。
    let q_ir = compile_inline(
        r#"schema QSch version 1 { entity Box "b" { x: Q "x"; y: Q "y"; } }"#,
        r#"law QLaw using QSch {
  invariant required ok(b: Box) { b.x == b.x }
  change q_ineq(b: Box, p: Q, q: Q) {
    allow b.x = p + q;
    goal p >= 10;
  }
  change q_joint(b: Box, p: Q, q: Q) {
    allow b.x = p + q;
    goal p == q;
  }
  change q_inv_unique(b: Box, p: Q) {
    allow b.x = p;
    invertible p;
  }
  change q_inv_free(b: Box, p: Q, q: Q) {
    allow b.x = p + q;
    goal p == q;
    invertible p - q;
  }
}"#,
        r#"archmap QMap using QSch {
  origin o1 observed via static_analysis @ "src/main.rs:1";
  snapshot s0 by o1 { subject b1: Box { x = 0; y = 1; } }
}"#,
    );
    let q_ctx = make_ctx(&q_ir, Some(&tmp.path), &ctrl);

    // 1a. Q 自由パラメータ非等式: a.x = 2 (特殊解 p=2, q=0 では p >= 10 不成立) -> nonlinear_point_existence_out_of_scope
    let (q_ineq, _) = compile_and_run_solve(
        &q_ctx,
        &SolveRequest {
            change: "QLaw.q_ineq".to_owned(),
            snapshot: Some("s0".to_owned()),
            mode: SolveMode::WhyNot {
                assignments: vec![WhyNotAssignment {
                    subject: "b1".to_owned(),
                    field: "x".to_owned(),
                    value: Some(IrValue::Rat(IrRat::try_new(2.into(), 1.into()).unwrap())),
                    raw_repr: "b1.x=2".to_owned(),
                }],
            },
            ..SolveRequest::default()
        },
    )
    .unwrap();
    assert_eq!(q_ineq.verdict, Verdict::Undetermined);
    assert!(
        q_ineq
            .findings
            .iter()
            .any(|f| f.code == "nonlinear_point_existence_out_of_scope"),
        "Q free-parameter inequality must hit nonlinear_point_existence_out_of_scope, got {:?}",
        q_ineq.findings
    );
    assert_valid(&q_ineq);

    // 1b. Q 連立 goal: b1.x = 3 -> p = q = 3/2 で Established + reevaluation_verified=true
    let (q_ok, _) = compile_and_run_solve(
        &q_ctx,
        &SolveRequest {
            change: "QLaw.q_joint".to_owned(),
            snapshot: Some("s0".to_owned()),
            mode: SolveMode::WhyNot {
                assignments: vec![WhyNotAssignment {
                    subject: "b1".to_owned(),
                    field: "x".to_owned(),
                    value: Some(IrValue::Rat(IrRat::try_new(3.into(), 1.into()).unwrap())),
                    raw_repr: "b1.x=3".to_owned(),
                }],
            },
            ..SolveRequest::default()
        },
    )
    .unwrap();
    assert_eq!(
        q_ok.verdict,
        Verdict::Established,
        "Q b1.x=3 has p=q=3/2: {:?}",
        q_ok.findings
    );
    assert!(q_ok.proof_scope.as_ref().unwrap().reevaluation_verified);
    assert_valid(&q_ok);

    // 1c. invertible 違反（一意解 b1.x = 0 -> p = 0 は Q で非単元）-> why_not_goal_violated (goal_kind="invertible")
    let (inv_u, _) = compile_and_run_solve(
        &q_ctx,
        &SolveRequest {
            change: "QLaw.q_inv_unique".to_owned(),
            snapshot: Some("s0".to_owned()),
            mode: SolveMode::WhyNot {
                assignments: vec![WhyNotAssignment {
                    subject: "b1".to_owned(),
                    field: "x".to_owned(),
                    value: Some(IrValue::Rat(IrRat::try_new(0.into(), 1.into()).unwrap())),
                    raw_repr: "b1.x=0".to_owned(),
                }],
            },
            ..SolveRequest::default()
        },
    )
    .unwrap();
    assert_eq!(inv_u.verdict, Verdict::Refuted);
    let inv_f = inv_u
        .findings
        .iter()
        .find(|f| f.code == "why_not_goal_violated")
        .expect("expected why_not_goal_violated for invertible violation");
    assert_eq!(
        wire_field(&inv_f.detail, "goal_kind"),
        Some(&WireJson::Str("invertible".to_owned()))
    );
    assert_valid(&inv_u);

    // 1d. invertible 違反（自由パラメータ + 連立 goal p == q で p - q = 0 が非単元）
    let (inv_f_res, _) = compile_and_run_solve(
        &q_ctx,
        &SolveRequest {
            change: "QLaw.q_inv_free".to_owned(),
            snapshot: Some("s0".to_owned()),
            mode: SolveMode::WhyNot {
                assignments: vec![WhyNotAssignment {
                    subject: "b1".to_owned(),
                    field: "x".to_owned(),
                    value: Some(IrValue::Rat(IrRat::try_new(4.into(), 1.into()).unwrap())),
                    raw_repr: "b1.x=4".to_owned(),
                }],
            },
            ..SolveRequest::default()
        },
    )
    .unwrap();
    assert_eq!(inv_f_res.verdict, Verdict::Refuted);
    let inv_ff = inv_f_res
        .findings
        .iter()
        .find(|f| f.code == "why_not_goal_violated")
        .expect("expected why_not_goal_violated for joint invertible violation");
    assert_eq!(
        wire_field(&inv_ff.detail, "goal_kind"),
        Some(&WireJson::Str("invertible".to_owned()))
    );
    assert_valid(&inv_f_res);

    // 2. F-2: 離散パラメータ + 数値パラメータ併用で到達不能な a1.x=3 を Established と誤判定しない（fail-closed）
    let mix_ir = compile_inline(
        r#"schema MixSch version 1 { entity E "e" { x: Z "x"; } }"#,
        r#"law MixLaw using MixSch {
  invariant required ok(a: E) { a.x == a.x }
  change c_mix(a: E, p: Z, flag: Bool) {
    allow a.x = if flag then 1 else 2;
  }
}"#,
        r#"archmap MixMap using MixSch {
  origin o1 observed via static_analysis @ "src/main.rs:1";
  snapshot s0 by o1 { subject a1: E { x = 1; } }
}"#,
    );
    let mix_ctx = make_ctx(&mix_ir, Some(&tmp.path), &ctrl);
    let (mix_res, _) = compile_and_run_solve(
        &mix_ctx,
        &SolveRequest {
            change: "MixLaw.c_mix".to_owned(),
            snapshot: Some("s0".to_owned()),
            mode: SolveMode::WhyNot {
                assignments: vec![WhyNotAssignment {
                    subject: "a1".to_owned(),
                    field: "x".to_owned(),
                    value: Some(IrValue::Int(3.into())),
                    raw_repr: "a1.x=3".to_owned(),
                }],
            },
            ..SolveRequest::default()
        },
    )
    .unwrap();
    assert_eq!(
        mix_res.verdict,
        Verdict::Undetermined,
        "mixed discrete+numeric algebraic why-not must fail closed, not Established: {:?}",
        mix_res.findings
    );
    assert!(!mix_res.proof_scope.as_ref().unwrap().reevaluation_verified);
    assert_valid(&mix_res);

    // 3. F-3: 非 allow スロット上書き時（a1.x=2,a1.y=5）に baseline 低下 goal を流用して偽の why_not_goal_violated を出さない
    // 4. F-4: スキップされた param-dependent goal で fixed_views_and_goals.passed == false
    // 5. F-8: 非線形 allow での未指定固定スロット帰属 + 複数連動スロット競合時の無関係スロット除外
    let z_ir = compile_inline(
        r#"schema ZSch version 1 {
  entity Quad "q" { x: Z "x"; y: Z "y"; z: Z "z"; w: Z "w"; }
}"#,
        r#"law ZLaw using ZSch {
  invariant required ok(a: Quad) { a.x == a.x }
  change c_ov_nonparam(a: Quad, p: Z, q: Z) {
    allow a.x = p + q;
    goal p == q;
    goal a.y' == 5;
  }
  change c_ov_param_ref(a: Quad, p: Z, q: Z) {
    allow a.x = p + q;
    goal p == a.y';
  }
  change c_skip_goal(a: Quad, p: Z) {
    allow a.x = 2 * p;
    goal p == 0;
  }
  change c_nl_pin(a: Quad, p: Z, q: Z) {
    allow a.x = p * q;
    allow a.y = p;
  }
  change c_multi_pin(a: Quad, p: Z, q: Z, r: Z) {
    allow a.x = p + q;
    allow a.y = p;
    allow a.z = q;
    allow a.w = r;
  }
  change c_disjoint_pin(a: Quad, p: Z, q: Z) {
    allow a.x = p;
    allow a.y = p;
    allow a.z = q;
    allow a.w = q + 1;
  }
  change c_only_pin(a: Quad, p: Z) {
    allow a.x = 2 * p + 1;
  }
  change c_unreach_miss(a: Quad, p: Z) {
    allow a.x = 2 * p;
    goal p == a.y';
  }
  change c_uniq_miss(a: Quad, p: Z) {
    allow a.x = 2 * p;
    goal p == a.y';
    goal p == 999;
  }
}"#,
        r#"archmap ZMap using ZSch {
  origin o1 observed via static_analysis @ "src/main.rs:1";
  snapshot s0 by o1 { subject a1: Quad { x = 0; y = 0; z = 0; w = 99; } }
}"#,
    );
    let z_ctx = make_ctx(&z_ir, Some(&tmp.path), &ctrl);
    let run_z = |ch: &str, assigns: Vec<(&str, Option<i64>)>| {
        let wn = assigns
            .into_iter()
            .map(|(f, v)| WhyNotAssignment {
                subject: "a1".to_owned(),
                field: f.to_owned(),
                value: v.map(|n| IrValue::Int(n.into())),
                raw_repr: match v {
                    Some(n) => format!("a1.{f}={n}"),
                    None => format!("a1.{f}=missing"),
                },
            })
            .collect();
        compile_and_run_solve(
            &z_ctx,
            &SolveRequest {
                change: ch.to_owned(),
                snapshot: Some("s0".to_owned()),
                mode: SolveMode::WhyNot { assignments: wn },
                ..SolveRequest::default()
            },
        )
        .unwrap()
    };

    // 3a. F-3: a1.x=2,a1.y=5 -> a1.y=5 は allow 外だが goal p==q と goal a.y'==5 は成立するので why_not_goal_violated は 0 件
    let (ov_np, _) = run_z("ZLaw.c_ov_nonparam", vec![("x", Some(2)), ("y", Some(5))]);
    assert_eq!(ov_np.verdict, Verdict::Refuted);
    assert!(
        ov_np
            .findings
            .iter()
            .any(|f| f.code == "why_not_allow_out_of_scope")
    );
    assert!(
        !ov_np
            .findings
            .iter()
            .any(|f| f.code == "why_not_goal_violated"),
        "overlay-satisfied goals must not emit spurious why_not_goal_violated: {:?}",
        ov_np.findings
    );
    assert_valid(&ov_np);

    // 3b. F-3: goal p == a.y' もターゲットオーバーレイ値 a1.y=5 で連立され (p=5, q=-3) で goal 違反なし
    let (ov_pr, _) = run_z("ZLaw.c_ov_param_ref", vec![("x", Some(2)), ("y", Some(5))]);
    assert_eq!(ov_pr.verdict, Verdict::Refuted);
    assert!(
        !ov_pr
            .findings
            .iter()
            .any(|f| f.code == "why_not_goal_violated"),
        "param goal referencing overridden non-allow slot must use overlay value: {:?}",
        ov_pr.findings
    );
    assert_valid(&ov_pr);

    // 4a. F-4: allow 到達不能で param-dependent goal をスキップした場合、fixed_views_and_goals は passed=false
    let (skip_res, skip_ev) = run_z("ZLaw.c_skip_goal", vec![("x", Some(3))]);
    assert_eq!(skip_res.verdict, Verdict::Refuted);
    assert!(
        skip_ev
            .applicability_checks
            .iter()
            .any(|c| c.name == "fixed_views_and_goals" && !c.passed),
        "skipped param-dependent goal must record fixed_views_and_goals passed=false: {:?}",
        skip_ev.applicability_checks
    );
    assert_valid(&skip_res);

    // 4b. F-4: 非代数 change の離散スカラーパラメータ参照 goal は黙殺せず Undetermined
    let fin_p_ir = compile_inline(
        r#"schema SwSch version 1 { entity Switch "s" { on: Bool "on"; } }"#,
        r#"law SwLaw using SwSch {
  invariant required ok(s: Switch) { s.on == s.on }
  change fin_p(s: Switch, flag: Bool) {
    allow s.on = true;
    goal flag == true;
  }
}"#,
        r#"archmap SwMap using SwSch {
  origin o1 observed via static_analysis @ "src/main.rs:1";
  snapshot s0 by o1 { subject s1: Switch { on = false; } }
}"#,
    );
    let fin_p_ctx = make_ctx(&fin_p_ir, Some(&tmp.path), &ctrl);
    let (fp_res, fp_ev) = compile_and_run_solve(
        &fin_p_ctx,
        &SolveRequest {
            change: "SwLaw.fin_p".to_owned(),
            snapshot: Some("s0".to_owned()),
            mode: SolveMode::WhyNot {
                assignments: vec![WhyNotAssignment {
                    subject: "s1".to_owned(),
                    field: "on".to_owned(),
                    value: Some(IrValue::Bool(true)),
                    raw_repr: "s1.on=true".to_owned(),
                }],
            },
            ..SolveRequest::default()
        },
    )
    .unwrap();
    assert_eq!(
        fp_res.verdict,
        Verdict::Undetermined,
        "non-algebraic change with unbound scalar param goal must be Undetermined: {:?}",
        fp_res.findings
    );
    assert!(
        fp_ev
            .applicability_checks
            .iter()
            .any(|c| c.name == "fixed_views_and_goals" && !c.passed)
    );
    assert_valid(&fp_res);

    // 5a. F-8: 非線形 allow (a.x = p*q; a.y = p; baseline a1.y=0) で a1.x=2 -> pinned_unspecified_slots に a1.y=0
    let (nl_pin, _) = compile_and_run_solve(
        &z_ctx,
        &SolveRequest {
            change: "ZLaw.c_nl_pin".to_owned(),
            snapshot: Some("s0".to_owned()),
            mode: SolveMode::WhyNot {
                assignments: vec![WhyNotAssignment {
                    subject: "a1".to_owned(),
                    field: "x".to_owned(),
                    value: Some(IrValue::Int(2.into())),
                    raw_repr: "a1.x=2".to_owned(),
                }],
            },
            ..SolveRequest::default()
        },
    )
    .unwrap();
    assert_eq!(nl_pin.verdict, Verdict::Refuted);
    let nl_f = nl_pin
        .findings
        .iter()
        .find(|f| f.code == "why_not_allow_out_of_scope")
        .expect("expected allow_out_of_scope for nonlinear pinned conflict");
    assert_eq!(
        wire_field(&nl_f.detail, "pinned_unspecified_slots"),
        Some(&WireJson::Arr(vec![WireJson::Str("a1.y=0".to_owned())])),
        "nonlinear conflict must attribute pinned a1.y=0: {:?}",
        nl_f.detail
    );
    assert_valid(&nl_pin);

    // 5b. F-8: 複数連動スロット競合 (a.x=p+q, a.y=p, a.z=q, a.w=r) で無関係な a1.w=99 を混入しない
    let (mp_pin, _) = compile_and_run_solve(
        &z_ctx,
        &SolveRequest {
            change: "ZLaw.c_multi_pin".to_owned(),
            snapshot: Some("s0".to_owned()),
            mode: SolveMode::WhyNot {
                assignments: vec![WhyNotAssignment {
                    subject: "a1".to_owned(),
                    field: "x".to_owned(),
                    value: Some(IrValue::Int(2.into())),
                    raw_repr: "a1.x=2".to_owned(),
                }],
            },
            ..SolveRequest::default()
        },
    )
    .unwrap();
    assert_eq!(mp_pin.verdict, Verdict::Refuted);
    let mp_f = mp_pin
        .findings
        .iter()
        .find(|f| f.code == "why_not_allow_out_of_scope")
        .expect("expected allow_out_of_scope for multi-pinned conflict");
    assert_eq!(
        wire_field(&mp_f.detail, "pinned_unspecified_slots"),
        Some(&WireJson::Arr(vec![
            WireJson::Str("a1.y=0".to_owned()),
            WireJson::Str("a1.z=0".to_owned()),
        ])),
        "unrelated pinned slot a1.w=99 must be excluded: {:?}",
        mp_f.detail
    );
    assert_valid(&mp_pin);

    // 6a. R2-1: 別連結成分の pinned 同士が矛盾 (a1.z=0, a1.w=99) -> 整合する a1.y=0 を誤帰属せず a1.z=0, a1.w=99 を抽出
    let (dj, _) = run_z("ZLaw.c_disjoint_pin", vec![("x", Some(0))]);
    assert_eq!(dj.verdict, Verdict::Refuted);
    let dj_f = dj
        .findings
        .iter()
        .find(|f| f.code == "why_not_allow_out_of_scope")
        .unwrap();
    assert_eq!(
        wire_field(&dj_f.detail, "pinned_unspecified_slots"),
        Some(&WireJson::Arr(vec![
            WireJson::Str("a1.z=0".to_owned()),
            WireJson::Str("a1.w=99".to_owned()),
        ])),
        "disjoint pinned conflict must blame a1.z/a1.w, not a1.y: {:?}",
        dj_f.detail
    );

    // 6b. R2-1: 非 allow スロットのみ指定時も未指定 allow baseline 矛盾 (a1.x=0) を pinned_unspecified_slots へ帰属
    let (op, _) = run_z("ZLaw.c_only_pin", vec![("y", Some(5))]);
    assert_eq!(op.verdict, Verdict::Refuted);
    let op_f = op
        .findings
        .iter()
        .find(|f| {
            f.code == "why_not_allow_out_of_scope"
                && wire_field(&f.detail, "reason")
                    == Some(&WireJson::Str("algebraic_allow_unreachable".to_owned()))
        })
        .expect("expected algebraic_allow_unreachable for pinned baseline a1.x=0");
    assert_eq!(
        wire_field(&op_f.detail, "pinned_unspecified_slots"),
        Some(&WireJson::Arr(vec![WireJson::Str("a1.x=0".to_owned())]))
    );

    // 7a. R2-2 シナリオ A: a1.y=missing があっても allow 像外 (a1.x=3) を短絡抑圧せず報告する
    let (um, um_ev) = run_z("ZLaw.c_unreach_miss", vec![("x", Some(3)), ("y", None)]);
    assert_eq!(um.verdict, Verdict::Refuted);
    assert!(um.findings.iter().any(|f| {
        f.code == "why_not_allow_out_of_scope"
            && wire_field(&f.detail, "reason")
                == Some(&WireJson::Str("algebraic_allow_unreachable".to_owned()))
    }));
    assert!(
        um_ev
            .applicability_checks
            .iter()
            .any(|c| c.name == "algebraic_allow_reachability" && c.passed)
    );

    // 7b. R2-2 シナリオ B: 一意解 p=1 確定時は a1.y=missing があっても別 goal (p == 999) 違反を抑圧しない
    let (qm, _) = run_z("ZLaw.c_uniq_miss", vec![("x", Some(2)), ("y", None)]);
    assert_eq!(qm.verdict, Verdict::Refuted);
    assert!(
        qm.findings
            .iter()
            .any(|f| f.code == "why_not_goal_violated"),
        "unique-solution goal violation must not be suppressed by a1.y=missing: {:?}",
        qm.findings
    );
}
