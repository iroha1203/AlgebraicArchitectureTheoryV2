//! Issue #7005 Wave 2（S-1・S-2・S-4・P-12）回帰テスト:
//! - S-1: 自由パラメータとパラメータ参照 `goal` の連立求解および fail-closed `undetermined`
//! - S-2: 完全パッチ照会（未指定 `allow` スロットの欠測 baseline -> `unobserved_dependency` + `missing_slots`、
//!   baseline 固定された未指定連動スロットとの競合帰属）
//! - S-4: `why-not` の実 `applicability_checks`・独立再評価・偽 `verified=true` 禁止
//! - P-12: `=missing` 割当、`invertible` 違反分類（`why_not_goal_violated`）、`max_fp_points` 上限超過

mod common;

use archsig_common::control::Control;
use archsig_compiler::{CompileCtx, SolveRequest, WhyNotAssignment, compile_and_run_solve};
use archsig_ir::{IrValue, SourceFreshness, Verdict, WireJson, validate_finding_detail};
use common::{TempDir, compile_inline};
use std::path::Path;

fn make_ctx<'a>(
    ir: &'a archsig_ir::UnifiedIr,
    state_dir: Option<&'a Path>,
    control: &'a Control,
) -> CompileCtx<'a> {
    CompileCtx {
        ir,
        state_dir,
        control,
        no_cache: true,
        no_fsync: false,
        source_freshness: SourceFreshness::Fresh,
    }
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
  change c_fp(a: Pair, p: Fp(5), q: Fp(5)) {
    allow a.f = p + q;
    goal p == q;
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
                why_not: vec![WhyNotAssignment {
                    subject: "a1".to_owned(),
                    field: "x".to_owned(),
                    value: Some(IrValue::Int(val.into())),
                    raw_repr: format!("a1.x={val}"),
                }],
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
            why_not: vec![WhyNotAssignment {
                subject: "a1".to_owned(),
                field: "x".to_owned(),
                value: Some(IrValue::Int(3.into())),
                raw_repr: "a1.x=3".to_owned(),
            }],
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

    // 3. 自由パラメータ + 非等式 `goal p > 10` で特殊解 (2,0) が不成立でも誤った Refuted にせず Undetermined
    let (ineq, _) = compile_and_run_solve(
        &ctx,
        &SolveRequest {
            change: "L.c_ineq".to_owned(),
            snapshot: Some("s0".to_owned()),
            why_not: vec![WhyNotAssignment {
                subject: "a1".to_owned(),
                field: "x".to_owned(),
                value: Some(IrValue::Int(2.into())),
                raw_repr: "a1.x=2".to_owned(),
            }],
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
            why_not: vec![WhyNotAssignment {
                subject: "c1".to_owned(),
                field: "f".to_owned(),
                value: Some(IrValue::Fp {
                    value: 4u32.into(),
                    modulus: 5u32.into(),
                }),
                raw_repr: "c1.f=4 mod 5".to_owned(),
            }],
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
  change big_fp(a: Pair, p: Fp(7), q: Fp(7), r: Fp(7)) {
    allow a.f = p + q + r;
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
            why_not: vec![WhyNotAssignment {
                subject: "a1".to_owned(),
                field: "y".to_owned(),
                value: Some(IrValue::Int(3.into())),
                raw_repr: "a1.y=3".to_owned(),
            }],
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
            why_not: vec![WhyNotAssignment {
                subject: "a1".to_owned(),
                field: "x".to_owned(),
                value: Some(IrValue::Int(2.into())),
                raw_repr: "a1.x=2".to_owned(),
            }],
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
            why_not: vec![WhyNotAssignment {
                subject: "a1".to_owned(),
                field: "x".to_owned(),
                value: Some(IrValue::Int(1.into())),
                raw_repr: "a1.x=1".to_owned(),
            }],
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
            why_not: vec![WhyNotAssignment {
                subject: "a1".to_owned(),
                field: "x".to_owned(),
                value: None,
                raw_repr: "a1.x=missing".to_owned(),
            }],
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
            why_not: vec![WhyNotAssignment {
                subject: "c1".to_owned(),
                field: "f".to_owned(),
                value: Some(IrValue::Fp {
                    value: 1u32.into(),
                    modulus: 7u32.into(),
                }),
                raw_repr: "c1.f=1 mod 7".to_owned(),
            }],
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
            why_not: vec![WhyNotAssignment {
                subject: "a1".to_owned(),
                field: "y".to_owned(),
                value: Some(IrValue::Int(99.into())),
                raw_repr: "a1.y=99".to_owned(),
            }],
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
