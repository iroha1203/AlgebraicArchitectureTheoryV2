//! Rerun2 指摘 Finding [2]（`when` ガード可変フィールド依存・空パラメータ `when`）および `Fp(p)` `open_repair` 回帰テスト。

use crate::common;

use archsig_common::control::{Checkpoint, Control, Signal};
use archsig_compiler::{
    CompileCtx, PlanObsMode, PlanObsRequest, VerifyRequest, compile_and_run_plan_obs,
    compile_and_run_verify,
};
use archsig_ir::{BackendKind, SourceFreshness, UndeterminedCode, UnifiedIr, Verdict};
use common::compile_inline;
use std::path::Path;

fn run_closed(
    ir: &UnifiedIr,
    snap: &str,
    target: &str,
    expose: &str,
    change: &str,
) -> archsig_ir::ResponseEnvelope {
    let ctx = CompileCtx {
        ir,
        state_dir: None::<&Path>,
        control: &Control::unlimited(),
        no_cache: true,
        no_fsync: false,
        source_freshness: SourceFreshness::Fresh,
    };
    compile_and_run_verify(
        &ctx,
        &VerifyRequest {
            snapshot: Some(snap.to_owned()),
            targets: vec![target.to_owned()],
            closed_scope: true,
            exposes: vec![expose.to_owned()],
            change: Some(change.to_owned()),
            ..VerifyRequest::default()
        },
    )
    .unwrap()
    .0
}

#[test]
fn finding2_open_repair_mutable_when_guard_and_ground_when_false() {
    let schema = r#"
schema S version 1 {
  entity Cell "セル" {
    a: Q "a";
    b: Q "b";
    k: Q "固定区分";
  }
}
"#;
    let law = r#"
law L using S {
  expose obs(c: Cell) {
    reads c.a, c.b, c.k;
  }
  // 変更可能フィールド c.a に依存する when ガード -> ApplicabilityConditionNotMet
  invariant required mutable_guard(c: Cell) when c.a == 0 {
    c.b == 2
  }
  // 変更不可フィールド c.k に依存し初期値で偽 -> 該当個体ゼロで EmptyInterpretationFiber
  invariant required fixed_guard_false(c: Cell) when c.k == 99 {
    c.b == 2
  }
  // entity_params 空 + when false -> EmptyInterpretationFiber（when 評価をスキップしない）
  invariant required ground_guard_false() when false {
    (0 : Q) == 1
  }
  change chg(c: Cell) cost 1 {
    allow c.a = 1 cost 1;
    fix c.b;
    fix c.k;
  }
}
"#;
    let map = r#"
archmap M using S {
  origin o observed via static_analysis @ "cell.rs:1-4";
  snapshot s1 by o {
    subject c1: Cell { a = 0; b = 0; k = 1; }
  }
}
"#;
    let ir = compile_inline(schema, law, map);

    // 1. mutable_guard must return Undetermined(ApplicabilityConditionNotMet), NOT false Refuted
    let env_mut = run_closed(&ir, "s1", "L.mutable_guard", "L.obs", "L.chg");
    assert_eq!(env_mut.verdict, Verdict::Undetermined);
    assert_eq!(
        env_mut.findings[0].code,
        UndeterminedCode::ApplicabilityConditionNotMet.as_str()
    );
    assert!(!env_mut.proof_scope.as_ref().unwrap().reevaluation_verified);

    // 2. fixed_guard_false skips c1 cleanly -> EmptyInterpretationFiber
    let env_fg = run_closed(&ir, "s1", "L.fixed_guard_false", "L.obs", "L.chg");
    assert_eq!(env_fg.verdict, Verdict::Undetermined);
    assert_eq!(
        env_fg.findings[0].code,
        UndeterminedCode::EmptyInterpretationFiber.as_str()
    );

    // 3. ground_guard_false (no entity params, when false) evaluates when -> EmptyInterpretationFiber
    let env_gg = run_closed(&ir, "s1", "L.ground_guard_false", "L.obs", "L.chg");
    assert_eq!(env_gg.verdict, Verdict::Undetermined);
    assert_eq!(
        env_gg.findings[0].code,
        UndeterminedCode::EmptyInterpretationFiber.as_str()
    );
}

#[test]
fn open_repair_fp_prime_field_equations_refuted_and_established() {
    let schema = r#"
schema S version 1 {
  entity FpCell "Fpセル" {
    a: Fp(5) "a";
  }
}
"#;
    let law = r#"
law L using S {
  expose obs(c: FpCell) {
    reads c.a;
  }
  // 2*a == 2 and a == 2 in Fp(5) -> a == 1 and a == 2 -> Refuted
  invariant required fp_bad(c: FpCell) {
    (2 mod 5) * c.a == 2 mod 5 and c.a == 2 mod 5
  }
  // 2*a == 4 and a == 2 in Fp(5) -> a == 2 -> Established
  invariant required fp_ok(c: FpCell) {
    (2 mod 5) * c.a == 4 mod 5 and c.a == 2 mod 5
  }
  change chg(c: FpCell) cost 1 {
    allow c.a = 2 mod 5 cost 1;
  }
}
"#;
    let map = r#"
archmap M using S {
  origin o observed via static_analysis @ "fp.rs:1-4";
  snapshot s1 by o {
    subject c1: FpCell { a = 0 mod 5; }
  }
}
"#;
    let ir = compile_inline(schema, law, map);

    let env_bad = run_closed(&ir, "s1", "L.fp_bad", "L.obs", "L.chg");
    assert_eq!(env_bad.verdict, Verdict::Refuted);
    assert!(env_bad.proof_scope.as_ref().unwrap().reevaluation_verified);

    let env_ok = run_closed(&ir, "s1", "L.fp_ok", "L.obs", "L.chg");
    assert_eq!(env_ok.verdict, Verdict::Established);
    assert!(env_ok.proof_scope.as_ref().unwrap().reevaluation_verified);
}

#[test]
fn open_repair_cross_param_allow_fix_and_fix_decl_do_not_misclassify() {
    let schema = r#"
schema S version 1 {
  entity Cell "セル" {
    a: Q "a";
    b: Q "b";
  }
}
"#;
    let map = r#"
archmap M using S {
  origin o observed via static_analysis @ "cell.rs:1-6";
  snapshot s1 by o {
    subject c1: Cell { a = 0; b = 0; }
    subject c2: Cell { a = 10; b = 0; }
  }
}
"#;

    // A. クロス変数 allow + fix (allow a.a / fix b.a): 違反対象に対して偽 Refuted にせず ApplicabilityConditionNotMet
    let law_cross = r#"
law L using S {
  expose obs(c: Cell) {
    reads c.a;
  }
  invariant required eq_a(c: Cell) {
    c.a == 10
  }
  change mix(a: Cell, b: Cell) cost 1 {
    allow a.a = 10 cost 1;
    fix b.a;
  }
}
"#;
    let ir_cross = compile_inline(schema, law_cross, map);
    let env_cross = run_closed(&ir_cross, "s1", "L.eq_a", "L.obs", "L.mix");
    assert_eq!(
        env_cross.verdict,
        Verdict::Undetermined,
        "cross-param allow+fix must not emit false Refuted: {env_cross:?}"
    );
    assert_eq!(
        env_cross.findings[0].code,
        UndeterminedCode::ApplicabilityConditionNotMet.as_str()
    );

    // B. fix <View> (FixDecl): 偽 Established にせず ApplicabilityConditionNotMet
    let law_fix_decl = r#"
law L using S {
  expose obs(c: Cell) {
    reads c.a, c.b;
  }
  view sum_v(c: Cell): Q = c.a + c.b;
  invariant required eq_a(c: Cell) {
    c.a == 10
  }
  change keep_sum(c: Cell) cost 1 {
    allow c.a = 10 cost 1;
    allow c.b = 0 cost 1;
    fix sum_v;
  }
}
"#;
    let ir_fix_decl = compile_inline(schema, law_fix_decl, map);
    let env_fix_decl = run_closed(&ir_fix_decl, "s1", "L.eq_a", "L.obs", "L.keep_sum");
    assert_eq!(
        env_fix_decl.verdict,
        Verdict::Undetermined,
        "fix <View> must not emit false Established: {env_fix_decl:?}"
    );
    assert_eq!(
        env_fix_decl.findings[0].code,
        UndeterminedCode::ApplicabilityConditionNotMet.as_str()
    );
}

#[test]
fn partial_quantifier_interrupted_propagates_as_interrupted_not_exit65() {
    let schema = r#"
schema S version 1 {
  entity Flag "フラグ" {
    f: Bool "f";
  }
}
"#;
    let law = r#"
law L using S {
  invariant required flag_ok(x: Flag) {
    x.f == true
  }
}
"#;
    let map = r#"
archmap M using S {
  origin o observed via static_analysis @ "flag.rs:1-4";
  snapshot s1 by o {
    subject s1_flag: Flag { }
  }
}
"#;
    let ir = compile_inline(schema, law, map);

    // Control probe that triggers SIGINT at the N-th FiniteIteration checkpoint
    // (`trigger_at = 1` for `plan-obs` -> `collect_finite_slot_domains`;
    // `trigger_at = 4` for `verify` -> passes `evaluate_invariants` + `partial_lower` slot scan,
    // entering `build_verify_quantifier_spec`)
    let make_fin_ctrl = |trigger_at: usize| {
        let mut seen = 0usize;
        Control::new(move |cp| {
            if matches!(cp, Checkpoint::FiniteIteration) {
                seen += 1;
                if seen >= trigger_at {
                    return Some(Signal::Int);
                }
            }
            None
        })
    };

    let ctrl_po = make_fin_ctrl(1);
    let ctx_po = CompileCtx {
        ir: &ir,
        state_dir: None::<&Path>,
        control: &ctrl_po,
        no_cache: true,
        no_fsync: false,
        source_freshness: SourceFreshness::Fresh,
    };
    let (env_po, _) = compile_and_run_plan_obs(
        &ctx_po,
        &PlanObsRequest {
            mode: PlanObsMode::Needed,
            snapshot: Some("s1".to_owned()),
            targets: vec!["L.flag_ok".to_owned()],
            ..PlanObsRequest::default()
        },
    )
    .expect("plan-obs interrupted inside partial_quantifier must return Ok envelope, not exit 65");
    assert_eq!(env_po.verdict, Verdict::Interrupted);
    assert_eq!(env_po.exit_code, 130);
    assert!(
        env_po
            .proof_scope
            .as_ref()
            .unwrap()
            .backends_used
            .contains(&BackendKind::Partial)
    );

    let ctrl_v = make_fin_ctrl(4);
    let ctx_v = CompileCtx {
        ir: &ir,
        state_dir: None::<&Path>,
        control: &ctrl_v,
        no_cache: true,
        no_fsync: false,
        source_freshness: SourceFreshness::Fresh,
    };
    let (env_v, _) = compile_and_run_verify(
        &ctx_v,
        &VerifyRequest {
            snapshot: Some("s1".to_owned()),
            targets: vec!["L.flag_ok".to_owned()],
            ..VerifyRequest::default()
        },
    )
    .expect("verify interrupted inside partial_lower must return Ok envelope");
    assert_eq!(env_v.verdict, Verdict::Interrupted);
    assert_eq!(env_v.exit_code, 130);
    assert!(
        env_v
            .proof_scope
            .as_ref()
            .unwrap()
            .backends_used
            .contains(&BackendKind::Partial),
        "expected verify interrupt inside partial_lower/partial_quantifier, got {:?}",
        env_v.proof_scope
    );
}
