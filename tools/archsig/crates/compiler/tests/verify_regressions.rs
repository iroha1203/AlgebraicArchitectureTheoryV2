//! `tool-review` 指摘事項（`B-1`〜`B-5`・Notes 1〜2）に対する敵対回帰テスト。

use crate::common;

use archsig_common::control::Control;
use archsig_compiler::{VerifyMode, VerifyRequest, compile_and_run_verify};
use archsig_ir::store::{StoredHandle, save_handle};
use archsig_ir::{
    BackendKind, CandidateEntry, InterruptKind, IrValue, UndeterminedCode, UnifiedIr, Verdict,
    WireJson, encode_ir_value, resolve_exit_code,
};
use archsig_lang::error::LangExitKind;
use common::{TempDir, compile_inline};
use num_bigint::BigInt;
use std::collections::BTreeMap;
use std::path::Path;
use std::time::Duration;

fn run_verify(
    ir: &UnifiedIr,
    state_dir: Option<&Path>,
    req: &VerifyRequest,
    control: &Control,
) -> archsig_ir::IrResult<(archsig_ir::ResponseEnvelope, archsig_ir::EvidenceDoc)> {
    let ctx = common::test_ctx_with_state(ir, state_dir, control);
    compile_and_run_verify(&ctx, req)
}

#[test]
fn b1_open_repair_optional_reads_boundary_leak_unrelated_allow_multi_subject_and_halfspace() {
    let tmp = TempDir::new("b1");
    let schema = r#"
schema S version 1 {
  entity Cell "セル" {
    a: Q "a";
    b: Q "b";
    ext: Q "ext";
  }
}
"#;
    let map = r#"
archmap M using S {
  origin o observed via static_analysis @ "cell.rs:1-10";
  snapshot s1 by o {
    subject c1: Cell { a = 10; b = 2; ext = 5; }
    subject c2: Cell { a = 1; b = 9; ext = 5; }
  }
}
"#;

    // 1. optional_reads のみのフィールドは公開扱いにならない -> ApplicabilityConditionNotMet
    let law_opt = r#"
law L using S {
  expose obs(c: Cell) {
    reads c.a;
    optional_reads c.b cost 1;
  }
  invariant required check_b(c: Cell) {
    c.b == 2
  }
  change chg(c: Cell) cost 1 {
    fix c.a;
  }
}
"#;
    let ir_opt = compile_inline(schema, law_opt, map);
    let (env_opt, _) = run_verify(
        &ir_opt,
        Some(&tmp.path),
        &VerifyRequest {
            snapshot: Some("s1".to_owned()),
            targets: vec!["L.check_b".to_owned()],
            mode: VerifyMode::ClosedScope {
                exposes: vec!["L.obs".to_owned()],
                change: Some("L.chg".to_owned()),
            },
            ..VerifyRequest::default()
        },
        &Control::unlimited(),
    )
    .unwrap();
    assert_eq!(env_opt.verdict, Verdict::Undetermined);
    assert_eq!(
        env_opt.findings[0].code,
        UndeterminedCode::ApplicabilityConditionNotMet.as_str()
    );
    assert!(!env_opt.proof_scope.as_ref().unwrap().reevaluation_verified);

    // 2. expose 外かつ fix 未指定の外部フィールド参照は境界漏れ
    let law_leak = r#"
law L using S {
  expose obs(c: Cell) {
    reads c.a;
  }
  invariant required check_ext(c: Cell) {
    c.ext == 5
  }
  change chg(c: Cell) cost 1 {
    allow c.a = 10 cost 1;
  }
}
"#;
    let ir_leak = compile_inline(schema, law_leak, map);
    let (env_leak, _) = run_verify(
        &ir_leak,
        Some(&tmp.path),
        &VerifyRequest {
            snapshot: Some("s1".to_owned()),
            targets: vec!["L.check_ext".to_owned()],
            mode: VerifyMode::ClosedScope {
                exposes: vec!["L.obs".to_owned()],
                change: Some("L.chg".to_owned()),
            },
            ..VerifyRequest::default()
        },
        &Control::unlimited(),
    )
    .unwrap();
    assert_eq!(env_leak.verdict, Verdict::Undetermined);
    assert_eq!(
        env_leak.findings[0].code,
        UndeterminedCode::ApplicabilityConditionNotMet.as_str()
    );

    // 3. 同一 expose に無関係な allow c.b があっても、inv が fix c.a のみ依存なら Refuted（偽 Established にならない）
    //    かつ 2 個体目 c2 だけ破綻・連言の 2 式目破綻を検出できる
    let law_multi = r#"
law L using S {
  expose obs(c: Cell) {
    reads c.a, c.b;
  }
  invariant required check_both(c: Cell) {
    c.a == 10 and c.b == 2
  }
  change chg(c: Cell) cost 1 {
    fix c.a;
    allow c.b = 2 cost 1;
  }
}
"#;
    let ir_multi = compile_inline(schema, law_multi, map);
    let (env_multi, _) = run_verify(
        &ir_multi,
        Some(&tmp.path),
        &VerifyRequest {
            snapshot: Some("s1".to_owned()),
            targets: vec!["L.check_both".to_owned()],
            mode: VerifyMode::ClosedScope {
                exposes: vec!["L.obs".to_owned()],
                change: Some("L.chg".to_owned()),
            },
            ..VerifyRequest::default()
        },
        &Control::unlimited(),
    )
    .unwrap();
    assert_eq!(env_multi.verdict, Verdict::Refuted);
    assert!(
        env_multi
            .proof_scope
            .as_ref()
            .unwrap()
            .reevaluation_verified
    );

    // 4. 連言 2 式目だけ fix 側が破綻している場合も Refuted
    let law_conj2 = r#"
law L using S {
  expose obs(c: Cell) {
    reads c.a, c.b;
  }
  invariant required check_both(c: Cell) {
    c.a == 10 and c.b == 2
  }
  change chg(c: Cell) cost 1 {
    allow c.a = 10 cost 1;
    fix c.b;
  }
}
"#;
    let ir_conj2 = compile_inline(schema, law_conj2, map);
    let (env_conj2, _) = run_verify(
        &ir_conj2,
        Some(&tmp.path),
        &VerifyRequest {
            snapshot: Some("s1".to_owned()),
            targets: vec!["L.check_both".to_owned()],
            mode: VerifyMode::ClosedScope {
                exposes: vec!["L.obs".to_owned()],
                change: Some("L.chg".to_owned()),
            },
            ..VerifyRequest::default()
        },
        &Control::unlimited(),
    )
    .unwrap();
    assert_eq!(env_conj2.verdict, Verdict::Refuted);

    // 5. RationalHalfspace (>= 不等式) は ApplicabilityConditionNotMet
    let law_hs = r#"
law L using S {
  expose obs(c: Cell) {
    reads c.a;
  }
  invariant required hs(c: Cell) {
    c.a >= 10
  }
  change chg(c: Cell) cost 1 {
    fix c.a;
  }
}
"#;
    let ir_hs = compile_inline(schema, law_hs, map);
    let (env_hs, _) = run_verify(
        &ir_hs,
        Some(&tmp.path),
        &VerifyRequest {
            snapshot: Some("s1".to_owned()),
            targets: vec!["L.hs".to_owned()],
            mode: VerifyMode::ClosedScope {
                exposes: vec!["L.obs".to_owned()],
                change: Some("L.chg".to_owned()),
            },
            ..VerifyRequest::default()
        },
        &Control::unlimited(),
    )
    .unwrap();
    assert_eq!(env_hs.verdict, Verdict::Undetermined);
    assert_eq!(
        env_hs.findings[0].code,
        UndeterminedCode::ApplicabilityConditionNotMet.as_str()
    );
}

#[test]
fn b2_partial_multi_invariant_no_candidate_leak_when_guard_overlay_and_multi_subject() {
    let tmp = TempDir::new("b2");

    // 1. 複数不変条件: inv1 (affine tautology) + inv2 (dep missing) -> Undetermined
    //    かつ inv1 (affine tautology) + inv3 (affine contradiction) -> Refuted
    let schema = r#"
schema S version 1 {
  entity Pair "ペア" {
    x: Q "x";
    y: Q "y";
    active: Bool "active";
  }
}
"#;
    let law = r#"
law L using S {
  invariant required taut(p: Pair) {
    p.x + p.y - p.y == 1
  }
  invariant required need_y(p: Pair) {
    p.x + p.y == 10
  }
  invariant required contra(p: Pair) {
    p.x + p.y - p.y == 2
  }
  invariant required guarded_aff(p: Pair) when p.active {
    p.x + p.y - p.y == 1
  }
}
"#;
    let map = r#"
archmap M using S {
  origin o observed via static_analysis @ "pair.rs:1-5";
  snapshot s1 by o {
    subject p1: Pair { x = 1; active = true; }
    subject p2: Pair { x = 1; active = true; }
  }
}
"#;
    let ir = compile_inline(schema, law, map);

    let (env_two_undet, _) = run_verify(
        &ir,
        Some(&tmp.path),
        &VerifyRequest {
            snapshot: Some("s1".to_owned()),
            targets: vec!["L.taut".to_owned(), "L.need_y".to_owned()],
            ..VerifyRequest::default()
        },
        &Control::unlimited(),
    )
    .unwrap();
    assert_eq!(env_two_undet.verdict, Verdict::Undetermined);
    assert!(
        env_two_undet
            .findings
            .iter()
            .any(|f| f.code == UndeterminedCode::UnobservedDependency.as_str())
    );

    let (env_two_refuted, _) = run_verify(
        &ir,
        Some(&tmp.path),
        &VerifyRequest {
            snapshot: Some("s1".to_owned()),
            targets: vec!["L.taut".to_owned(), "L.contra".to_owned()],
            ..VerifyRequest::default()
        },
        &Control::unlimited(),
    )
    .unwrap();
    assert_eq!(env_two_refuted.verdict, Verdict::Refuted);

    // 2. Affine で when ガードが欠測に依存 -> UnobservedDependency（when 欠測でも Established にしない）
    let map_miss_when = r#"
archmap M using S {
  origin o observed via static_analysis @ "pair.rs:1-5";
  snapshot s1 by o {
    subject p1: Pair { x = 1; }
  }
}
"#;
    let ir_mw = compile_inline(schema, law, map_miss_when);
    let (env_mw, _) = run_verify(
        &ir_mw,
        Some(&tmp.path),
        &VerifyRequest {
            snapshot: Some("s1".to_owned()),
            targets: vec!["L.guarded_aff".to_owned()],
            ..VerifyRequest::default()
        },
        &Control::unlimited(),
    )
    .unwrap();
    assert_eq!(env_mw.verdict, Verdict::Undetermined);
    assert_eq!(
        env_mw.findings[0].code,
        UndeterminedCode::UnobservedDependency.as_str()
    );

    // 3. Finite partial に candidate を混ぜない（単一 llm candidate があっても UnobservedDependency）
    let schema_fin = r#"
schema S version 1 {
  data Mode "モード" { A "A"; B "B"; }
  entity Box "箱" {
    mode: Mode "mode";
    flag: Bool "flag";
  }
}
"#;
    let law_fin = r#"
law L using S {
  invariant required check_mode(b: Box) {
    b.mode == Mode.A
  }
}
"#;
    let map_fin = r#"
archmap M using S {
  origin sa observed via static_analysis @ "box.rs:1-2";
  origin llm proposed via llm_candidate @ "box.rs:3-4";
  snapshot s1 by sa {
    subject b1: Box { flag = true; }
    candidate b1.mode = Mode.A by llm;
  }
}
"#;
    let ir_fin = compile_inline(schema_fin, law_fin, map_fin);
    let (env_fin, _) = run_verify(
        &ir_fin,
        Some(&tmp.path),
        &VerifyRequest {
            snapshot: Some("s1".to_owned()),
            targets: vec!["L.check_mode".to_owned()],
            ..VerifyRequest::default()
        },
        &Control::unlimited(),
    )
    .unwrap();
    assert_eq!(env_fin.verdict, Verdict::Undetermined);
    assert_eq!(
        env_fin.findings[0].code,
        UndeterminedCode::UnobservedDependency.as_str()
    );

    // 4. --on <handle>#0 オーバーレイで need_y が partial 経由でも反映される
    let payload = WireJson::obj([
        ("snapshot", WireJson::Str("s1".to_owned())),
        (
            "assignments",
            WireJson::Arr(vec![
                WireJson::obj([
                    ("subject", WireJson::Str("p1".to_owned())),
                    ("field", WireJson::Str("y".to_owned())),
                    (
                        "value",
                        encode_ir_value(&IrValue::Rat(
                            archsig_ir::IrRat::try_new(BigInt::from(9), BigInt::from(1)).unwrap(),
                        )),
                    ),
                ]),
                WireJson::obj([
                    ("subject", WireJson::Str("p2".to_owned())),
                    ("field", WireJson::Str("y".to_owned())),
                    (
                        "value",
                        encode_ir_value(&IrValue::Rat(
                            archsig_ir::IrRat::try_new(BigInt::from(9), BigInt::from(1)).unwrap(),
                        )),
                    ),
                ]),
            ]),
        ),
    ]);
    let mut base_env = env_two_undet;
    base_env.handle = Some("h_sol_020000000000".to_owned());
    base_env.candidates = vec![CandidateEntry {
        index: 0,
        kind: "repair".to_owned(),
        label: "fill_y".to_owned(),
        cost: Some("1".to_owned()),
        payload,
    }];
    save_handle(
        &tmp.path,
        &StoredHandle {
            handle: "h_sol_020000000000".to_owned(),
            command: "solve".to_owned(),
            ir_digest: ir.ir_digest.clone(),
            envelope: base_env,
        },
    )
    .unwrap();
    let (env_ov, _) = run_verify(
        &ir,
        Some(&tmp.path),
        &VerifyRequest {
            snapshot: Some("s1".to_owned()),
            targets: vec!["L.need_y".to_owned()],
            on_handle: Some("h_sol_020000000000#0".to_owned()),
            ..VerifyRequest::default()
        },
        &Control::unlimited(),
    )
    .unwrap();
    assert_eq!(env_ov.verdict, Verdict::Established);
    assert_eq!(
        env_ov.proof_scope.as_ref().unwrap().backends_used,
        vec![BackendKind::BasicEval]
    );
}

#[test]
fn b3_poly_lower_ignores_unused_mixed_fields_and_checks_annotated_ty() {
    let tmp = TempDir::new("b3");
    // cnt: Z と amount: Q が同一エンティティにあっても amount のみ使う open_repair(Q) が通り、
    // さらにエンティティ属性参照なしの (0 : Q) 型注釈も CoeffDomain::Q と判定される
    let schema = r#"
schema S version 1 {
  entity Mixed "混合エンティティ" {
    cnt: Z "整数件数";
    amount: Q "有理額";
  }
}
"#;
    let law = r#"
law L using S {
  expose obs(m: Mixed) {
    reads m.amount;
  }
  invariant required check_amt(m: Mixed) {
    m.amount == (10 : Q)
  }
  invariant required pure_q_ann(m: Mixed) {
    (0 : Q) == 1
  }
  change fix_amt(m: Mixed) cost 1 {
    fix m.amount;
  }
}
"#;
    let map = r#"
archmap M using S {
  origin o observed via static_analysis @ "mix.rs:1-2";
  snapshot s1 by o {
    subject m1: Mixed {
      cnt = 3;
      amount = 5;
    }
  }
}
"#;
    let ir = compile_inline(schema, law, map);
    let (env, _) = run_verify(
        &ir,
        Some(&tmp.path),
        &VerifyRequest {
            snapshot: Some("s1".to_owned()),
            targets: vec!["L.check_amt".to_owned()],
            mode: VerifyMode::ClosedScope {
                exposes: vec!["L.obs".to_owned()],
                change: Some("L.fix_amt".to_owned()),
            },
            ..VerifyRequest::default()
        },
        &Control::unlimited(),
    )
    .unwrap();
    assert_eq!(env.verdict, Verdict::Refuted);

    let (env_ann, _) = run_verify(
        &ir,
        Some(&tmp.path),
        &VerifyRequest {
            snapshot: Some("s1".to_owned()),
            targets: vec!["L.pure_q_ann".to_owned()],
            mode: VerifyMode::ClosedScope {
                exposes: vec!["L.obs".to_owned()],
                change: Some("L.fix_amt".to_owned()),
            },
            ..VerifyRequest::default()
        },
        &Control::unlimited(),
    )
    .unwrap();
    assert_eq!(env_ann.verdict, Verdict::Refuted);
}

#[test]
fn b4_safe_scheme_all_coord_dual_probe_finding_and_applicability_exit2() {
    let tmp = TempDir::new("b4");
    let schema = r#"
schema S version 1 {
  entity TwoVar "2変数" {
    a: Q "a";
    b: Q "b";
  }
}
"#;
    let law = r#"
law L using S {
  invariant required check_second(t: TwoVar) {
    t.b == 5
  }
  operation noop(t: TwoVar) {
    t.a' = t.a;
  }
}
"#;
    let map = r#"
archmap M using S {
  origin o observed via static_analysis @ "twovar.rs:1-2";
  snapshot s1 by o {
    subject tv: TwoVar { a = 1; b = 5; }
  }
}
"#;
    let ir = compile_inline(schema, law, map);
    let (env_dual, _) = run_verify(
        &ir,
        Some(&tmp.path),
        &VerifyRequest {
            snapshot: Some("s1".to_owned()),
            targets: vec!["L.check_second".to_owned()],
            mode: VerifyMode::SafeScheme {
                entity: Some("TwoVar".to_owned()),
                param_vals: std::collections::BTreeMap::new(),
                dual_probe: true,
            },
            ..VerifyRequest::default()
        },
        &Control::unlimited(),
    )
    .unwrap();
    assert_eq!(env_dual.verdict, Verdict::Refuted);
    assert!(
        env_dual
            .findings
            .iter()
            .any(|f| f.code == "safe_scheme_dual_counterexample_word"),
        "expected safe_scheme_dual_counterexample_word in {:?}",
        env_dual.findings
    );

    // when ガード付き不変条件や不等式 -> exit 65 ではなく Undetermined(ApplicabilityConditionNotMet) (exit 2)
    let law_when = r#"
law L using S {
  invariant required guarded(t: TwoVar) when t.a >= 0 {
    t.b == 5
  }
  operation noop(t: TwoVar) {
    t.a' = t.a;
  }
}
"#;
    let ir_when = compile_inline(schema, law_when, map);
    let (env_when, _) = run_verify(
        &ir_when,
        Some(&tmp.path),
        &VerifyRequest {
            snapshot: Some("s1".to_owned()),
            targets: vec!["L.guarded".to_owned()],
            mode: VerifyMode::SafeScheme {
                entity: Some("TwoVar".to_owned()),
                param_vals: std::collections::BTreeMap::new(),
                dual_probe: false,
            },
            ..VerifyRequest::default()
        },
        &Control::unlimited(),
    )
    .unwrap();
    assert_eq!(env_when.verdict, Verdict::Undetermined);
    assert_eq!(
        env_when.findings[0].code,
        UndeterminedCode::ApplicabilityConditionNotMet.as_str()
    );
    assert_eq!(
        resolve_exit_code(env_when.verdict, env_when.interrupt_kind).unwrap(),
        2
    );
    assert!(!env_when.proof_scope.as_ref().unwrap().reevaluation_verified);
}

#[test]
fn b5_ambiguous_snapshot_usage_exit64_scalar_param_preserves_code_and_eval_timeout() {
    let tmp = TempDir::new("b5");

    // 1. ambiguous_default_snapshot -> ExitCode::Usage (64)
    let schema = r#"
schema S version 1 {
  entity E "E" { x: Z "x"; }
}
"#;
    let law_ambig = r#"
law L using S {
  invariant required pos(e: E) { e.x >= 0 }
}
"#;
    let map_ambig = r#"
archmap M using S {
  origin o observed via static_analysis @ "e.rs:1-2";
  snapshot v1 by o { subject s: E { x = 1; } }
  snapshot v2 by o { subject s: E { x = 2; } }
}
"#;
    let ir_ambig = compile_inline(schema, law_ambig, map_ambig);
    let err = run_verify(
        &ir_ambig,
        Some(&tmp.path),
        &VerifyRequest::default(),
        &Control::unlimited(),
    )
    .unwrap_err();
    assert_eq!(err.exit, LangExitKind::Usage);
    assert_eq!(err.code, "ambiguous_default_snapshot");

    // 2. scalar_params 付き不変条件 -> FiniteEnumerationOutOfScope が partial に上書きされない
    let law_sp = r#"
law L using S {
  view id_v(e: E): Z = e.x;
  invariant required miss_inv(e: E) { e.x >= 0 }
  invariant required scalar_inv(e: E, k: Z) { e.x >= k }
}
"#;
    let map_sp = r#"
archmap M using S {
  origin o observed via static_analysis @ "e.rs:1-2";
  snapshot v1 by o { subject s: E {} }
}
"#;
    let ir_sp = compile_inline(schema, law_sp, map_sp);
    let (env_sp, _) = run_verify(
        &ir_sp,
        Some(&tmp.path),
        &VerifyRequest {
            snapshot: Some("v1".to_owned()),
            targets: vec!["L.miss_inv".to_owned(), "L.scalar_inv".to_owned()],
            ..VerifyRequest::default()
        },
        &Control::unlimited(),
    )
    .unwrap();
    assert_eq!(env_sp.verdict, Verdict::Undetermined);
    assert!(
        env_sp
            .findings
            .iter()
            .any(|f| f.code == UndeterminedCode::FiniteEnumerationOutOfScope.as_str())
    );
    assert!(!env_sp.proof_scope.as_ref().unwrap().reevaluation_verified);

    // 3. `--eval` タイムアウト中断が exit 124 Interrupted を返す
    let ctrl_timeout = Control::unlimited().with_timeout(Duration::from_nanos(1));
    std::thread::sleep(Duration::from_millis(5));
    let mut binds = BTreeMap::new();
    binds.insert("e".to_owned(), ("v1".to_owned(), "s".to_owned()));
    let (env_eval_int, _) = run_verify(
        &ir_sp,
        Some(&tmp.path),
        &VerifyRequest {
            snapshot: Some("v1".to_owned()),
            bindings: binds,
            mode: VerifyMode::EvalView {
                view: "L.id_v".to_owned(),
            },
            ..VerifyRequest::default()
        },
        &ctrl_timeout,
    )
    .unwrap();
    assert_eq!(env_eval_int.verdict, Verdict::Interrupted);
    assert_eq!(env_eval_int.interrupt_kind, Some(InterruptKind::Timeout));
    assert_eq!(
        resolve_exit_code(env_eval_int.verdict, env_eval_int.interrupt_kind).unwrap(),
        124
    );
}

#[test]
fn f1_f3_f5_open_repair_shared_var_coeffs_empty_fiber_and_finite_partial_unused_fields() {
    let tmp = TempDir::new("f135");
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
  origin o observed via static_analysis @ "cell.rs:1-4";
  snapshot s1 by o {
    subject c1: Cell { a = 0; b = 0; }
  }
  snapshot s_empty by o {
  }
}
"#;

    // 1. F-1: 同一 allow 変数に対する連言矛盾 c.a == 0 and c.a == 1 -> Refuted（偽 Established にならない）
    let law_contra_same = r#"
law L using S {
  expose obs(c: Cell) { reads c.a; }
  invariant required contra(c: Cell) { c.a == 0 and c.a == 1 }
  change chg(c: Cell) cost 1 { allow c.a = 0 cost 1; }
}
"#;
    let ir_cs = compile_inline(schema, law_contra_same, map);
    let (env_cs, _) = run_verify(
        &ir_cs,
        Some(&tmp.path),
        &VerifyRequest {
            snapshot: Some("s1".to_owned()),
            targets: vec!["L.contra".to_owned()],
            mode: VerifyMode::ClosedScope {
                exposes: vec!["L.obs".to_owned()],
                change: Some("L.chg".to_owned()),
            },
            ..VerifyRequest::default()
        },
        &Control::unlimited(),
    )
    .unwrap();
    assert_eq!(env_cs.verdict, Verdict::Refuted);

    // 2. F-1: 非単位係数での矛盾 (2 * c.a == 2 and c.a == 2) -> Refuted
    //         非単位係数での可解 (2 * c.a == 4 and c.a == 2) -> Established
    //         2 変数線形連立可解 (c.a + c.b == 0 and c.a - c.b == 2) -> Established
    let law_lin = r#"
law L using S {
  expose obs(c: Cell) { reads c.a, c.b; }
  invariant required coeff_bad(c: Cell) { 2 * c.a == 2 and c.a == 2 }
  invariant required coeff_ok(c: Cell) { 2 * c.a == 4 and c.a == 2 }
  invariant required two_var_ok(c: Cell) { c.a + c.b == 0 and c.a - c.b == 2 }
  change chg(c: Cell) cost 1 {
    allow c.a = 0 cost 1;
    allow c.b = 0 cost 1;
  }
}
"#;
    let ir_lin = compile_inline(schema, law_lin, map);
    for (tgt, expected) in [
        ("L.coeff_bad", Verdict::Refuted),
        ("L.coeff_ok", Verdict::Established),
        ("L.two_var_ok", Verdict::Established),
    ] {
        let (env, _) = run_verify(
            &ir_lin,
            Some(&tmp.path),
            &VerifyRequest {
                snapshot: Some("s1".to_owned()),
                targets: vec![tgt.to_owned()],
                mode: VerifyMode::ClosedScope {
                    exposes: vec!["L.obs".to_owned()],
                    change: Some("L.chg".to_owned()),
                },
                ..VerifyRequest::default()
            },
            &Control::unlimited(),
        )
        .unwrap();
        assert_eq!(env.verdict, expected, "mismatch on {tgt}");
    }

    // 3. F-3: 空ファイバー (個体 0 件) -> Undetermined(EmptyInterpretationFiber), vacuously_true_empty_fiber == true
    let (env_empty, _) = run_verify(
        &ir_lin,
        Some(&tmp.path),
        &VerifyRequest {
            snapshot: Some("s_empty".to_owned()),
            targets: vec!["L.coeff_ok".to_owned()],
            mode: VerifyMode::ClosedScope {
                exposes: vec!["L.obs".to_owned()],
                change: Some("L.chg".to_owned()),
            },
            ..VerifyRequest::default()
        },
        &Control::unlimited(),
    )
    .unwrap();
    assert_eq!(env_empty.verdict, Verdict::Undetermined);
    assert_eq!(
        env_empty.findings[0].code,
        UndeterminedCode::EmptyInterpretationFiber.as_str()
    );
    let scope_empty = env_empty.proof_scope.as_ref().unwrap();
    assert!(scope_empty.vacuously_true_empty_fiber);
    assert!(!scope_empty.reevaluation_verified);

    // 4. F-5: 同一エンティティに未使用の欠測 Text / Z フィールドがあっても Finite 不変条件が劣化しない
    let schema_f5 = r#"
schema S version 1 {
  data Mode "モード" { A "A"; B "B"; }
  entity Box "箱" {
    mode: Mode "mode";
    memo: Text "未観測文字列";
    extra_z: Z "未観測整数";
  }
}
"#;
    let law_f5 = r#"
law L using S {
  invariant required check_mode(b: Box) { b.mode == Mode.A }
}
"#;
    let map_f5 = r#"
archmap M using S {
  origin o observed via static_analysis @ "box.rs:1-2";
  snapshot s1 by o {
    subject b1: Box { }
  }
}
"#;
    let ir_f5 = compile_inline(schema_f5, law_f5, map_f5);
    let (env_f5, _) = run_verify(
        &ir_f5,
        Some(&tmp.path),
        &VerifyRequest {
            snapshot: Some("s1".to_owned()),
            targets: vec!["L.check_mode".to_owned()],
            ..VerifyRequest::default()
        },
        &Control::unlimited(),
    )
    .unwrap();
    assert_eq!(env_f5.verdict, Verdict::Undetermined);
    assert_eq!(
        env_f5.findings[0].code,
        UndeterminedCode::UnobservedDependency.as_str()
    );
}

#[test]
fn issue7074_bare_ident_subject_ref_verify_extends_and_alias_triage() {
    let tmp = TempDir::new("bare_subj_ref");
    let schema = r#"
schema GraphS version 1 {
  entity Node "n" {
    v: Z "v";
    self_ref: Ref<Node> "self_ref";
    entries: Set<Ref<Node>> "entries";
  }
  arrow Edge owned by nd: Node "e" {
    from: Node;
    to: Node;
  }
}
"#;
    let law = r#"
law GraphL using GraphS {
  expose edge_view(e: Edge) {
    reads e.from;
    reads e.to;
  }
  invariant required edge_endpoints_ok(e: Edge, n: Node) {
    (e.from == n.self_ref) implies (e.from.v + e.to.v >= 10 and e.from in n.entries)
  }
}
"#;
    let map_bare = r#"
archmap GraphM using GraphS {
  origin o observed via static_analysis @ "graph.rs:1-10";
  origin p proposed via llm_candidate @ "graph.rs:20-30";
  snapshot s1 by o {
    subject n1: Node { v = 4; self_ref = n1; entries = { n1 }; }
    subject n2: Node { v = 7; self_ref = n2; entries = { n2 }; }
    subject e1: Edge owned by n1 { from = n1; to = n2; }
    subject e2: Edge owned by n1 { from = n1; to = n2; }
    candidate alias e1 == e2 by p;
  }
  snapshot s2 extends s1 by o {}
  snapshot s_bad extends s1 by o {
    update n1 { v = 1; }
  }
}
"#;
    let map_explicit = r#"
archmap GraphM using GraphS {
  origin o observed via static_analysis @ "graph.rs:1-10";
  origin p proposed via llm_candidate @ "graph.rs:20-30";
  snapshot s1 by o {
    subject n1: Node { v = 4; self_ref = @s1/n1; entries = { @s1/n1 }; }
    subject n2: Node { v = 7; self_ref = @s1/n2; entries = { @s1/n2 }; }
    subject e1: Edge owned by n1 { from = @s1/n1; to = @s1/n2; }
    subject e2: Edge owned by n1 { from = @s1/n1; to = @s1/n2; }
    candidate alias e1 == e2 by p;
  }
  snapshot s2 extends s1 by o {}
  snapshot s_bad extends s1 by o {
    update n1 { v = 1; }
  }
}
"#;

    let ir_bare = compile_inline(schema, law, map_bare);
    let ir_explicit = compile_inline(schema, law, map_explicit);

    for snap in ["s1", "s2"] {
        let (env, _) = run_verify(
            &ir_bare,
            Some(&tmp.path),
            &VerifyRequest {
                snapshot: Some(snap.to_owned()),
                targets: vec!["GraphL.edge_endpoints_ok".to_owned()],
                ..VerifyRequest::default()
            },
            &Control::unlimited(),
        )
        .unwrap();
        assert_eq!(env.verdict, Verdict::Established, "snapshot {snap}");
    }

    let (env_bad, _) = run_verify(
        &ir_bare,
        Some(&tmp.path),
        &VerifyRequest {
            snapshot: Some("s_bad".to_owned()),
            targets: vec!["GraphL.edge_endpoints_ok".to_owned()],
            ..VerifyRequest::default()
        },
        &Control::unlimited(),
    )
    .unwrap();
    assert_eq!(env_bad.verdict, Verdict::Refuted);

    let ctrl = Control::unlimited();
    let triage_ctx_bare = common::test_ctx(&ir_bare, &ctrl);
    let triage_ctx_exp = common::test_ctx(&ir_explicit, &ctrl);
    let req = archsig_compiler::TriageRequest {
        snapshot: Some("s1".to_owned()),
        aliases: true,
        exposes: vec!["GraphL.edge_view".to_owned()],
        ..archsig_compiler::TriageRequest::default()
    };
    let (tb, _) = archsig_compiler::compile_and_run_triage(&triage_ctx_bare, &req).unwrap();
    let (te, _) = archsig_compiler::compile_and_run_triage(&triage_ctx_exp, &req).unwrap();
    assert_eq!(tb.verdict, Verdict::Established);
    assert_eq!(tb.verdict, te.verdict);
    assert_eq!(tb.candidates, te.candidates);
}
