//! `verify`・有限制御区分多項式安全スキーム・判定健全性・低下統合の回帰テスト。

use crate::common;
use crate::common::TempDir;
use crate::common::compile_inline;
use crate::common::compile_multi_schemas;
use archsig_common::control::Control;
use archsig_common::control::Signal;
use archsig_compiler::CompileCtx;
use archsig_compiler::ComposeRequest;
use archsig_compiler::DiffMode;
use archsig_compiler::DiffRequest;
use archsig_compiler::PlanObsMode;
use archsig_compiler::PlanObsRequest;
use archsig_compiler::SolveMode;
use archsig_compiler::SolveRequest;
use archsig_compiler::SolveRequestInput;
use archsig_compiler::TriageRequest;
use archsig_compiler::VerifyMode;
use archsig_compiler::VerifyRequest;
use archsig_compiler::ViolationLimit;
use archsig_compiler::WhyNotAssignment;
use archsig_compiler::compile_and_run_compose;
use archsig_compiler::compile_and_run_diff;
use archsig_compiler::compile_and_run_plan_obs;
use archsig_compiler::compile_and_run_solve;
use archsig_compiler::compile_and_run_triage;
use archsig_compiler::compile_and_run_verify;
use archsig_ir::BackendKind;
use archsig_ir::NextAction;
use archsig_ir::SourceFreshness;
use archsig_ir::UndeterminedCode;
use archsig_ir::UnifiedIr;
use archsig_ir::Verdict;
use archsig_ir::WireJson;
use archsig_ir::WireJsonExt;
use std::collections::BTreeMap;

// --- merged from issue6929_safe_scheme_control ---

fn run_all_words(
    ir: &UnifiedIr,
    snap: &str,
    entity: &str,
    targets: Vec<String>,
    dual_probe: bool,
) -> (archsig_ir::ResponseEnvelope, archsig_ir::EvidenceDoc) {
    let _ctx_ctl = Control::unlimited();
    let ctx = common::test_ctx(ir, &_ctx_ctl);
    compile_and_run_verify(
        &ctx,
        &VerifyRequest {
            snapshot: Some(snap.to_owned()),
            targets,
            mode: VerifyMode::SafeScheme {
                entity: Some(entity.to_owned()),
                param_vals: std::collections::BTreeMap::new(),
                dual_probe,
            },
            ..VerifyRequest::default()
        },
    )
    .unwrap()
}

#[test]
fn ac1_finite_control_bool_enum_option_tuple_and_symbolic_args_across_q_z_fp5() {
    let schema_q = r#"
schema OrderSchema version 1 {
  data Status "注文状態" { Draft "下書"; Confirmed "確定"; Paid "支払済"; }
  entity Order "注文" {
    status: Status "状態";
    frozen: Bool "凍結";
    meta: (Bool, Option<Bool>) "制御メタ";
    total: Q "合計";
    paid: Q "支払額";
  }
}
"#;
    let law_safe_q = r#"
law Rules using OrderSchema {
  view is_editable(o: Order): Bool =
    o.status == Status.Draft and not o.frozen;

  invariant required balanced_when_paid(o: Order) when o.status == Status.Paid {
    o.total == o.paid
  }

  operation bump_draft(o: Order, delta: Q) when is_editable(o) {
    o.total' = o.total + delta;
  }

  operation settle(o: Order, fee: Q) when o.status == Status.Confirmed {
    o.status' = Status.Paid;
    o.total' = o.total + fee;
    o.paid' = o.total + fee;
  }

  operation confirm(o: Order, flag: Bool) when o.status == Status.Draft {
    o.status' = Status.Confirmed;
    o.meta' = (flag, some(flag));
  }
}
"#;
    let map_q = r#"
archmap M using OrderSchema {
  origin o observed via static_analysis @ "src/order.rs:10-24";
  snapshot s0 by o {
    subject ord1: Order {
      status = Status.Draft;
      frozen = false;
      meta = (false, none);
      total = 100;
      paid = 0;
    }
  }
}
"#;
    let ir_q = compile_inline(schema_q, law_safe_q, map_q);
    let (env_q, ev_q) = run_all_words(&ir_q, "s0", "OrderSchema.Order", vec![], false);
    assert_eq!(env_q.verdict, Verdict::Established, "env_q={env_q:?}");
    let scope_q = env_q.proof_scope.as_ref().unwrap();
    assert_eq!(scope_q.backends_used, vec![BackendKind::SafeScheme]);
    assert!(scope_q.reevaluation_verified);
    let cert_q = ev_q.certificates.get("safe_scheme").unwrap();
    let json_q = format!("{cert_q:?}");
    assert!(json_q.contains("control_location_ideals"));
    assert!(json_q.contains("closure_identities"));

    // Integer (Z) & Finite-field (Fp(5)) symbolic argument checks
    let schema_z = r#"
schema AcctSchema version 1 {
  data Mode "モード" { Open "開"; Locked "閉"; }
  entity Acct "口座" {
    mode: Mode "状態";
    bal: Z "残高";
    limit: Z "上限";
  }
}
"#;
    let law_z = r#"
law AcctLaw using AcctSchema {
  invariant required eq_inv(a: Acct) when a.mode == Mode.Locked {
    a.bal == a.limit
  }
  operation add_both(a: Acct, d: Z) when a.mode == Mode.Open {
    a.bal' = a.bal + d;
    a.limit' = a.limit + d;
  }
  operation lock_acct(a: Acct) when a.mode == Mode.Open {
    a.mode' = Mode.Locked;
  }
}
"#;
    let map_z = r#"
archmap MZ using AcctSchema {
  origin o observed via static_analysis @ "src/acct.rs:1-8";
  snapshot s0 by o {
    subject a1: Acct { mode = Mode.Open; bal = 5; limit = 5; }
  }
}
"#;
    let ir_z = compile_inline(schema_z, law_z, map_z);
    let (env_z, _) = run_all_words(&ir_z, "s0", "AcctSchema.Acct", vec![], false);
    assert_eq!(env_z.verdict, Verdict::Established);

    let schema_fp = r#"
schema ModSchema version 1 {
  entity Cell "セル" {
    active: Bool "稼働";
    x: Fp(5) "値";
  }
}
"#;
    let law_fp = r#"
law ModLaw using ModSchema {
  invariant required zero_active(c: Cell) when c.active {
    c.x == 0 mod 5
  }
  operation drift(c: Cell, delta: Fp(5)) when not c.active {
    c.x' = c.x + delta;
    c.active' = true;
  }
}
"#;
    let map_fp = r#"
archmap MF using ModSchema {
  origin o observed via static_analysis @ "src/mod.rs:1-4";
  snapshot s0 by o {
    subject c1: Cell { active = false; x = 0 mod 5; }
  }
}
"#;
    let ir_fp = compile_inline(schema_fp, law_fp, map_fp);
    let (env_fp, _) = run_all_words(&ir_fp, "s0", "ModSchema.Cell", vec![], false);
    assert_eq!(env_fp.verdict, Verdict::Refuted);
    assert!(env_fp.proof_scope.as_ref().unwrap().reevaluation_verified);
}

#[test]
fn ac2_multi_step_counterexample_word_locations_and_eval_replay() {
    let schema = r#"
schema Flow version 1 {
  data Stage "段階" { Draft "下書"; Confirmed "確認"; Shipped "発送"; Settled "精算"; }
  entity Order "注文" {
    stage: Stage "段階";
    due: Q "請求";
    paid: Q "入金";
  }
}
"#;
    let law = r#"
law FlowLaw using Flow {
  invariant required settled_balanced(o: Order) when o.stage == Stage.Settled {
    o.due == o.paid
  }
  operation confirm(o: Order) when o.stage == Stage.Draft {
    o.stage' = Stage.Confirmed;
    o.due' = o.due + 10;
  }
  operation ship(o: Order) when o.stage == Stage.Confirmed {
    o.stage' = Stage.Shipped;
    o.paid' = o.paid + 5;
  }
  operation settle(o: Order) when o.stage == Stage.Shipped {
    o.stage' = Stage.Settled;
  }
}
"#;
    let map = r#"
archmap M using Flow {
  origin o observed via static_analysis @ "src/flow.rs:10-30";
  snapshot s0 by o {
    subject ord0: Order {
      stage = Stage.Draft;
      due = 0;
      paid = 0;
    }
  }
}
"#;
    let ir = compile_inline(schema, law, map);
    let (env, _) = run_all_words(&ir, "s0", "Flow.Order", vec![], false);
    assert_eq!(env.verdict, Verdict::Refuted);
    assert!(env.proof_scope.as_ref().unwrap().reevaluation_verified);
    let f = &env.findings[0];
    assert_eq!(f.code, "safe_scheme_counterexample_word");
    assert!(!f.locations.is_empty());
    assert_eq!(f.locations[0].path, "src/flow.rs");
    let d_str = format!("{:?}", f.detail);
    assert!(d_str.contains("confirm"));
    assert!(d_str.contains("ship"));
    assert!(d_str.contains("settle"));
}

#[test]
fn ac3_prop24_7_numeric_guards_and_branches_route_to_tla_not_safe_scheme() {
    let schema = r#"
schema S version 1 {
  entity Item "項目" {
    frozen: Bool "凍結";
    amount: Z "金額";
  }
}
"#;
    let map = r#"
archmap M using S {
  origin o observed via static_analysis @ "src/item.rs:1-8";
  snapshot s0 by o {
    subject i1: Item { frozen = false; amount = 5; }
  }
}
"#;

    let law_when_num = r#"
law L using S {
  invariant required ok(i: Item) { i.amount == 5 }
  operation inc(i: Item) when i.amount > 0 { i.amount' = i.amount + 1; }
}
"#;
    let law_ctrl_assign_num = r#"
law L using S {
  invariant required ok(i: Item) { i.amount == 5 }
  operation freeze_if_neg(i: Item) { i.frozen' = i.amount < 0; }
}
"#;
    let law_branch_num = r#"
law L using S {
  invariant required ok(i: Item) { i.amount == 5 }
  operation clamp(i: Item) {
    i.amount' = if i.amount > 0 then i.amount - 1 else 1;
  }
}
"#;
    let law_view_branch_num = r#"
law L using S {
  view clamp_val(v: Z): Z = if v > 0 then v - 1 else 1;
  invariant required ok(i: Item) { i.amount == 5 }
  operation clamp(i: Item) {
    i.amount' = clamp_val(i.amount);
  }
}
"#;

    for law in [
        law_when_num,
        law_ctrl_assign_num,
        law_branch_num,
        law_view_branch_num,
    ] {
        let ir = compile_inline(schema, law, map);
        let (env, _) = run_all_words(&ir, "s0", "S.Item", vec![], false);
        assert_eq!(env.verdict, Verdict::Undetermined, "law={law}");
        assert_eq!(
            env.findings[0].code,
            UndeterminedCode::GuardedOperationRequiresModelCheck.as_str()
        );
        assert!(
            env.next_actions
                .iter()
                .any(|a| matches!(a, NextAction::RunTla { .. }))
        );
    }
}

#[test]
fn ac4_dual_probe_non_reduced_and_control_enum_limit_exceeded() {
    let schema = r#"
schema S version 1 {
  entity DualObj "双対" {
    done: Bool "完了";
    x: Q "x";
  }
}
"#;
    let law = r#"
law L using S {
  invariant required sq(d: DualObj) when d.done {
    d.x * d.x == 0
  }
  operation advance(d: DualObj) when not d.done {
    d.done' = true;
    d.x' = d.x * d.x + d.x;
  }
}
"#;
    let map = r#"
archmap M using S {
  origin o observed via static_analysis @ "src/dual.rs:1-4";
  snapshot s0 by o {
    subject d_zero: DualObj { done = false; x = 0; }
  }
}
"#;
    let ir = compile_inline(schema, law, map);
    let (env, ev) = run_all_words(&ir, "s0", "S.DualObj", vec![], true);
    assert_eq!(env.verdict, Verdict::Established, "env={env:?}");
    assert!(env.proof_scope.as_ref().unwrap().reevaluation_verified);
    let json = format!("{:?}", ev.certificates["safe_scheme"]);
    assert!(
        json.contains("non_reduced_preserved: Bool(true)")
            || json.contains("non_reduced_preserved")
    );

    // Limit check: 2 Bool control fields -> 4 locations; max_enum_points = 2 triggers ResourceLimitExceeded
    let schema_lim = r#"
schema SL version 1 {
  entity Big "大" {
    b1: Bool "b1";
    b2: Bool "b2";
    x: Q "x";
  }
}
"#;
    let law_lim = r#"
law LL using SL {
  invariant required eq_x(b: Big) when b.b1 and b.b2 { b.x == 0 }
  operation toggle(b: Big) { b.b1' = not b.b1; }
}
"#;
    let map_lim = r#"
archmap ML using SL {
  origin o observed via static_analysis @ "src/big.rs:1-4";
  snapshot s0 by o {
    subject item: Big { b1 = false; b2 = false; x = 0; }
  }
}
"#;
    let mut ir_lim = compile_inline(schema_lim, law_lim, map_lim);
    ir_lim.limits.max_enum_points = 2;
    let (env_lim, _) = run_all_words(&ir_lim, "s0", "SL.Big", vec![], false);
    assert_eq!(env_lim.verdict, Verdict::Undetermined);
    assert_eq!(
        env_lim.findings[0].code,
        UndeterminedCode::ResourceLimitExceeded.as_str()
    );
}

// --- merged from issue7041_compiler_soundness_regressions ---

fn mk_ctx<'a>(ir: &'a archsig_ir::UnifiedIr, ctrl: &'a Control) -> CompileCtx<'a> {
    CompileCtx {
        ir,
        state_dir: None,
        control: ctrl,
        no_cache: true,
        no_fsync: true,
        source_freshness: SourceFreshness::Unchecked,
    }
}

#[test]
fn issue7041_1_coalgebra_truncation_returns_resource_limit_not_refuted() {
    let schema = r#"
schema S version 1 {
  data C "c" { A "a"; B "b"; C2 "c2"; D "d"; }
  entity E "e" {
    x: Q "x";
    c: C "c";
  }
}
"#;
    let law = r#"
law L using S {
  invariant required ok(e: E) {
    e.x == 10 and e.c == C.D
  }
  change fix_e(e: E, choice: C, dx: Q) {
    allow e.c = choice;
    allow e.x = e.x + dx;
    goal choice == C.D and e.x' == 10;
  }
}
"#;
    let map = r#"
archmap M using S {
  origin o0 observed via static_analysis @ "src/a.rs:1";
  snapshot v1 by o0 {
    subject e1: E { x = 0; c = C.A; }
  }
}
"#;
    let mut ir = compile_inline(schema, law, map);
    ir.limits.max_enum_points = 2;

    let ctrl = Control::unlimited();
    let (env_trunc, _) = compile_and_run_solve(
        &mk_ctx(&ir, &ctrl),
        &SolveRequest {
            change: "L.fix_e".to_owned(),
            snapshot: Some("v1".to_owned()),
            ..Default::default()
        },
    )
    .unwrap();
    assert_eq!(env_trunc.verdict, Verdict::Undetermined, "{env_trunc:?}");
    assert_eq!(env_trunc.exit_code, 2);
    assert_eq!(
        env_trunc.findings[0].code,
        UndeterminedCode::ResourceLimitExceeded.as_str()
    );

    // Pre-cancelled control must report Interrupted and never pollute L1 cache
    let tmp = common::TempDir::new("issue7041_interrupt_cache");
    let ir_full = compile_inline(schema, law, map);
    let ctrl_cancel = Control::new(|_| Some(Signal::Timeout));
    let ctx_cancel = CompileCtx {
        ir: &ir_full,
        state_dir: Some(tmp.path()),
        control: &ctrl_cancel,
        no_cache: false,
        no_fsync: true,
        source_freshness: SourceFreshness::Unchecked,
    };
    let (env_int, _) = compile_and_run_solve(
        &ctx_cancel,
        &SolveRequest {
            change: "L.fix_e".to_owned(),
            snapshot: Some("v1".to_owned()),
            ..Default::default()
        },
    )
    .unwrap();
    assert_eq!(env_int.verdict, Verdict::Interrupted, "{env_int:?}");

    let ctrl_ok = Control::unlimited();
    let ctx_ok = CompileCtx {
        ir: &ir_full,
        state_dir: Some(tmp.path()),
        control: &ctrl_ok,
        no_cache: false,
        no_fsync: true,
        source_freshness: SourceFreshness::Unchecked,
    };
    let (env_clean, _) = compile_and_run_solve(
        &ctx_ok,
        &SolveRequest {
            change: "L.fix_e".to_owned(),
            snapshot: Some("v1".to_owned()),
            ..Default::default()
        },
    )
    .unwrap();
    assert_eq!(env_clean.verdict, Verdict::Established, "{env_clean:?}");
}

#[test]
fn issue7041_2_compare_reading_nonlinear_ideal_equiv_q_fp_and_z_undet() {
    let schema_q = r#"
schema SQ version 1 {
  entity E "e" { x: Q "x"; y: Q "y"; }
}
"#;
    let law_q = r#"
law CoarseMod using SQ {
  expose pub_c(e: E) { reads e.x, e.y; }
  invariant required coarse_inv(e: E) {
    e.x^2 - 1 == 0 and e.y == 0
  }
}
law FineMod using SQ {
  expose pub_f(e: E) { reads e.x, e.y; }
  invariant required fine_inv(e: E) {
    e.x^2 + e.y - 1 == 0 and e.y == 0
  }
}
"#;
    let map_q = r#"
archmap MQ using SQ {
  origin o0 observed via static_analysis @ "src/a.rs:1";
  snapshot v1 by o0 {
    subject e1: E { x = 1; y = 0; }
  }
}
"#;
    let ir_q = compile_inline(schema_q, law_q, map_q);
    let ctrl = Control::unlimited();
    let (env_q, _) = compile_and_run_compose(
        &mk_ctx(&ir_q, &ctrl),
        &ComposeRequest::CompareReading {
            coarse: Some("CoarseMod".to_owned()),
            fine: Some("FineMod".to_owned()),
            correspondences: Vec::new(),
            snapshots: vec!["v1".to_owned()],
            coeff_target: None,
        },
    )
    .unwrap();
    assert_ne!(env_q.verdict, Verdict::Refuted, "env_q={env_q:?}");
    assert_eq!(env_q.verdict, Verdict::Established, "env_q={env_q:?}");

    let schema_fp = r#"
schema SFp version 1 {
  entity E "e" { x: Fp(5) "x"; y: Fp(5) "y"; }
}
"#;
    let law_fp = r#"
law CoarseMod using SFp {
  expose pub_c(e: E) { reads e.x, e.y; }
  invariant required coarse_inv(e: E) {
    e.x^2 - (1 mod 5) == 0 mod 5 and e.y == 0 mod 5
  }
}
law FineMod using SFp {
  expose pub_f(e: E) { reads e.x, e.y; }
  invariant required fine_inv(e: E) {
    e.x^2 + e.y - (1 mod 5) == 0 mod 5 and e.y == 0 mod 5
  }
}
"#;
    let map_fp = r#"
archmap MFp using SFp {
  origin o0 observed via static_analysis @ "src/a.rs:1";
  snapshot v1 by o0 {
    subject e1: E { x = 1 mod 5; y = 0 mod 5; }
  }
}
"#;
    let ir_fp = compile_inline(schema_fp, law_fp, map_fp);
    let (env_fp, _) = compile_and_run_compose(
        &mk_ctx(&ir_fp, &ctrl),
        &ComposeRequest::CompareReading {
            coarse: Some("CoarseMod".to_owned()),
            fine: Some("FineMod".to_owned()),
            correspondences: Vec::new(),
            snapshots: vec!["v1".to_owned()],
            coeff_target: Some("Fp(5)".to_owned()),
        },
    )
    .unwrap();
    assert_eq!(env_fp.verdict, Verdict::Established, "env_fp={env_fp:?}");

    let schema_z = r#"
schema SZ version 1 {
  entity E "e" { x: Z "x"; y: Z "y"; }
}
"#;
    let law_z = r#"
law CoarseMod using SZ {
  expose pub_c(e: E) { reads e.x, e.y; }
  invariant required coarse_inv(e: E) {
    e.x^2 - 1 == 0 and e.y == 0
  }
}
law FineMod using SZ {
  expose pub_f(e: E) { reads e.x, e.y; }
  invariant required fine_inv(e: E) {
    e.x^2 + e.y - 1 == 0 and e.y == 0
  }
}
"#;
    let map_z = r#"
archmap MZ using SZ {
  origin o0 observed via static_analysis @ "src/a.rs:1";
  snapshot v1 by o0 {
    subject e1: E { x = 1; y = 0; }
  }
}
"#;
    let ir_z = compile_inline(schema_z, law_z, map_z);
    let (env_z, _) = compile_and_run_compose(
        &mk_ctx(&ir_z, &ctrl),
        &ComposeRequest::CompareReading {
            coarse: Some("CoarseMod".to_owned()),
            fine: Some("FineMod".to_owned()),
            correspondences: Vec::new(),
            snapshots: vec!["v1".to_owned()],
            coeff_target: Some("Z".to_owned()),
        },
    )
    .unwrap();
    assert_eq!(env_z.verdict, Verdict::Undetermined, "env_z={env_z:?}");
}

#[test]
fn issue7041_3_compose_visibility_when_guard_and_unobserved_classification() {
    // 1. Affine visibility path (numeric-only schema):
    //    - `ex_when` with `when e.mode == 1` on `mode = 0` disables exposure -> `Refuted` (change `dx` not observable)
    //    - `ex_when` with `when e.mode == 1` on `mode = missing` -> `Undetermined(UnobservedDependency)` via `visibility_affine.rs`
    //    - `ex_mut` with `when e.x == 1` touching mutable `e.x` -> `Undetermined(ApplicabilityConditionNotMet)`
    let schema = r#"
schema S version 1 {
  entity E "e" {
    x: Q "x";
    k: Q "k";
    mode: Q "mode";
  }
}
"#;
    let law = r#"
law L using S {
  expose ex_when(e: E) when e.mode == 1 {
    reads e.x;
  }
  expose ex_mut(e: E) when e.x == 1 {
    reads e.k;
  }
  invariant required ok(e: E) {
    e.x + e.k == 1
  }
  change ch(e: E, dx: Q) {
    allow e.x = e.x + dx;
  }
}
"#;
    let map = r#"
archmap M using S {
  origin o0 observed via static_analysis @ "src/a.rs:1";
  snapshot v_unobs_when by o0 {
    subject e1: E { x = 1; k = 0; mode = missing; }
  }
  snapshot v_when_off by o0 {
    subject e1: E { x = 1; k = 0; mode = 0; }
  }
  snapshot v_when_on by o0 {
    subject e1: E { x = 1; k = 0; mode = 1; }
  }
}
"#;
    let ir = compile_inline(schema, law, map);
    let ctrl = Control::unlimited();

    // Unobserved `when` guard slot `e1.mode` inside affine visibility -> UnobservedDependency with missing_slots
    let (env_u, _) = compile_and_run_compose(
        &mk_ctx(&ir, &ctrl),
        &ComposeRequest::Visibility {
            exposes: vec!["L.ex_when".to_owned()],
            snapshots: vec!["v_unobs_when".to_owned()],
            change: Some("L.ch".to_owned()),
        },
    )
    .unwrap();
    assert_eq!(env_u.verdict, Verdict::Undetermined, "env_u={env_u:?}");
    assert_eq!(env_u.exit_code, 2);
    assert_eq!(
        env_u.findings[0].code,
        UndeterminedCode::UnobservedDependency.as_str()
    );
    assert!(!env_u.missing_slots.is_empty());

    // `when` guard = false (`mode = 0`) disables `ex_when`, so `dx` effect on `ok` (`e.x + e.k == 1`) is NOT observable -> Refuted
    let (env_off, _) = compile_and_run_compose(
        &mk_ctx(&ir, &ctrl),
        &ComposeRequest::Visibility {
            exposes: vec!["L.ex_when".to_owned()],
            snapshots: vec!["v_when_off".to_owned()],
            change: Some("L.ch".to_owned()),
        },
    )
    .unwrap();
    assert_eq!(env_off.verdict, Verdict::Refuted, "env_off={env_off:?}");

    // Control: `when` guard = true (`mode = 1`) enables `ex_when` (`reads e.x`) -> `Established`
    let (env_on, _) = compile_and_run_compose(
        &mk_ctx(&ir, &ctrl),
        &ComposeRequest::Visibility {
            exposes: vec!["L.ex_when".to_owned()],
            snapshots: vec!["v_when_on".to_owned()],
            change: Some("L.ch".to_owned()),
        },
    )
    .unwrap();
    assert_eq!(env_on.verdict, Verdict::Established, "env_on={env_on:?}");

    // `ex_mut` references mutable `e.x` inside `when` guard -> must be rejected as Undetermined (ApplicabilityConditionNotMet)
    let (env_mut, _) = compile_and_run_compose(
        &mk_ctx(&ir, &ctrl),
        &ComposeRequest::Visibility {
            exposes: vec!["L.ex_mut".to_owned()],
            snapshots: vec!["v_when_on".to_owned()],
            change: Some("L.ch".to_owned()),
        },
    )
    .unwrap();
    assert_eq!(
        env_mut.verdict,
        Verdict::Undetermined,
        "env_mut={env_mut:?}"
    );
    assert_eq!(
        env_mut.findings[0].code,
        UndeterminedCode::ApplicabilityConditionNotMet.as_str()
    );
}

#[test]
fn issue7041_4_restore_when_unknown_fix_inv_and_safe_scheme_edge_cases() {
    // 1. Entity with 0 numeric fields for --all-words -> Undetermined (exit 2), NOT exit 64 unknown_target
    let schema_zero = r#"
schema S version 1 {
  entity FlagOnly "fo" { flag: Bool "flag"; }
}
"#;
    let law_zero = r#"
law L using S {
  invariant required flag_ok(f: FlagOnly) { f.flag }
  operation flip(f: FlagOnly) { f.flag' = not f.flag; }
}
"#;
    let map_zero = r#"
archmap M using S {
  origin o0 observed via static_analysis @ "src/a.rs:1";
  snapshot v1 by o0 {
    subject f1: FlagOnly { flag = true; }
  }
}
"#;
    let ir_zero = compile_inline(schema_zero, law_zero, map_zero);
    let ctrl = Control::unlimited();
    let (env_zero, _) = compile_and_run_verify(
        &mk_ctx(&ir_zero, &ctrl),
        &VerifyRequest {
            snapshot: Some("v1".to_owned()),
            mode: VerifyMode::SafeScheme {
                entity: None,
                param_vals: std::collections::BTreeMap::new(),
                dual_probe: false,
            },
            ..VerifyRequest::default()
        },
    )
    .unwrap();
    assert_eq!(env_zero.verdict, Verdict::Undetermined);
    assert_eq!(env_zero.exit_code, 2);

    // 2. Two modules with same-name unguarded operations must not fail validation in safe_scheme
    let schema_dup = r#"
schema S version 1 {
  entity E "e" { x: Q "x"; y: Q "y"; }
}
"#;
    let law_dup = r#"
law LA using S {
  invariant required sum_const(e: E) { e.x + e.y == 2 }
  operation advance(e: E) { e.x' = e.x + 1; e.y' = e.y - 1; }
}
law LB using S {
  invariant required sum_const_b(e: E) { e.x + e.y == 2 }
  operation advance(e: E) { e.x' = e.x + 2; e.y' = e.y - 2; }
}
"#;
    let map_dup = r#"
archmap M using S {
  origin o0 observed via static_analysis @ "src/a.rs:1";
  snapshot v1 by o0 {
    subject e1: E { x = 1; y = 1; }
  }
}
"#;
    let ir_dup = compile_inline(schema_dup, law_dup, map_dup);
    let (env_dup, _) = compile_and_run_verify(
        &mk_ctx(&ir_dup, &ctrl),
        &VerifyRequest {
            snapshot: Some("v1".to_owned()),
            mode: VerifyMode::SafeScheme {
                entity: None,
                param_vals: std::collections::BTreeMap::new(),
                dual_probe: false,
            },
            ..VerifyRequest::default()
        },
    )
    .unwrap();
    assert_eq!(env_dup.verdict, Verdict::Established, "env_dup={env_dup:?}");

    // 3. `change` reevaluation checks: `when <missing>`, `fix` violation, and `invertible` DSL expr failure
    let schema_ch = r#"
schema S version 1 {
  entity E "e" { x: Q "x"; k: Q "k"; flag: Bool "flag"; }
}
"#;
    let law_ch = r#"
law L using S {
  view v_sum(e: E): Q = e.x + e.k;
  invariant required ok(e: E) { e.x + e.k == 5 }
  change ch_when(e: E, d: Q) when e.flag {
    fix e.k;
    allow e.x = e.x + d;
    invertible d;
    goal e.x' == 4;
  }
  change ch_fix_bad(e: E, d: Q) {
    fix v_sum;
    allow e.x = e.x + d;
    goal e.x' == 4;
  }
  change ch_inv_bad(e: E, d: Q) {
    allow e.x = e.x + d;
    invertible e.x' - 4;
    goal e.x' == 4;
  }
}
"#;
    let map_ch = r#"
archmap M using S {
  origin o0 observed via static_analysis @ "src/a.rs:1";
  snapshot v1 by o0 {
    subject e1: E { x = 2; k = 3; flag = missing; }
  }
}
"#;
    let ir_ch = compile_inline(schema_ch, law_ch, map_ch);
    let (env_ch, _) = compile_and_run_solve(
        &mk_ctx(&ir_ch, &ctrl),
        &SolveRequest {
            change: "L.ch_when".to_owned(),
            snapshot: Some("v1".to_owned()),
            ..Default::default()
        },
    )
    .unwrap();
    assert_ne!(env_ch.verdict, Verdict::Established, "env_ch={env_ch:?}");

    let (env_fix, _) = compile_and_run_solve(
        &mk_ctx(&ir_ch, &ctrl),
        &SolveRequest {
            change: "L.ch_fix_bad".to_owned(),
            snapshot: Some("v1".to_owned()),
            ..Default::default()
        },
    )
    .unwrap();
    assert_ne!(env_fix.verdict, Verdict::Established, "env_fix={env_fix:?}");

    let (env_inv, _) = compile_and_run_solve(
        &mk_ctx(&ir_ch, &ctrl),
        &SolveRequest {
            change: "L.ch_inv_bad".to_owned(),
            snapshot: Some("v1".to_owned()),
            ..Default::default()
        },
    )
    .unwrap();
    assert_ne!(env_inv.verdict, Verdict::Established, "env_inv={env_inv:?}");
}

#[test]
fn issue7041_5_assemble_internal_replace_diff_triage_plan_obs_boundaries() {
    let ctrl = Control::unlimited();

    // 1a. `compose --assemble`: reversed snapshot order & dot-boundary type match (`MyNode.v = 999` would collide if `.ends_with("Node")` matched)
    let schema_asm = r#"
schema SA version 1 {
  entity Node "node" { id: Z "id"; v: Q "v"; }
  entity MyNode "mynode" { id: Z "id"; v: Q "v"; }
}
"#;
    let law_asm = r#"
law LA using SA {
  correspondence match_nodes(a: Node -> b: Node) {
    map a.id -> b.id;
  }
  invariant required n_ok(n: Node) { n.v >= 0 }
}
"#;
    let map_asm = r#"
archmap MA using SA {
  origin o1 observed via static_analysis @ "src/a.rs:1";
  origin o2 observed via static_analysis @ "src/b.rs:1";
  snapshot s1 by o1 {
    subject n1: Node { id = 7; v = 1; }
  }
  snapshot s2 by o2 {
    subject m1: MyNode { id = 7; v = 999; }
    subject n2: Node { id = 7; v = 1; }
  }
}
"#;
    let ir_asm = compile_inline(schema_asm, law_asm, map_asm);
    let (env_fwd, _ev_fwd) = compile_and_run_compose(
        &mk_ctx(&ir_asm, &ctrl),
        &ComposeRequest::Assemble {
            correspondences: vec!["LA.match_nodes".to_owned()],
            snapshots: vec!["s1".to_owned(), "s2".to_owned()],
            joins: vec!["Node.id == Node.id".to_owned()],
        },
    )
    .unwrap();
    let (env_rev, _ev_rev) = compile_and_run_compose(
        &mk_ctx(&ir_asm, &ctrl),
        &ComposeRequest::Assemble {
            correspondences: vec!["LA.match_nodes".to_owned()],
            snapshots: vec!["s2".to_owned(), "s1".to_owned()],
            joins: vec!["Node.id == Node.id".to_owned()],
        },
    )
    .unwrap();
    assert_eq!(env_fwd.verdict, Verdict::Established, "env_fwd={env_fwd:?}");
    assert_eq!(env_rev.verdict, Verdict::Established, "env_rev={env_rev:?}");
    assert_eq!(env_fwd.summary, env_rev.summary);
    assert_eq!(
        env_fwd.candidates[0].label,
        "2 merged object(s) across 2 snapshots"
    );
    assert_eq!(env_fwd.candidates[0].label, env_rev.candidates[0].label);

    // 1b. `compose --assemble`: Holonomy refutation clears `candidates` and updates `summary` (never leaves `"verified"` + candidates)
    let schema_hol = r#"
schema SH version 1 {
  entity Ep "ep" {
    role: Text "role";
    bit: Z "bit";
  }
}
"#;
    let law_hol = r#"
law LH using SH {
  operation fwd(n: Ep) when n.role == "primary" {
    n.role' = "standby";
  }
  operation bwd_bad(n: Ep) when n.role == "standby" {
    n.role' = "primary";
    n.bit' = 1 - n.bit;
  }
  correspondence c_sym(a: Ep -> b: Ep) {
    map a.role -> b.role;
    map a.bit -> b.bit;
    symmetry swap {
      primary -> standby;
      standby -> primary;
      fwd -> bwd_bad;
      bwd_bad -> fwd;
    }
  }
}
"#;
    let map_hol = r#"
archmap MH using SH {
  origin o observed via static_analysis @ "src/h.rs:1";
  snapshot v1 by o {
    subject n0: Ep { role = "primary"; bit = 0; }
    subject n1: Ep { role = "primary"; bit = 1; }
  }
  snapshot v2 by o {
    subject m0: Ep { role = "primary"; bit = 0; }
    subject m1: Ep { role = "primary"; bit = 1; }
  }
}
"#;
    let ir_hol = compile_inline(schema_hol, law_hol, map_hol);
    let (env_hol, _) = compile_and_run_compose(
        &mk_ctx(&ir_hol, &ctrl),
        &ComposeRequest::Assemble {
            correspondences: vec!["LH.c_sym".to_owned()],
            snapshots: vec!["v1".to_owned(), "v2".to_owned()],
            joins: Vec::new(),
        },
    )
    .unwrap();
    assert_eq!(env_hol.verdict, Verdict::Refuted, "env_hol={env_hol:?}");
    assert!(
        env_hol.candidates.is_empty(),
        "candidates must be empty on Holonomy refutation: {:?}",
        env_hol.candidates
    );
    assert!(
        !env_hol.summary.contains("verified"),
        "summary must not claim verified: {}",
        env_hol.summary
    );

    // 2a. `compose --internal-replace`: affine lift with shared/external var `ext` succeeds cleanly
    let schema_rep_shared = r#"
schema SRS version 1 {
  entity Before "b" { ext: Q "ext"; b1: Q "b1"; }
  entity After "a" { ext: Q "ext"; a1: Q "a1"; }
}
"#;
    let law_rep_shared = r#"
law LRS using SRS {
  correspondence lift_shared(b: Before -> a: After) {
    map b.ext -> a.ext;
    lift a.a1 = 2 * b.b1 + b.ext;
  }
}
law BM using SRS {
  expose pub_b(b: Before) { reads b.ext; }
  invariant required ok_b(b: Before) { b.ext + 2 * b.b1 == 10 }
}
law AM using SRS {
  expose pub_a(a: After) { reads a.ext; }
  invariant required ok_a(a: After) { a.a1 == 10 }
}
"#;
    let map_rep_shared = r#"
archmap MRS using SRS {
  origin o0 observed via static_analysis @ "src/a.rs:1";
  snapshot v1 by o0 {
    subject b1: Before { ext = 2; b1 = 4; }
    subject a1: After { ext = 2; a1 = 10; }
  }
}
"#;
    let ir_rep_shared = compile_inline(schema_rep_shared, law_rep_shared, map_rep_shared);
    let (env_rep_shared, _) = compile_and_run_compose(
        &mk_ctx(&ir_rep_shared, &ctrl),
        &ComposeRequest::InternalReplace {
            exposes: vec!["BM.pub_b".to_owned(), "AM.pub_a".to_owned()],
            correspondences: vec!["LRS.lift_shared".to_owned()],
            snapshots: vec!["v1".to_owned()],
            change: None,
            before_law: Some("BM".to_owned()),
            after_law: Some("AM".to_owned()),
        },
    )
    .unwrap();
    assert_eq!(
        env_rep_shared.verdict,
        Verdict::Established,
        "env_rep_shared={env_rep_shared:?}"
    );

    // 2b. `compose --internal-replace`: partial inversion (cannot invert 2 before-vars from 1 lift) -> Undetermined (exit 2)
    let schema_rep = r#"
schema SR version 1 {
  entity Before "b" { ext: Q "ext"; b1: Q "b1"; b2: Q "b2"; }
  entity After "a" { ext: Q "ext"; a1: Q "a1"; }
}
"#;
    let law_rep = r#"
law LR using SR {
  correspondence lift_part(b: Before -> a: After) {
    map b.ext -> a.ext;
    lift a.a1 = b.b1 + b.b2;
  }
}
law BM using SR {
  expose pub_b(b: Before) { reads b.ext; }
  invariant required ok_b(b: Before) { b.ext + b.b1 + b.b2 == 10 }
}
law AM using SR {
  expose pub_a(a: After) { reads a.ext; }
  invariant required ok_a(a: After) { a.ext + a.a1 == 10 }
}
"#;
    let map_rep = r#"
archmap MR using SR {
  origin o0 observed via static_analysis @ "src/a.rs:1";
  snapshot v1 by o0 {
    subject b1: Before { ext = 2; b1 = 3; b2 = 5; }
    subject a1: After { ext = 2; a1 = 8; }
  }
}
"#;
    let ir_rep = compile_inline(schema_rep, law_rep, map_rep);
    let (env_rep, _) = compile_and_run_compose(
        &mk_ctx(&ir_rep, &ctrl),
        &ComposeRequest::InternalReplace {
            exposes: vec!["BM.pub_b".to_owned(), "AM.pub_a".to_owned()],
            correspondences: vec!["LR.lift_part".to_owned()],
            snapshots: vec!["v1".to_owned()],
            change: None,
            before_law: Some("BM".to_owned()),
            after_law: Some("AM".to_owned()),
        },
    )
    .unwrap();
    assert_eq!(
        env_rep.verdict,
        Verdict::Undetermined,
        "env_rep={env_rep:?}"
    );
    assert_eq!(env_rep.exit_code, 2);

    // 3. `diff`: missing Bool coordinate in `base` gets {0, 1} completion domain (passes after_undetermined guard and reaches seed_bool_domain).
    // Without {0, 1} seeding on `e1.flag`, `e1.flag` would only have `{true}` from `v2`, making `v1` (`want = false`) falsely inconsistent (`before_consistent = false`).
    let schema_diff = r#"
schema SD version 1 {
  entity E "e" { flag: Bool "flag"; want: Bool "want"; }
}
"#;
    let law_diff = r#"
law LD using SD {
  invariant required flag_req(e: E) { e.flag == e.want }
}
"#;
    let map_diff = r#"
archmap MD using SD {
  origin o0 observed via static_analysis @ "src/a.rs:1";
  snapshot v1 by o0 {
    subject e1: E { flag = missing; want = false; }
  }
  snapshot v2 by o0 {
    subject e1: E { flag = true; want = true; }
  }
}
"#;
    let ir_diff = compile_inline(schema_diff, law_diff, map_diff);
    let (env_diff, ev_diff) = compile_and_run_diff(
        &mk_ctx(&ir_diff, &ctrl),
        &DiffRequest {
            mode: DiffMode::Snapshots,
            base_snapshot: Some("v1".to_owned()),
            target_snapshot: Some("v2".to_owned()),
            ..Default::default()
        },
    )
    .unwrap();
    assert_eq!(
        env_diff.verdict,
        Verdict::Established,
        "env_diff={env_diff:?}"
    );
    let rev_json = ev_diff
        .certificates
        .get("revision")
        .expect("expected revision certificate (reaching seed_bool_domain)")
        .to_canonical_json_line();
    assert!(
        rev_json.contains("\"before_consistent\":true")
            && rev_json.contains("\"after_consistent\":true"),
        "expected seed_bool_domain {{0,1}} completion for e1.flag to keep before_consistent=true: {rev_json}"
    );

    // 4. `triage`: second subject missing field read through view must NOT leak anchor subject value
    let schema_tr = r#"
schema ST version 1 {
  entity E "e" { x: Z "x"; h: Z "h"; }
}
"#;
    let law_tr = r#"
law LT using ST {
  view hidden_v(e: E): Z = e.h;
  expose obs(e: E) { reads e.x, hidden_v(e); }
  operation inc(e: E) { e.x' = e.x + 1; }
}
"#;
    let map_tr = r#"
archmap MT using ST {
  origin o0 observed via static_analysis @ "src/a.rs:1";
  snapshot v1 by o0 {
    subject s_anchor: E { x = 1; h = 99; }
    subject s_miss: E { x = 1; h = missing; }
    candidate alias s_anchor == s_miss by o0;
  }
}
"#;
    let ir_tr = compile_inline(schema_tr, law_tr, map_tr);
    let (env_tr, _) = compile_and_run_triage(
        &mk_ctx(&ir_tr, &ctrl),
        &TriageRequest {
            snapshot: Some("v1".to_owned()),
            aliases: true,
            exposes: vec!["LT.obs".to_owned()],
            ..Default::default()
        },
    )
    .unwrap();
    assert_eq!(env_tr.verdict, Verdict::Undetermined, "env_tr={env_tr:?}");
    assert_eq!(
        env_tr.findings[0].code,
        UndeterminedCode::UnobservedDependency.as_str()
    );

    // 5. `plan-obs --interpretation`: unrelated entity scalar ring (`Z` vs `Q`) must not cause UnsupportedCoeffRing
    let schema_po = r#"
schema SP version 1 {
  entity A "a" { x: Q "x"; }
  entity B "b" { z: Z "z"; }
}
"#;
    let law_po = r#"
law LP using SP {
  invariant required a_ok(a: A) { a.x == 1 }
  invariant optional b_ok(b: B) { b.z == 1 }
}
"#;
    let map_po = r#"
archmap MP using SP {
  origin o0 observed via static_analysis @ "src/a.rs:1";
  snapshot v1 by o0 {
    subject a1: A { x = missing; }
    subject b1: B { z = 1; }
  }
  interpretation ip on v1 {
    branch br0 by o0 { a1.x = 1; }
  }
}
"#;
    let ir_po = compile_inline(schema_po, law_po, map_po);
    let (env_po, _) = compile_and_run_plan_obs(
        &mk_ctx(&ir_po, &ctrl),
        &PlanObsRequest {
            mode: PlanObsMode::Needed,
            snapshot: Some("v1".to_owned()),
            interpretation: Some("ip".to_owned()),
            targets: vec!["LP.a_ok".to_owned()],
            ..Default::default()
        },
    )
    .unwrap();
    assert_eq!(env_po.verdict, Verdict::Established, "env_po={env_po:?}");
}

// --- merged from issue7061_consolidation_and_lowering ---

#[test]
fn change_lowerer_optimize_forall_tracks_missing_slots_and_solves_when_complete() {
    let tmp = TempDir::new("chg_lower_opt_forall");
    let ctl = Control::unlimited();
    let schema = r#"
schema FinForall version 1 {
  entity RefNode "ref" { floor: Z "floor"; }
  entity Node "node" { score: Z "score"; }
}
"#;
    let law = r#"
law FinForallLaw using FinForall {
  invariant required min_floor(n: Node) {
    forall r: RefNode . n.score == r.floor
  }
  change bump(n: Node, ns: Z) {
    allow n.score = ns cost 1;
    observe_cost n.score = 1;
  }
}
"#;
    let map_ok = r#"
archmap FinForallMap using FinForall {
  origin o observed via static_analysis @ "ff.rs:1";
  snapshot s1 by o {
    subject r1: RefNode { floor = 5; }
    subject n1: Node { score = 1; }
  }
}
"#;
    let ir_ok = compile_inline(schema, law, map_ok);
    let ctx_ok = common::test_ctx_with_state(&ir_ok, Some(&tmp.path), &ctl);
    let (env_ok, _) = compile_and_run_solve(
        &ctx_ok,
        &SolveRequest {
            change: "FinForallLaw.bump".to_owned(),
            snapshot: Some("s1".to_owned()),
            targets: vec!["FinForallLaw.min_floor".to_owned()],
            mode: SolveMode::Optimize {
                axes: vec!["cost".to_owned()],
                max_candidates: None,
            },
            ..SolveRequest::default()
        },
    )
    .unwrap();
    assert_eq!(env_ok.verdict, Verdict::Established);

    // `forall` 本体内で読み取る他 entity フィールドが未観測のとき、`SymbolicSlotCollector` が欠測を検出すること。
    let map_miss = r#"
archmap FinForallMissMap using FinForall {
  origin o observed via static_analysis @ "ff2.rs:1";
  snapshot s_miss by o {
    subject r1: RefNode {}
    subject n1: Node { score = 1; }
  }
}
"#;
    let ir_miss = compile_inline(schema, law, map_miss);
    let ctx_miss = common::test_ctx_with_state(&ir_miss, Some(&tmp.path), &ctl);
    let (env_miss, _) = compile_and_run_solve(
        &ctx_miss,
        &SolveRequest {
            change: "FinForallLaw.bump".to_owned(),
            snapshot: Some("s_miss".to_owned()),
            targets: vec!["FinForallLaw.min_floor".to_owned()],
            mode: SolveMode::Optimize {
                axes: vec!["cost".to_owned()],
                max_candidates: None,
            },
            ..SolveRequest::default()
        },
    )
    .unwrap();
    assert_eq!(env_miss.verdict, Verdict::Undetermined);
    assert!(
        env_miss
            .findings
            .iter()
            .any(|f| f.code == UndeterminedCode::UnobservedDependency.as_str()),
        "expected UnobservedDependency from SymbolicSlotCollector inside forall, got {:?}",
        env_miss.findings
    );
    assert!(
        !env_miss.missing_slots.is_empty(),
        "expected missing_slots for r1.floor"
    );
}

#[test]
fn change_lowerer_isolates_same_short_entity_names_across_schemas() {
    let tmp = TempDir::new("chg_lower_fqn_iso");
    let ctl = Control::unlimited();
    let schemas = [
        (
            "a.atoms",
            r#"
schema SchemaA version 1 {
  entity Acct "acct_a" { bal: Z "bal"; }
}
"#,
        ),
        (
            "b.atoms",
            r#"
schema SchemaB version 1 {
  entity Acct "acct_b" { bal: Z "bal"; }
}
"#,
        ),
    ];
    let laws = [(
        "laws.law",
        r#"
law LawAB using SchemaA, SchemaB {
  invariant required a_target(a: SchemaA.Acct) { a.bal == 0 }
  invariant required b_target(b: SchemaB.Acct) { b.bal == 20 }
  change tweak_a(a: SchemaA.Acct, nb: Z) {
    allow a.bal = nb;
  }
}
"#,
    )];
    let map = r#"
archmap MapAB using SchemaA, SchemaB {
  origin o observed via static_analysis @ "ab.rs:1";
  snapshot s1 by o {
    subject a1: SchemaA.Acct { bal = -5; }
    subject b1: SchemaB.Acct { bal = 20; }
  }
}
"#;
    let ir = compile_multi_schemas(&schemas, &laws, map);
    let ctx = common::test_ctx_with_state(&ir, Some(&tmp.path), &ctl);
    // `SchemaA.Acct.bal` の更新は `SchemaB.Acct.bal` と FQN `==` で厳密分離され、
    // `tweak_a` で `a_target` が解け、`b_target` も背景不変条件として破綻しない。
    let (env, _) = compile_and_run_solve(
        &ctx,
        &SolveRequest {
            change: "LawAB.tweak_a".to_owned(),
            snapshot: Some("s1".to_owned()),
            targets: vec!["LawAB.a_target".to_owned(), "LawAB.b_target".to_owned()],
            ..SolveRequest::default()
        },
    )
    .unwrap();
    assert_eq!(env.verdict, Verdict::Established);
}

#[test]
fn revision_lowerer_shares_1param_affine_snf_and_allowed_tuples() {
    let tmp = TempDir::new("rev_lower_shared");
    let ctl = Control::unlimited();
    let schema = r#"
schema RevSch version 1 {
  entity Box "box" {
    w: Z "w";
    h: Z "h";
  }
}
"#;
    let law = r#"
law RevLaw using RevSch {
  invariant required box_eq(b: RevSch.Box) { b.w + b.h == 10 }
}
"#;
    let map = r#"
archmap RevMap using RevSch {
  origin o1 observed via static_analysis @ "rev.rs:1";
  snapshot s_base by o1 {
    subject b1: RevSch.Box { w = 4; h = 6; }
    subject b2: RevSch.Box { w = 3; h = 7; }
  }
  snapshot s_rev by o1 {
    subject b1: RevSch.Box { w = 4; }
    subject b2: RevSch.Box { w = 3; h = 7; }
  }
}
"#;
    let ir = compile_inline(schema, law, map);
    let ctx = common::test_ctx_with_state(&ir, Some(&tmp.path), &ctl);

    let (triage_env, _) = compile_and_run_triage(
        &ctx,
        &TriageRequest {
            snapshot: Some("s_rev".to_owned()),
            targets: vec!["RevLaw.box_eq".to_owned()],
            ..TriageRequest::default()
        },
    )
    .unwrap();
    assert!(triage_env.validate(true).is_ok());
    assert!(
        !triage_env.missing_slots.is_empty(),
        "expected missing_slots for b1.h in triage"
    );

    let (diff_env, _) = compile_and_run_diff(
        &ctx,
        &DiffRequest {
            mode: DiffMode::Snapshots,
            base_snapshot: Some("s_base".to_owned()),
            target_snapshot: Some("s_rev".to_owned()),
            targets: vec!["RevLaw.box_eq".to_owned()],
            ..DiffRequest::default()
        },
    )
    .unwrap();
    assert!(diff_env.validate(true).is_ok());
    assert!(
        !diff_env.missing_slots.is_empty(),
        "expected missing_slots for b1.h in diff"
    );
}

#[test]
fn request_modes_preserve_canonical_args_and_reject_conflicting_solve_flags() {
    let mut pm = BTreeMap::new();
    pm.insert("n.p".to_owned(), "1".to_owned());
    let mut bindings = BTreeMap::new();
    bindings.insert("x".to_owned(), ("s1".to_owned(), "sub1".to_owned()));

    // VerifyMode 全 4 モード + ViolationLimit
    assert_eq!(
        VerifyRequest {
            mode: VerifyMode::Invariants {
                violation_limit: None,
            },
            ..VerifyRequest::default()
        }
        .canonical_args("s1"),
        WireJson::obj([
            ("snapshot", WireJson::Str("s1".to_owned())),
            ("targets", WireJson::Arr(vec![])),
            ("eval", WireJson::Null),
            ("bindings", WireJson::Obj(BTreeMap::new().into())),
            ("on", WireJson::Null),
            ("all_words", WireJson::Bool(false)),
            ("entity", WireJson::Null),
            ("param_vals", WireJson::Obj(BTreeMap::new().into())),
            ("dual_probe", WireJson::Bool(false)),
            ("closed_scope", WireJson::Bool(false)),
            ("exposes", WireJson::Arr(vec![])),
            ("change", WireJson::Null),
        ])
        .to_canonical_json_line()
    );
    assert_eq!(
        VerifyRequest {
            mode: VerifyMode::Invariants {
                violation_limit: Some(ViolationLimit::FirstOnly),
            },
            ..VerifyRequest::default()
        }
        .canonical_args("s1"),
        VerifyRequest {
            mode: VerifyMode::Invariants {
                violation_limit: None,
            },
            ..VerifyRequest::default()
        }
        .canonical_args("s1")
    );
    assert!(
        VerifyRequest {
            mode: VerifyMode::Invariants {
                violation_limit: Some(ViolationLimit::All),
            },
            ..VerifyRequest::default()
        }
        .canonical_args("s1")
        .contains("\"all_violations\":true")
    );
    assert!(
        VerifyRequest {
            mode: VerifyMode::Invariants {
                violation_limit: Some(ViolationLimit::UpTo(7)),
            },
            ..VerifyRequest::default()
        }
        .canonical_args("s1")
        .contains("\"max_violations\":7")
    );
    assert!(
        VerifyRequest {
            mode: VerifyMode::EvalView {
                view: "V".to_owned(),
            },
            bindings,
            ..VerifyRequest::default()
        }
        .canonical_args("s1")
        .contains("\"eval\":\"V\"")
    );
    assert!(
        VerifyRequest {
            mode: VerifyMode::SafeScheme {
                entity: Some("E".to_owned()),
                param_vals: pm,
                dual_probe: true,
            },
            ..VerifyRequest::default()
        }
        .canonical_args("s1")
        .contains("\"all_words\":true")
    );
    assert!(
        VerifyRequest {
            mode: VerifyMode::ClosedScope {
                exposes: vec!["v".to_owned()],
                change: Some("c".to_owned()),
            },
            ..VerifyRequest::default()
        }
        .canonical_args("s1")
        .contains("\"closed_scope\":true")
    );

    // ComposeRequest 全 6 バリアント
    let c_assemble = ComposeRequest::Assemble {
        correspondences: vec!["r1".to_owned()],
        snapshots: vec!["s1".to_owned()],
        joins: vec!["j1".to_owned()],
    };
    assert!(c_assemble.canonical_args().contains("\"joins\":[\"j1\"]"));
    let c_merge = ComposeRequest::Merge {
        handles: vec!["h1".to_owned()],
        exposes: vec!["v1".to_owned()],
        correspondences: vec![],
        snapshots: vec![],
        change: None,
        law_module: None,
    };
    assert!(c_merge.canonical_args().contains("\"handles\":[\"h1\"]"));
    let c_vis = ComposeRequest::Visibility {
        exposes: vec!["v1".to_owned()],
        snapshots: vec!["s1".to_owned()],
        change: Some("c1".to_owned()),
    };
    assert!(c_vis.canonical_args().contains("\"exposes\":[\"v1\"]"));
    let c_rep = ComposeRequest::InternalReplace {
        exposes: vec![],
        correspondences: vec![],
        snapshots: vec![],
        change: Some("c1".to_owned()),
        before_law: Some("L1".to_owned()),
        after_law: Some("L2".to_owned()),
    };
    assert!(c_rep.canonical_args().contains("\"before_law\":\"L1\""));
    let c_mig = ComposeRequest::Migrate {
        correspondences: vec![],
        snapshots: vec![],
        migration: Some("m1".to_owned()),
        max_steps: Some(3),
        from_phase: Some("P1".to_owned()),
        to_phase: Some("P2".to_owned()),
        require_full_domain: true,
    };
    assert!(
        c_mig
            .canonical_args()
            .contains("\"require_full_domain\":true")
    );
    let c_cmp = ComposeRequest::CompareReading {
        coarse: Some("C".to_owned()),
        fine: Some("F".to_owned()),
        correspondences: vec![],
        snapshots: vec![],
        coeff_target: Some("Q".to_owned()),
    };
    assert!(c_cmp.canonical_args().contains("\"fine\":\"F\""));

    // SolveRequest::try_from 排他フラグ検証 + canonical_args
    let conflict = SolveRequest::try_from(SolveRequestInput {
        change: "C".to_owned(),
        rational_relax: true,
        optimize: vec!["cost".to_owned()],
        ..SolveRequestInput::default()
    });
    assert_eq!(conflict.unwrap_err().code, "conflicting_flags");

    let conflict_why_not = SolveRequest::try_from(SolveRequestInput {
        change: "C".to_owned(),
        diagnose: true,
        why_not: vec![WhyNotAssignment {
            subject: "s1".to_owned(),
            field: "f".to_owned(),
            value: None,
            raw_repr: "s1.f=1".to_owned(),
        }],
        ..SolveRequestInput::default()
    });
    assert_eq!(conflict_why_not.unwrap_err().code, "conflicting_flags");

    let std_req = SolveRequest {
        change: "Law.c".to_owned(),
        mode: SolveMode::Standard {
            diagnose: true,
            rational_relax: false,
            max_candidates: Some(2),
        },
        ..SolveRequest::default()
    };
    assert!(
        std_req
            .canonical_args("s1", "Law.c")
            .contains("\"diagnose\":true")
    );

    let opt_req = SolveRequest {
        change: "Law.c".to_owned(),
        mode: SolveMode::Optimize {
            axes: vec!["cost".to_owned()],
            max_candidates: Some(3),
        },
        ..SolveRequest::default()
    };
    assert!(
        opt_req
            .canonical_args("s1", "Law.c")
            .contains("\"optimize\":[\"cost\"]")
    );

    let mut req_dirs = BTreeMap::new();
    req_dirs.insert("x.a".to_owned(), "free".to_owned());
    let fut_req = SolveRequest {
        change: "Law.c".to_owned(),
        mode: SolveMode::FutureReq {
            target: "Law.inv".to_owned(),
            extra_targets: Vec::new(),
            rational_relax: false,
            req_dirs,
            compare_laws: vec!["Law2".to_owned()],
        },
        ..SolveRequest::default()
    };
    let fut_canon = fut_req.canonical_args("s1", "Law.c");
    assert!(fut_canon.contains("\"future_req\":\"Law.inv\""));
    assert!(fut_canon.contains("\"compare_laws\":[\"Law2\"]"));

    let wn_req = SolveRequest {
        change: "Law.c".to_owned(),
        mode: SolveMode::WhyNot {
            assignments: vec![WhyNotAssignment {
                subject: "s1".to_owned(),
                field: "f".to_owned(),
                value: None,
                raw_repr: "s1.f=1".to_owned(),
            }],
        },
        ..SolveRequest::default()
    };
    assert!(
        wn_req
            .canonical_args("s1", "Law.c")
            .contains("\"why_not\":[\"s1.f=1\"]")
    );
}
