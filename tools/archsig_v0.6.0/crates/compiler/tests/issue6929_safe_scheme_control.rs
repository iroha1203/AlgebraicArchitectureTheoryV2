//! Issue #6929: 有限制御ガード付き多項式操作の無界 `verify --all-words` 決定核統合テスト。

use crate::common;

use archsig_common::control::Control;
use archsig_compiler::{CompileCtx, VerifyRequest, compile_and_run_verify};
use archsig_ir::{BackendKind, NextAction, SourceFreshness, UndeterminedCode, UnifiedIr, Verdict};
use common::compile_inline;
use std::path::Path;

fn run_all_words(
    ir: &UnifiedIr,
    snap: &str,
    entity: &str,
    targets: Vec<String>,
    dual_probe: bool,
) -> (archsig_ir::ResponseEnvelope, archsig_ir::EvidenceDoc) {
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
            targets,
            all_words: true,
            entity: Some(entity.to_owned()),
            dual_probe,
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
