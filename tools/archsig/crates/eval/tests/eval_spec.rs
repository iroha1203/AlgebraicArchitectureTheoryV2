//! `archsig-eval` 統合テスト（Strong Kleene 三値論理・`billing` 実例・有限修復・3 担当 `assemble`・必要観測・fiber 十分性）。

use archsig_common::control::Control;
use archsig_eval::{
    EvalVal, InvariantStatus, SlotKey, VerifyEvalOptions, evaluate_invariants, evaluate_view,
    plan_needed_observations,
};
use archsig_ir::{IrRat, IrValue, UndeterminedCode, lower_bundle};
use archsig_lang::check::load_workspace;
use archsig_lang::test_support::check_inline;
use num_bigint::BigInt;
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

#[test]
fn billing_example_v1_v2_and_evaluate_view() {
    let manifest_dir = Path::new(env!("CARGO_MANIFEST_DIR"));
    let ws_path =
        manifest_dir.join("../../../../docs/tool/archsig_v0_6_0_io/examples/archsig.workspace");
    let bundle = load_workspace(&ws_path).unwrap();
    let ir = lower_bundle(&bundle, None).unwrap();

    // v1: inv_cancel has status = InvoiceStatus.Cancelled, so `discount_within_cap`
    // (`when inv.status != InvoiceStatus.Cancelled`) is not_applicable (0 checked, 1 not_applicable).
    let v1_outcomes = evaluate_invariants(
        &ir,
        &VerifyEvalOptions {
            snapshot: Some("v1".to_owned()),
            targets: vec![
                "BillingRules.discount_within_cap".to_owned(),
                "BillingRules.non_negative_total".to_owned(),
                "BillingRules.cancel_zero_discount".to_owned(),
            ],
            ..VerifyEvalOptions::default()
        },
        Some(&Control::unlimited()),
    )
    .unwrap();
    assert_eq!(v1_outcomes.len(), 3);

    match &v1_outcomes[0].status {
        InvariantStatus::Established {
            checked_tuples,
            not_applicable_tuples,
        } => {
            assert_eq!(*checked_tuples, 0);
            assert_eq!(*not_applicable_tuples, 1);
        }
        other => panic!("expected Established on v1 discount_within_cap, got {other:?}"),
    }

    match &v1_outcomes[1].status {
        InvariantStatus::Established {
            checked_tuples,
            not_applicable_tuples,
        } => {
            assert!(*checked_tuples >= 1);
            assert_eq!(*not_applicable_tuples, 0);
        }
        other => panic!("expected Established on v1 non_negative_total, got {other:?}"),
    }

    match &v1_outcomes[2].status {
        InvariantStatus::Refuted { locations, .. } => {
            assert!(!locations.is_empty());
        }
        other => panic!("expected Refuted on v1 cancel_zero_discount, got {other:?}"),
    }

    // v2: discount_within_cap -> Established (discount_cap = 300 is observed)
    let v2_outcomes = evaluate_invariants(
        &ir,
        &VerifyEvalOptions {
            snapshot: Some("v2".to_owned()),
            targets: vec!["BillingRules.discount_within_cap".to_owned()],
            ..VerifyEvalOptions::default()
        },
        Some(&Control::unlimited()),
    )
    .unwrap();
    assert!(matches!(
        v2_outcomes[0].status,
        InvariantStatus::Established { .. }
    ));

    // evaluate_view on BillingRules.net_amount with --bind inv=@v1/inv_cancel -> Known(Rat(800/1))
    let mut bindings = BTreeMap::new();
    bindings.insert("inv".to_owned(), ("v1".to_owned(), "inv_cancel".to_owned()));
    let view_out = evaluate_view(
        &ir,
        "BillingRules.net_amount",
        &VerifyEvalOptions {
            snapshot: Some("v1".to_owned()),
            bindings,
            ..VerifyEvalOptions::default()
        },
        Some(&Control::unlimited()),
    )
    .unwrap();
    assert_eq!(
        view_out.value,
        EvalVal::Known(IrValue::Rat(IrRat::from_int(BigInt::from(800))))
    );

    // Unobserved slot on a Confirmed Invoice with omitted discount_cap -> Undetermined(UnobservedDependency)
    let schema = r#"
schema Billing version 1 {
  entity Invoice "請求レコード" {
    status:       InvoiceStatus "状態";
    subtotal:     Q             "小計";
    discount:     Q             "割引";
    discount_cap: Q             "上限";
    total:        Q             "合計";
  }
  data InvoiceStatus "状態種別" {
    Draft     "下書き";
    Confirmed "確定";
    Cancelled "取消";
  }
}
"#;
    let law = r#"
law BillingRules using Billing {
  invariant required discount_within_cap(inv: Invoice) when inv.status != InvoiceStatus.Cancelled {
    inv.discount <= inv.discount_cap
  }
}
"#;
    let map = r#"
archmap BillingObs using Billing {
  origin sa observed via static_analysis @ "services/billing.rs:1-10";
  snapshot v_conf by sa {
    subject inv_conf: Invoice {
      status   = InvoiceStatus.Confirmed;
      subtotal = 1000;
      discount = 200;
      total    = 800;
    }
  }
}
"#;
    let ir_miss = lower_bundle(&check_inline(schema, law, map), None).unwrap();
    let miss_res = evaluate_invariants(
        &ir_miss,
        &VerifyEvalOptions {
            snapshot: Some("v_conf".to_owned()),
            ..VerifyEvalOptions::default()
        },
        None,
    )
    .unwrap();
    match &miss_res[0].status {
        InvariantStatus::Undetermined {
            code,
            missing_slots,
            ..
        } => {
            assert_eq!(*code, UndeterminedCode::UnobservedDependency);
            let expected = SlotKey::new("v_conf", "inv_conf", "discount_cap");
            assert!(missing_slots.contains(&expected));
        }
        other => panic!("expected Undetermined(UnobservedDependency), got {other:?}"),
    }
}

#[test]
fn strong_kleene_three_valued_logic_and_missing_non_coercion() {
    let schema = r#"
schema S version 1 {
  entity Item "項目" {
    known_bool: Bool "既知真偽値";
    unknown_int: Z "未観測整数";
    unknown_opt: Option<Z> "未観測オプション";
    unknown_list: List<Z> "未観測リスト";
  }
}
"#;
    let law = r#"
law L using S {
  invariant required sk_and_false_short_circuits(i: Item) {
    not (false and (i.unknown_int == 1))
  }
  invariant required sk_or_true_short_circuits(i: Item) {
    (i.known_bool or (i.unknown_int == 1))
  }
  invariant required missing_int_not_zero(i: Item) {
    i.unknown_int == 0
  }
  invariant required missing_opt_not_none(i: Item) {
    i.unknown_opt == none
  }
  invariant required missing_list_not_empty(i: Item) {
    i.unknown_list == []
  }
}
"#;
    let map = r#"
archmap M using S {
  origin o observed via static_analysis @ "a.rs:1-2";
  snapshot s1 by o {
    subject i1: Item {
      known_bool = true;
    }
  }
}
"#;
    let bundle = check_inline(schema, law, map);
    let ir = lower_bundle(&bundle, None).unwrap();

    let res = evaluate_invariants(
        &ir,
        &VerifyEvalOptions {
            snapshot: Some("s1".to_owned()),
            targets: vec![
                "L.sk_and_false_short_circuits".to_owned(),
                "L.sk_or_true_short_circuits".to_owned(),
                "L.missing_int_not_zero".to_owned(),
                "L.missing_opt_not_none".to_owned(),
                "L.missing_list_not_empty".to_owned(),
            ],
            ..VerifyEvalOptions::default()
        },
        None,
    )
    .unwrap();

    assert!(matches!(res[0].status, InvariantStatus::Established { .. }));
    assert!(matches!(res[1].status, InvariantStatus::Established { .. }));
    assert!(matches!(
        res[2].status,
        InvariantStatus::Undetermined {
            code: UndeterminedCode::UnobservedDependency,
            ..
        }
    ));
    assert!(matches!(
        res[3].status,
        InvariantStatus::Undetermined {
            code: UndeterminedCode::UnobservedDependency,
            ..
        }
    ));
    assert!(matches!(
        res[4].status,
        InvariantStatus::Undetermined {
            code: UndeterminedCode::UnobservedDependency,
            ..
        }
    ));
}

#[test]
fn plan_needed_observations_orders_by_cost() {
    let schema = r#"
schema S version 1 {
  entity Account "口座" {
    public_tier: Z "公開区分";
    secret_balance: Z "非公開残高";
  }
}
"#;
    let law = r#"
law L using S {
  expose pub_obs(a: Account) {
    reads a.public_tier;
    optional_reads a.secret_balance cost 7;
  }
  change obs_tier(a: Account) {
    observe_cost a.public_tier = 2;
  }
}
"#;
    let map = r#"
archmap M using S {
  origin o observed via static_analysis @ "acct.rs:1-5";
  snapshot s1 by o {
    subject a_miss: Account {
    }
  }
}
"#;
    let ir = lower_bundle(&check_inline(schema, law, map), None).unwrap();

    // Missing slot cost ordering
    let missing = BTreeSet::from([
        SlotKey::new("s1", "a_miss", "secret_balance"),
        SlotKey::new("s1", "a_miss", "public_tier"),
    ]);
    let plan = plan_needed_observations(&ir, Some("s1"), &missing, &[], None).unwrap();
    assert_eq!(plan.missing_slots.len(), 2);
    assert_eq!(plan.missing_slots[0].field, "public_tier");
    assert_eq!(
        plan.missing_slots[0].observe_cost,
        IrRat::from_int(BigInt::from(2))
    );
    assert_eq!(plan.missing_slots[1].field, "secret_balance");
    assert_eq!(
        plan.missing_slots[1].observe_cost,
        IrRat::from_int(BigInt::from(7))
    );
}

#[test]
fn note3_bind_type_check_fp_annotation_and_multi_subject_goal_primed() {
    let schema = r#"
schema S version 1 {
  data Mode "モード" { A "A"; B "B"; }
  entity Left "左" {
    mode: Mode "mode";
    score: Fp(5) "score";
  }
  entity Right "右" {
    mode: Mode "mode";
  }
}
"#;
    let law = r#"
law L using S {
  view check_fp(l: Left): Bool = (l.score == (8 mod 5 : Fp(5))) and ((some(3) : Option<Q>) == some((3 : Q)));
  invariant required only_a(l: Left) { l.mode == Mode.A }
  change set_b(l: Left) cost 1 {
    allow l.mode = Mode.B cost 1;
    goal l.mode' == l.mode;
  }
}
"#;
    let map = r#"
archmap M using S {
  origin o observed via static_analysis @ "note3.rs:1-4";
  snapshot s1 by o {
    subject l1: Left { mode = Mode.A; score = 3 mod 5; }
    subject l2: Left { mode = Mode.A; score = 1 mod 5; }
    subject r1: Right { mode = Mode.A; }
  }
}
"#;
    let ir = lower_bundle(&check_inline(schema, law, map), None).unwrap();

    // 1. (8 : Fp(5)) normalizes to 3 mod 5 and evaluates true on l1
    let mut good_bind = BTreeMap::new();
    good_bind.insert("l".to_owned(), ("s1".to_owned(), "l1".to_owned()));
    let fp_out = evaluate_view(
        &ir,
        "L.check_fp",
        &VerifyEvalOptions {
            snapshot: Some("s1".to_owned()),
            bindings: good_bind,
            ..VerifyEvalOptions::default()
        },
        None,
    )
    .unwrap();
    assert_eq!(fp_out.value, EvalVal::Known(IrValue::Bool(true)));

    // 2. `--bind` with mismatched entity type Right vs Left yields EvalError::Usage
    let mut bad_bind = BTreeMap::new();
    bad_bind.insert("l".to_owned(), ("s1".to_owned(), "r1".to_owned()));
    let err = evaluate_view(
        &ir,
        "L.check_fp",
        &VerifyEvalOptions {
            snapshot: Some("s1".to_owned()),
            bindings: bad_bind,
            ..VerifyEvalOptions::default()
        },
        None,
    )
    .unwrap_err();
    assert!(matches!(err, archsig_eval::EvalError::Usage(_)));
}

#[test]
fn f4_fp_match_pattern_normalizes_modulus_residues() {
    let schema = r#"
schema S version 1 {
  entity Cell "セル" {
    fp: Fp(5) "fp";
  }
}
"#;
    let law = r#"
law L using S {
  view fp_match(c: Cell): Bool = match c.fp {
    8 mod 5 => true;
    _ => false;
  };
  view fp_match_neg(c: Cell): Bool = match c.fp {
    -2 mod 5 => true;
    _ => false;
  };
}
"#;
    let map = r#"
archmap M using S {
  origin o observed via static_analysis @ "cell.rs:1-4";
  snapshot s1 by o {
    subject c1: Cell { fp = 3 mod 5; }
  }
}
"#;
    let ir = lower_bundle(&check_inline(schema, law, map), None).unwrap();

    // F-4: match pattern Fp normalizes 8 mod 5 and -2 mod 5 to 3 mod 5
    let mut bind = BTreeMap::new();
    bind.insert("c".to_owned(), ("s1".to_owned(), "c1".to_owned()));
    let m1 = evaluate_view(
        &ir,
        "L.fp_match",
        &VerifyEvalOptions {
            snapshot: Some("s1".to_owned()),
            bindings: bind.clone(),
            ..VerifyEvalOptions::default()
        },
        None,
    )
    .unwrap();
    assert_eq!(m1.value, EvalVal::Known(IrValue::Bool(true)));

    let m2 = evaluate_view(
        &ir,
        "L.fp_match_neg",
        &VerifyEvalOptions {
            snapshot: Some("s1".to_owned()),
            bindings: bind,
            ..VerifyEvalOptions::default()
        },
        None,
    )
    .unwrap();
    assert_eq!(m2.value, EvalVal::Known(IrValue::Bool(true)));
}

#[test]
fn slot_key_map_key_preserves_brackets_and_resolves_map_value_type() {
    let schema = r#"
schema MapSlot version 1 {
  entity Holder "保持者" {
    weights: Map<Bool, Q> "重み";
  }
}
"#;
    let law = r#"
law MapLaw using MapSlot {
  invariant required positive_weight(h: Holder) {
    true
  }
}
"#;
    let map = r#"
archmap MapSnap using MapSlot {
  origin o observed via static_analysis @ "map.rs:1-5";
  snapshot s1 by o {
    subject h1: Holder {
    }
  }
}
"#;
    let ir = lower_bundle(&check_inline(schema, law, map), None).unwrap();
    let key = SlotKey::with_map_key("s1", "h1", "weights", "a[nested]b");
    assert_eq!(key.display_field(), "weights[a[nested]b]");
    assert_eq!(archsig_eval::expr::slot_key_to_ir_type(&ir, &key), "Q");
}
