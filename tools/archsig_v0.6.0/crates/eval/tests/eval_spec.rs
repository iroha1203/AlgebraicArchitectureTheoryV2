//! `archsig-eval` 統合テスト（Strong Kleene 三値論理・`billing` 実例・有限修復・3 担当 `assemble`・必要観測・fiber 十分性）。

use archsig_common::control::Control;
use archsig_eval::{
    AssembleStatus, EvalVal, FiberCheckStatus, FiniteRepairStatus, InvariantStatus, SlotKey,
    VerifyEvalOptions, assemble_snapshots, check_fiber_sufficiency, evaluate_invariants,
    evaluate_view, plan_needed_observations, solve_finite_repair,
};
use archsig_ir::{IrRat, IrValue, UndeterminedCode, lower_bundle};
use archsig_lang::check::{check_bundle, load_workspace};
use archsig_lang::parser::{
    archmap::parse_archmap_file, law::parse_law_file, schema::parse_schema_file,
    workspace::parse_workspace_file,
};
use archsig_lang::span::SourceFile;
use num_bigint::BigInt;
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

fn check_inline(schema: &str, law: &str, map: &str) -> archsig_lang::check::CheckedBundle {
    let ws = "workspace T {\n  root \".\";\n  schemas [\"a.atoms\"];\n  laws [\"a.law\"];\n  maps [\"a.archmap\"];\n}\n";
    let f0 = SourceFile::new(0, "archsig.workspace".to_owned(), ws.to_owned());
    let f1 = SourceFile::new(1, "a.atoms".to_owned(), schema.to_owned());
    let f2 = SourceFile::new(2, "a.law".to_owned(), law.to_owned());
    let f3 = SourceFile::new(3, "a.archmap".to_owned(), map.to_owned());
    let w = parse_workspace_file(&f0).unwrap();
    let s = parse_schema_file(&f1).unwrap();
    let l = parse_law_file(&f2).unwrap();
    let m = parse_archmap_file(&f3).unwrap();
    check_bundle(vec![f0, f1, f2, f3], &w, &[s], &[l], &[m], None).unwrap()
}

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
        EvalVal::Known(IrValue::Rat(IrRat::new(BigInt::from(800), BigInt::from(1))))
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
            let expected: SlotKey = (
                "v_conf".to_owned(),
                "inv_conf".to_owned(),
                "discount_cap".to_owned(),
            );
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
fn finite_repair_computes_minimal_scopes_cost_order_and_reevaluates() {
    let schema = r#"
schema S version 1 {
  data Tier "階層" {
    Low  "低";
    Mid  "中";
    High "高";
  }
  entity Service "サービス" {
    tier: Tier "主階層";
    backup: Tier "予備階層";
  }
}
"#;
    let law = r#"
law L using S {
  invariant required high_or_backup_high(s: Service) {
    s.tier == Tier.High or s.backup == Tier.High
  }
  change upgrade_tier(s: Service) cost 1 {
    allow s.tier = Tier.High cost 5;
    allow s.backup = Tier.High cost 2;
  }
}
"#;
    let map = r#"
archmap M using S {
  origin o observed via static_analysis @ "a.rs:1-2";
  snapshot s1 by o {
    subject svc: Service {
      tier = Tier.Low;
      backup = Tier.Low;
    }
  }
}
"#;
    let bundle = check_inline(schema, law, map);
    let ir = lower_bundle(&bundle, None).unwrap();

    let outcome = solve_finite_repair(
        &ir,
        "L.upgrade_tier",
        Some("s1"),
        &["L.high_or_backup_high".to_owned()],
        Some(&Control::unlimited()),
    )
    .unwrap();

    match &outcome.status {
        FiniteRepairStatus::Established {
            solutions,
            minimal_scopes,
            unique,
        } => {
            assert!(!unique, "two minimal single-slot repairs exist");
            assert_eq!(minimal_scopes.len(), 2);
            assert!(solutions.len() >= 2);
            assert!(solutions.iter().all(|s| s.reevaluation_verified));
            assert_eq!(
                solutions[0].total_cost,
                IrRat::new(BigInt::from(2), BigInt::from(1))
            );
            assert_eq!(
                solutions[0].changed_scope,
                BTreeSet::from([("svc".to_owned(), "backup".to_owned())])
            );
        }
        other => panic!("expected FiniteRepairStatus::Established, got {other:?}"),
    }
}

#[test]
fn assemble_snapshots_three_teams_join_conflict_and_disjoint() {
    let schema = r#"
schema S version 1 {
  entity Node "ノード" {
    weight: Z "重み";
    region: Text "地域";
  }
}
"#;
    let law_ok = r#"
law L using S {
  expose obs_a(n: Node) {
    reads n.region, n.weight;
  }
  expose obs_b(n: Node) {
    reads n.region;
  }
  correspondence glue(a: Node -> b: Node) {
    map a.region -> b.region;
  }
}
"#;
    let map_ok = r#"
archmap M using S {
  origin o1 observed via static_analysis @ "t1.rs:1-2";
  origin o2 observed via static_analysis @ "t2.rs:1-2";
  origin o3 observed via static_analysis @ "t3.rs:1-2";
  snapshot t1 by o1 {
    subject n1: Node {
      region = "ap-east";
      weight = 10;
    }
  }
  snapshot t2 by o2 {
    subject n2: Node {
      region = "ap-east";
    }
  }
  snapshot t3 by o3 {
    subject n3: Node {
      region = "ap-east";
      weight = 10;
    }
  }
}
"#;
    let ir_ok = lower_bundle(&check_inline(schema, law_ok, map_ok), None).unwrap();
    let out_ok = assemble_snapshots(
        &ir_ok,
        &["t1".to_owned(), "t2".to_owned(), "t3".to_owned()],
        &["L.glue".to_owned()],
        &[("Node.region".to_owned(), "Node.region".to_owned())],
        None,
    )
    .unwrap();
    match &out_ok.status {
        AssembleStatus::Established {
            equivalence_classes,
            cech_overlap_count,
            ..
        } => {
            assert_eq!(equivalence_classes.len(), 1);
            assert_eq!(equivalence_classes[0].len(), 3);
            assert!(*cech_overlap_count >= 1);
        }
        other => panic!("expected AssembleStatus::Established, got {other:?}"),
    }

    // Conflicting value across --join key -> Refuted with source location
    let map_conflict = r#"
archmap M using S {
  origin o1 observed via static_analysis @ "t1.rs:1-2";
  origin o2 observed via static_analysis @ "t2.rs:1-2";
  snapshot t1 by o1 {
    subject n1: Node {
      region = "ap-east";
      weight = 10;
    }
  }
  snapshot t2 by o2 {
    subject n2: Node {
      region = "ap-east";
      weight = 99;
    }
  }
}
"#;
    let ir_conflict = lower_bundle(&check_inline(schema, law_ok, map_conflict), None).unwrap();
    let out_conflict = assemble_snapshots(
        &ir_conflict,
        &["t1".to_owned(), "t2".to_owned()],
        &["L.glue".to_owned()],
        &[("Node.region".to_owned(), "Node.region".to_owned())],
        None,
    )
    .unwrap();
    match &out_conflict.status {
        AssembleStatus::Refuted {
            conflicts,
            locations,
        } => {
            assert!(!conflicts.is_empty());
            assert!(!locations.is_empty());
        }
        other => panic!("expected AssembleStatus::Refuted, got {other:?}"),
    }

    // Disjoint without shared --join keys -> Undetermined(VisibilityInsufficient)
    let map_disjoint = r#"
archmap M using S {
  origin o1 observed via static_analysis @ "t1.rs:1-2";
  origin o2 observed via static_analysis @ "t2.rs:1-2";
  snapshot t1 by o1 {
    subject n1: Node {
      region = "ap-east";
      weight = 10;
    }
  }
  snapshot t2 by o2 {
    subject n2: Node {
      region = "us-west";
      weight = 20;
    }
  }
}
"#;
    let ir_disjoint = lower_bundle(&check_inline(schema, law_ok, map_disjoint), None).unwrap();
    let out_disjoint = assemble_snapshots(
        &ir_disjoint,
        &["t1".to_owned(), "t2".to_owned()],
        &["L.glue".to_owned()],
        &[],
        None,
    )
    .unwrap();
    match &out_disjoint.status {
        AssembleStatus::Undetermined { code, .. } => {
            assert_eq!(*code, UndeterminedCode::VisibilityInsufficient);
        }
        other => panic!("expected AssembleStatus::Undetermined, got {other:?}"),
    }
}

#[test]
fn plan_needed_observations_and_fiber_sufficiency() {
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
  expose full_obs(a: Account) {
    reads a.public_tier, a.secret_balance;
  }
  invariant required positive_balance(a: Account) {
    a.secret_balance > 0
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
    subject a_ok: Account {
      public_tier = 1;
      secret_balance = 50;
    }
    subject a_bad: Account {
      public_tier = 1;
      secret_balance = -10;
    }
    subject a_miss: Account {
    }
  }
}
"#;
    let ir = lower_bundle(&check_inline(schema, law, map), None).unwrap();

    // Missing slot cost ordering
    let missing = BTreeSet::from([
        (
            "s1".to_owned(),
            "a_miss".to_owned(),
            "secret_balance".to_owned(),
        ),
        (
            "s1".to_owned(),
            "a_miss".to_owned(),
            "public_tier".to_owned(),
        ),
    ]);
    let plan = plan_needed_observations(&ir, Some("s1"), &missing, &[], None).unwrap();
    assert_eq!(plan.missing_slots.len(), 2);
    assert_eq!(plan.missing_slots[0].field, "public_tier");
    assert_eq!(
        plan.missing_slots[0].observe_cost,
        IrRat::new(BigInt::from(2), BigInt::from(1))
    );
    assert_eq!(plan.missing_slots[1].field, "secret_balance");
    assert_eq!(
        plan.missing_slots[1].observe_cost,
        IrRat::new(BigInt::from(7), BigInt::from(1))
    );

    // Fiber sufficiency: pub_obs cannot separate a_ok and a_bad -> Refuted
    let fiber_bad = check_fiber_sufficiency(
        &ir,
        Some("s1"),
        &["L.pub_obs".to_owned()],
        "L.positive_balance",
        None,
    )
    .unwrap();
    match &fiber_bad.status {
        FiberCheckStatus::Refuted { counterexamples } => {
            assert_eq!(counterexamples.len(), 1);
            assert_eq!(counterexamples[0].true_subject, "a_ok");
            assert_eq!(counterexamples[0].false_subject, "a_bad");
        }
        other => panic!("expected FiberCheckStatus::Refuted, got {other:?}"),
    }

    // Fiber sufficiency: full_obs separates all subjects -> Established
    let fiber_ok = check_fiber_sufficiency(
        &ir,
        Some("s1"),
        &["L.full_obs".to_owned()],
        "L.positive_balance",
        None,
    )
    .unwrap();
    match &fiber_ok.status {
        FiberCheckStatus::Established { checked_subjects } => {
            assert_eq!(*checked_subjects, 2);
        }
        other => panic!("expected FiberCheckStatus::Established, got {other:?}"),
    }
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

    // 3. `goal l.mode' == l.mode` with two Left subjects accepts keeping both A (via pre/post separation)
    let rep =
        solve_finite_repair(&ir, "L.set_b", Some("s1"), &["L.only_a".to_owned()], None).unwrap();
    match rep.status {
        FiniteRepairStatus::Established { solutions, .. } => {
            assert_eq!(solutions.len(), 1);
            assert!(solutions[0].changed_scope.is_empty());
        }
        other => panic!("expected Established keeping l.mode == A, got {other:?}"),
    }
}

#[test]
fn f2_f4_finite_repair_missing_not_refuted_lit_int_allow_and_fp_match_pattern() {
    let schema = r#"
schema S version 1 {
  entity Cell "セル" {
    x: Z "x";
    miss_z: Z "miss_z";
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
  invariant required eq3(c: Cell) { c.x == 3 }
  invariant required need_miss(c: Cell) { c.x == 3 and c.miss_z == 1 }
  change fix_lit(c: Cell) cost 1 {
    allow c.x = 3 cost 1;
  }
  change goal_miss(c: Cell) cost 1 {
    allow c.x = 3 cost 1;
    goal c.miss_z == 1;
  }
}
"#;
    let map = r#"
archmap M using S {
  origin o observed via static_analysis @ "cell.rs:1-4";
  snapshot s1 by o {
    subject c1: Cell { x = 0; fp = 3 mod 5; }
  }
}
"#;
    let ir = lower_bundle(&check_inline(schema, law, map), None).unwrap();

    // 1. F-2: allow c.x = 3; (`LitInt`) resolves to Int(3) and establishes eq3
    let ok =
        solve_finite_repair(&ir, "L.fix_lit", Some("s1"), &["L.eq3".to_owned()], None).unwrap();
    match ok.status {
        FiniteRepairStatus::Established { solutions, .. } => {
            assert_eq!(solutions.len(), 1);
            assert_eq!(
                solutions[0].assignments[&("c1".to_owned(), "x".to_owned())],
                IrValue::Int(BigInt::from(3))
            );
        }
        other => panic!("expected Established from LitInt allow, got {other:?}"),
    }

    // 2. F-2: Unobserved slot in invariant OR goal returns Undetermined(UnobservedDependency), not Refuted
    let miss_inv = solve_finite_repair(
        &ir,
        "L.fix_lit",
        Some("s1"),
        &["L.need_miss".to_owned()],
        None,
    )
    .unwrap();
    assert!(matches!(
        miss_inv.status,
        FiniteRepairStatus::Undetermined {
            code: UndeterminedCode::UnobservedDependency,
            ..
        }
    ));

    let miss_goal =
        solve_finite_repair(&ir, "L.goal_miss", Some("s1"), &["L.eq3".to_owned()], None).unwrap();
    assert!(matches!(
        miss_goal.status,
        FiniteRepairStatus::Undetermined {
            code: UndeterminedCode::UnobservedDependency,
            ..
        }
    ));

    // 3. F-4: match pattern Fp normalizes 8 mod 5 and -2 mod 5 to 3 mod 5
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
fn rerun2_finding1_finite_repair_normalizes_q_baseline_known_and_ctor_equivalence() {
    let schema = r#"
schema S version 1 {
  data Mode "モード" {
    A "A";
    B "B";
  }
  entity Item "要素" {
    q: Q "q";
    mode: Mode "mode";
  }
}
"#;
    let law = r#"
law L using S {
  invariant required q_holds(i: Item) {
    i.q == 3 and i.mode == Mode.A
  }
  change noop_costs(i: Item) cost 1 {
    allow i.q = 3 cost 5;
    allow i.q = 1 + 2 cost 5;
    allow i.mode = Mode.A cost 5;
  }
}
"#;
    let map = r#"
archmap M using S {
  origin o observed via static_analysis @ "item.rs:1-4";
  snapshot s1 by o {
    subject it: Item {
      q = 3;
      mode = Mode.A;
    }
  }
}
"#;
    let ir = lower_bundle(&check_inline(schema, law, map), None).unwrap();
    let res = solve_finite_repair(
        &ir,
        "L.noop_costs",
        Some("s1"),
        &["L.q_holds".to_owned()],
        None,
    )
    .unwrap();
    match res.status {
        FiniteRepairStatus::Established {
            solutions,
            minimal_scopes,
            unique,
        } => {
            assert!(
                unique,
                "expected single deduplicated noop solution, got {solutions:?}"
            );
            assert_eq!(solutions.len(), 1);
            assert!(solutions[0].changed_scope.is_empty());
            assert_eq!(
                solutions[0].total_cost,
                IrRat::new(BigInt::from(0), BigInt::from(1))
            );
            assert_eq!(minimal_scopes, vec![BTreeSet::new()]);
        }
        other => panic!("expected FiniteRepairStatus::Established, got {other:?}"),
    }
}
