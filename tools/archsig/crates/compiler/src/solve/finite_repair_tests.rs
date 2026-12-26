use super::{
    FiniteRepairOptions, FiniteRepairStatus, solve_finite_repair, solve_finite_repair_with_options,
};
use archsig_common::control::Control;
use archsig_eval::EvalError;
use archsig_ir::{IrRat, IrValue, UndeterminedCode, lower_bundle};
use archsig_lang::test_support::check_inline;
use num_bigint::BigInt;
use std::collections::{BTreeMap, BTreeSet};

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
            assert_eq!(solutions[0].total_cost, IrRat::from_int(BigInt::from(2)));
            assert_eq!(
                solutions[0].changed_scope,
                BTreeSet::from([("svc".to_owned(), "backup".to_owned())])
            );
        }
        other => panic!("expected FiniteRepairStatus::Established, got {other:?}"),
    }
}

#[test]
fn f2_f4_finite_repair_missing_not_refuted_int_allow() {
    let schema = r#"
schema S version 1 {
  entity Cell "セル" {
    x: Z "x";
    miss_z: Z "miss_z";
  }
}
"#;
    let law = r#"
law L using S {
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
    subject c1: Cell { x = 0; }
  }
}
"#;
    let ir = lower_bundle(&check_inline(schema, law, map), None).unwrap();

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
        other => panic!("expected Established from int allow, got {other:?}"),
    }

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
            assert_eq!(solutions[0].total_cost, IrRat::from_int(BigInt::from(0)));
            assert_eq!(minimal_scopes, vec![BTreeSet::new()]);
        }
        other => panic!("expected FiniteRepairStatus::Established, got {other:?}"),
    }
}

#[test]
fn finite_repair_decomposition_handles_100_components_20_broken_and_conservative_quant_coupling() {
    let schema = r#"
schema S version 1 {
  entity Svc "svc" {
    retries: Z "retries";
  }
}
"#;
    let law = r#"
law L using S {
  invariant required min_retries(s: Svc) { s.retries >= 2 }
  change bump(s: Svc) {
    allow s.retries = 1 cost 0;
    allow s.retries = 2 cost 1;
    allow s.retries = 3 cost 2;
  }
}
"#;
    let mut map = String::from(
        "archmap M using S {\n  origin o0 observed via static_analysis @ \"a.rs:1-1\";\n  snapshot v0 by o0 {\n",
    );
    for i in 0..100 {
        let r = if i < 20 { 1 } else { 2 };
        map.push_str(&format!("    subject s{i}: Svc {{ retries = {r}; }}\n"));
    }
    map.push_str("  }\n}\n");

    let ir = lower_bundle(&check_inline(schema, law, &map), None).unwrap();
    let outcome = solve_finite_repair_with_options(
        &ir,
        "L.bump",
        Some("v0"),
        &["L.min_retries".to_owned()],
        &BTreeMap::new(),
        FiniteRepairOptions {
            max_candidates: Some(4),
            base_overlay: None,
            law_module: None,
            require_complete: false,
        },
        Some(&Control::unlimited()),
    )
    .unwrap();
    match outcome.status {
        FiniteRepairStatus::Established {
            solutions,
            minimal_scopes,
            unique,
        } => {
            assert!(!unique);
            assert!(!solutions.is_empty());
            assert!(solutions[0].reevaluation_verified);
            assert_eq!(solutions[0].changed_scope.len(), 20);
            assert!(!minimal_scopes.is_empty());
        }
        other => panic!("expected Established, got {other:?}"),
    }

    // QuantDomain::Type(Svc) で結合されると単一成分になり上限超過で安全に ResourceLimitExceeded
    let coupled_law = r#"
law L using S {
  invariant required coupled(s: Svc) {
    forall other: Svc . s.retries + other.retries >= 4
  }
  change bump(s: Svc) {
    allow s.retries = 1 cost 0;
    allow s.retries = 2 cost 1;
    allow s.retries = 3 cost 2;
  }
}
"#;
    let ir_coupled = lower_bundle(&check_inline(schema, coupled_law, &map), None).unwrap();
    let err = solve_finite_repair_with_options(
        &ir_coupled,
        "L.bump",
        Some("v0"),
        &["L.coupled".to_owned()],
        &BTreeMap::new(),
        FiniteRepairOptions {
            max_candidates: Some(4),
            base_overlay: None,
            law_module: None,
            require_complete: false,
        },
        Some(&Control::unlimited()),
    )
    .unwrap_err();
    assert!(matches!(err, EvalError::Undetermined { .. }));
}

#[test]
fn decomposed_finite_repair_checks_goal_with_scalar_param_and_missing_slot() {
    let schema = r#"
schema S version 1 {
  entity Endpoint "ep" {
    mode: Z "m";
    ok: Bool "ok";
    opt: Z "opt";
  }
}
"#;
    let law = r#"
law L using S {
  invariant required ep_ok(e: Endpoint) {
    (e.mode == 1) or e.ok
  }
  change repair_ep(e: Endpoint, flag: Bool) {
    allow e.ok = true cost 1;
    allow e.opt = 1 cost 1;
    allow e.opt = 2 cost 2;
    goal e.ok' and (e.opt' == 2);
  }
}
"#;
    let mut map = String::from(
        "archmap M using S {\n  origin o0 observed via static_analysis @ \"a.rs:1-1\";\n  snapshot v0 by o0 {\n",
    );
    for idx in 0..10usize {
        if idx == 0 {
            map.push_str("    subject e_0: Endpoint { mode = 0; ok = false; opt = 2; }\n");
        } else if idx == 1 {
            map.push_str("    subject e_1: Endpoint { mode = 1; ok = false; opt = 2; }\n");
        } else if idx == 2 {
            map.push_str("    subject e_2: Endpoint { mode = 0; ok = true; }\n");
        } else {
            map.push_str(&format!(
                "    subject e_{idx}: Endpoint {{ mode = 0; ok = true; opt = 2; }}\n"
            ));
        }
    }
    map.push_str("  }\n}\n");

    let mut bundle = check_inline(schema, law, &map);
    bundle.workspace.limits.max_enum_points = 16;
    let ir = lower_bundle(&bundle, None).unwrap();
    let outcome = solve_finite_repair_with_options(
        &ir,
        "L.repair_ep",
        Some("v0"),
        &["L.ep_ok".to_owned()],
        &BTreeMap::new(),
        FiniteRepairOptions {
            max_candidates: Some(2),
            base_overlay: None,
            law_module: None,
            require_complete: false,
        },
        Some(&Control::unlimited()),
    )
    .unwrap();
    let FiniteRepairStatus::Established { solutions, .. } = outcome.status else {
        panic!("expected Established, got {:?}", outcome.status);
    };
    let best = &solutions[0];
    assert!(best.reevaluation_verified);
    assert!(
        best.changed_scope
            .contains(&("e_1".to_owned(), "ok".to_owned())),
        "expected e_1.ok in changed_scope: {:?}",
        best.changed_scope
    );
    assert!(
        best.changed_scope
            .contains(&("e_2".to_owned(), "opt".to_owned())),
        "expected Missing slot e_2.opt in changed_scope: {:?}",
        best.changed_scope
    );
    assert_eq!(best.total_cost, IrRat::from_int(4.into()));
    assert_eq!(
        best.assignments.get(&("e_2".to_owned(), "opt".to_owned())),
        Some(&IrValue::Int(2.into()))
    );
}

#[test]
fn decomposed_finite_repair_returns_refuted_on_immutable_violation() {
    let schema = r#"
schema S version 1 {
  entity Endpoint "ep" {
    kind: Z "k";
    ok: Bool "ok";
  }
}
"#;
    let law = r#"
law L using S {
  invariant required ep_ok(e: Endpoint) { e.ok }
  change repair_ep(e: Endpoint)
    when e.kind == 1
  {
    allow e.ok = true cost 1;
  }
}
"#;
    let mut map = String::from(
        "archmap M using S {\n  origin o0 observed via static_analysis @ \"a.rs:1-1\";\n  snapshot v0 by o0 {\n",
    );
    for idx in 0..8usize {
        let ok = if idx == 0 { "false" } else { "true" };
        map.push_str(&format!(
            "    subject e_{idx}: Endpoint {{ kind = 1; ok = {ok}; }}\n"
        ));
    }
    map.push_str("    subject e_8: Endpoint { kind = 0; ok = false; }\n  }\n}\n");

    let mut bundle = check_inline(schema, law, &map);
    bundle.workspace.limits.max_enum_points = 16;
    let ir = lower_bundle(&bundle, None).unwrap();
    let outcome = solve_finite_repair_with_options(
        &ir,
        "L.repair_ep",
        Some("v0"),
        &["L.ep_ok".to_owned()],
        &BTreeMap::new(),
        FiniteRepairOptions::default(),
        Some(&Control::unlimited()),
    )
    .unwrap();
    assert!(
        matches!(outcome.status, FiniteRepairStatus::Refuted { .. }),
        "expected Refuted on immutable violation, got {:?}",
        outcome.status
    );
}

#[test]
fn decomposed_finite_repair_orders_rational_costs_mathematically() {
    let schema = r#"
schema S version 1 {
  entity Endpoint "ep" {
    tier: Z "t";
  }
}
"#;
    let law = r#"
law L using S {
  invariant required tier_ok(e: Endpoint) { e.tier >= 1 }
  change upgrade(e: Endpoint) {
    allow e.tier = 2 cost 1/2;
    allow e.tier = 1 cost 1/3;
  }
}
"#;
    let mut map = String::from(
        "archmap M using S {\n  origin o0 observed via static_analysis @ \"a.rs:1-1\";\n  snapshot v0 by o0 {\n",
    );
    for idx in 0..6usize {
        let tier = if idx < 2 { 0 } else { 1 };
        map.push_str(&format!(
            "    subject e_{idx}: Endpoint {{ tier = {tier}; }}\n"
        ));
    }
    map.push_str("  }\n}\n");

    let mut bundle = check_inline(schema, law, &map);
    bundle.workspace.limits.max_enum_points = 16;
    let ir = lower_bundle(&bundle, None).unwrap();
    let outcome = solve_finite_repair_with_options(
        &ir,
        "L.upgrade",
        Some("v0"),
        &["L.tier_ok".to_owned()],
        &BTreeMap::new(),
        FiniteRepairOptions {
            max_candidates: Some(1),
            base_overlay: None,
            law_module: None,
            require_complete: false,
        },
        Some(&Control::unlimited()),
    )
    .unwrap();
    let FiniteRepairStatus::Established { solutions, .. } = outcome.status else {
        panic!("expected Established, got {:?}", outcome.status);
    };
    assert_eq!(
        solutions[0].total_cost,
        IrRat::try_new(2.into(), 3.into()).unwrap(),
        "1/3 + 1/3 = 2/3 must beat 1/2 + 1/2 = 1"
    );

    bundle.workspace.limits.max_enum_points = 1000;
    let ir_full = lower_bundle(&bundle, None).unwrap();
    let out_full = solve_finite_repair_with_options(
        &ir_full,
        "L.upgrade",
        Some("v0"),
        &["L.tier_ok".to_owned()],
        &BTreeMap::new(),
        FiniteRepairOptions::default(),
        Some(&Control::unlimited()),
    )
    .unwrap();
    let FiniteRepairStatus::Established {
        solutions: full_sols,
        ..
    } = out_full.status
    else {
        panic!("expected Established, got {:?}", out_full.status);
    };
    assert_eq!(
        full_sols[0].total_cost,
        IrRat::try_new(2.into(), 3.into()).unwrap()
    );
}

#[test]
fn decomposed_finite_repair_handles_mixed_0param_inv_and_shared_view_quant_types() {
    let schema1 = r#"
schema S version 1 {
  entity A "a" { x: Z "x"; }
  entity C "c" { y: Z "y"; }
}
"#;
    let law1 = r#"
law L using S {
  invariant required all_a() { forall a: A . a.x == 1 }
  invariant required ok_c(c: C) { c.y == 1 }
  change fix_both(x_a: A, x_c: C) {
    allow x_a.x = 1 cost 1;
    allow x_c.y = 1 cost 1;
  }
}
"#;
    let mut map1 = String::from(
        "archmap M using S {\n  origin o0 observed via static_analysis @ \"a.rs:1-1\";\n  snapshot v0 by o0 {\n    subject a_0: A { x = 0; }\n",
    );
    for i in 0..8usize {
        let y = if i == 0 { 0 } else { 1 };
        map1.push_str(&format!("    subject c_{i}: C {{ y = {y}; }}\n"));
    }
    map1.push_str("  }\n}\n");
    let mut b1 = check_inline(schema1, law1, &map1);
    b1.workspace.limits.max_enum_points = 16;
    let ir1 = lower_bundle(&b1, None).unwrap();
    let out1 = solve_finite_repair_with_options(
        &ir1,
        "L.fix_both",
        Some("v0"),
        &["L.all_a".to_owned(), "L.ok_c".to_owned()],
        &BTreeMap::new(),
        FiniteRepairOptions::default(),
        Some(&Control::unlimited()),
    )
    .unwrap();
    assert!(
        matches!(out1.status, FiniteRepairStatus::Established { .. }),
        "expected Established with mixed 0-param inv, got {:?}",
        out1.status
    );

    let schema2 = r#"
schema S version 1 {
  entity A "a" { ok: Bool "ok"; }
  entity B "b" { ok: Bool "ok"; }
  entity C "c" { ok: Bool "ok"; }
  entity D "d" { ok: Bool "ok"; }
}
"#;
    let law2 = r#"
law L using S {
  view all_b_ok(): Bool = forall b: B . b.ok;
  invariant required inv_a(a: A) { a.ok and all_b_ok() }
  invariant required inv_c(c: C) { c.ok and all_b_ok() }
  invariant required inv_d(d: D) { d.ok }
  change fix_all(a: A, b: B, c: C, d: D) {
    allow a.ok = true cost 1;
    allow b.ok = true cost 1;
    allow c.ok = true cost 1;
    allow d.ok = true cost 1;
  }
}
"#;
    let mut map2 = String::from(
        "archmap M using S {\n  origin o0 observed via static_analysis @ \"a.rs:1-1\";\n  snapshot v0 by o0 {\n    subject a_0: A { ok = false; }\n    subject b_0: B { ok = false; }\n    subject c_0: C { ok = false; }\n",
    );
    for i in 0..8usize {
        let ok = if i == 0 { "false" } else { "true" };
        map2.push_str(&format!("    subject d_{i}: D {{ ok = {ok}; }}\n"));
    }
    map2.push_str("  }\n}\n");
    let mut b2 = check_inline(schema2, law2, &map2);
    b2.workspace.limits.max_enum_points = 16;
    let ir2 = lower_bundle(&b2, None).unwrap();
    let out2 = solve_finite_repair_with_options(
        &ir2,
        "L.fix_all",
        Some("v0"),
        &[
            "L.inv_a".to_owned(),
            "L.inv_c".to_owned(),
            "L.inv_d".to_owned(),
        ],
        &BTreeMap::new(),
        FiniteRepairOptions::default(),
        Some(&Control::unlimited()),
    )
    .unwrap();
    assert!(
        matches!(out2.status, FiniteRepairStatus::Established { .. }),
        "expected Established with shared view across invs, got {:?}",
        out2.status
    );
}

#[test]
fn decomposed_finite_repair_returns_refuted_even_when_unhealthy_combos_exceed_budget() {
    let schema = r#"
schema S version 1 {
  entity Endpoint "ep" {
    kind: Z "k";
    tier: Z "t";
  }
}
"#;
    let law = r#"
law L using S {
  invariant required ep_ok(e: Endpoint) { e.tier >= 1 }
  change repair_ep(e: Endpoint)
    when e.kind == 1
  {
    allow e.tier = 1 cost 1;
    allow e.tier = 2 cost 2;
  }
}
"#;
    let mut map = String::from(
        "archmap M using S {\n  origin o0 observed via static_analysis @ \"a.rs:1-1\";\n  snapshot v0 by o0 {\n",
    );
    for i in 0..8usize {
        map.push_str(&format!(
            "    subject e_{i}: Endpoint {{ kind = 1; tier = 0; }}\n"
        ));
    }
    map.push_str("    subject e_imm: Endpoint { kind = 0; tier = 0; }\n  }\n}\n");

    let mut bundle = check_inline(schema, law, &map);
    bundle.workspace.limits.max_enum_points = 16;
    let ir = lower_bundle(&bundle, None).unwrap();
    let outcome = solve_finite_repair_with_options(
        &ir,
        "L.repair_ep",
        Some("v0"),
        &["L.ep_ok".to_owned()],
        &BTreeMap::new(),
        FiniteRepairOptions::default(),
        Some(&Control::unlimited()),
    )
    .unwrap();
    assert!(
        matches!(outcome.status, FiniteRepairStatus::Refuted { .. }),
        "expected Refuted despite >128 mutable combos, got {:?}",
        outcome.status
    );
}

#[test]
fn note3_multi_subject_goal_primed_keeps_pre_post_separation() {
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
fn base_overlay_finite_repair_preserves_completion_baseline_and_goals() {
    let schema = r#"
schema S version 1 {
  entity Item "item" {
    x: Z "x";
    y: Z "y";
  }
}
"#;
    let law = r#"
law L using S {
  invariant required sum10(it: Item) {
    it.x + it.y >= 10
  }
  change fix_x(it: Item) {
    allow it.x = 5 cost 1;
    allow it.y = 5 cost 2;
    goal it.x' >= 5 and it.y' == it.y;
  }
}
"#;
    let map = r#"
archmap M using S {
  origin o observed via static_analysis @ "item.rs:1-4";
  snapshot s1 by o {
    subject item: Item { x = 0; }
  }
}
"#;
    let ir = lower_bundle(&check_inline(schema, law, map), None).unwrap();
    let mut base_ov = archsig_ir::SnapshotOverlay::for_snapshot("s1");
    base_ov.insert_known(("item".to_owned(), "y".to_owned()), IrValue::Int(5.into()));
    base_ov.set_provenance(
        ("item".to_owned(), "y".to_owned()),
        ir.object_model.snapshots["s1"].provenance.clone(),
    );

    let outcome = solve_finite_repair_with_options(
        &ir,
        "L.fix_x",
        Some("s1"),
        &["L.sum10".to_owned()],
        &BTreeMap::new(),
        FiniteRepairOptions {
            max_candidates: None,
            base_overlay: Some(&base_ov),
            law_module: None,
            require_complete: false,
        },
        None,
    )
    .unwrap();
    let FiniteRepairStatus::Established {
        solutions,
        minimal_scopes,
        unique,
    } = outcome.status
    else {
        panic!(
            "expected Established with base_overlay, got {:?}",
            outcome.status
        );
    };
    assert!(unique);
    assert_eq!(solutions.len(), 1);
    assert_eq!(solutions[0].total_cost, IrRat::from_int(1.into()));
    assert_eq!(
        minimal_scopes,
        vec![BTreeSet::from([("item".to_owned(), "x".to_owned())])]
    );
}
