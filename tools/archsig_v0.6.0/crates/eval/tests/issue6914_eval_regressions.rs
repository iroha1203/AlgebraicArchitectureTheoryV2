//! Issue #6914 評価器・有限修復分解・`--jobs` タプル並列化回帰テスト。

use archsig_common::control::Control;
use archsig_eval::{
    EvalVal, InvariantStatus, VerifyEvalOptions, eval_expr, evaluate_invariants_with_jobs,
};
use archsig_ir::{IrValue, lower_bundle};
use archsig_lang::test_support::check_inline;
use std::collections::{BTreeMap, BTreeSet};

#[test]
fn env_inplace_restore_and_owned_all_and_excluded_subjects_work_accurately() {
    let schema = r#"
schema S version 1 {
  entity Parent "p" {
    child_sum: Z "cs";
  }
  entity Child owned by p: Parent "c" {
    weight: Z "w";
  }
  data OptZ "optz" {
    NoneZ "none";
    SomeZ(Z) "some";
  }
}
"#;
    let law = r#"
law L using S {
  view test_shadow(p: Parent): Z =
    let x = 10 in
    let y = (match SomeZ(3) {
      SomeZ(mx) => mx + 1;
      NoneZ => 0;
    }) in
    let zs = [x + z | z in [1, 2]] in
    let seq = (let a = 3 in a) + (let a = 7 in a) in
    let ok = (forall c: Child . c.weight >= 0) in
    x + y + seq + sum([c.weight | c in owned<Child>(p)]) + count(zs) + (if ok then 100 else 0);

  invariant required ok_inv(p: Parent) {
    forall c: Child . c.weight >= 0
  }
}
"#;
    let map = r#"
archmap M using S {
  origin o0 observed via static_analysis @ "a.rs:1-1";
  snapshot v0 by o0 {
    subject p1: Parent { child_sum = 0; }
    subject c1: Child owned by p1 { weight = 5; }
    subject c2: Child owned by p1 { weight = -1; }
  }
}
"#;
    let ir = lower_bundle(&check_inline(schema, law, map), None).unwrap();
    let view = &ir.visibility_cover.views["L.test_shadow"];

    // 通常の評価では c2 (weight=-1) のため ok=false かつ owned 合計 = 4
    let mut excl = BTreeSet::new();
    excl.insert("c2".to_owned());

    let ctx_excl = archsig_eval::EvalCtx {
        ir: &ir,
        snapshot_id: "v0",
        overlay: None,
        post_overlay: None,
        module_name: "L",
        using_schemas: &ir.object_model.snapshots["v0"].using_schemas,
        control: Some(&Control::unlimited()),
        excluded_subjects: Some(&excl),
    };
    let mut env = BTreeMap::new();
    env.insert(
        "p".to_owned(),
        EvalVal::Known(IrValue::SubjectRef {
            snapshot: "v0".to_owned(),
            subject: "p1".to_owned(),
        }),
    );
    // test_shadow body: x=10, match(y)=4, seq=10, owned_sum(c2除外)=5, count(zs)=2, ok=true(100) => 131
    let mut trace = archsig_eval::EvalTrace::default();
    let v = eval_expr(
        &ctx_excl,
        &archsig_ir::TypedExpr {
            kind: archsig_ir::TypedExprKind::ViewCall {
                view_qname: view.qname.clone(),
                args: vec![archsig_ir::TypedExpr {
                    kind: archsig_ir::TypedExprKind::Var("p".to_owned()),
                    ty: view.params[0].1.clone(),
                }],
            },
            ty: view.ret_ty.clone(),
        },
        &env,
        &mut trace,
        0,
    )
    .unwrap();
    assert_eq!(v, EvalVal::Known(IrValue::Int(131.into())));
    assert_eq!(view.params.len(), 1);

    // 除外なしの evaluate_invariants は refuted、c2 除外時は established
    let full = evaluate_invariants_with_jobs(
        &ir,
        &VerifyEvalOptions {
            snapshot: Some("v0".to_owned()),
            ..VerifyEvalOptions::default()
        },
        Some(&Control::unlimited()),
        1,
    )
    .unwrap();
    assert!(matches!(full[0].status, InvariantStatus::Refuted { .. }));

    let filtered = evaluate_invariants_with_jobs(
        &ir,
        &VerifyEvalOptions {
            snapshot: Some("v0".to_owned()),
            excluded_subjects: Some(excl),
            ..VerifyEvalOptions::default()
        },
        Some(&Control::unlimited()),
        1,
    )
    .unwrap();
    assert!(matches!(
        filtered[0].status,
        InvariantStatus::Established { .. }
    ));
}

#[test]
fn evaluate_invariants_with_jobs_matches_serial_exactly_on_large_domains() {
    let schema = r#"
schema S version 1 {
  entity Item "item" {
    v: Z "v";
    opt: Z "opt";
  }
}
"#;
    let law = r#"
law L using S {
  invariant required a_ok(i: Item) { i.v >= 0 }
  invariant required b_bad(i: Item) { i.v < 350 }
  invariant required c_miss(i: Item) { i.opt >= 0 }
}
"#;
    let mut map = String::from(
        "archmap M using S {\n  origin o0 observed via static_analysis @ \"a.rs:1-1\";\n  snapshot v0 by o0 {\n",
    );
    for idx in 0..400usize {
        if idx == 290 {
            map.push_str(&format!("    subject it_{idx:03}: Item {{ v = {idx}; }}\n"));
        } else {
            map.push_str(&format!(
                "    subject it_{idx:03}: Item {{ v = {idx}; opt = 1; }}\n"
            ));
        }
    }
    map.push_str("  }\n}\n");

    let mut bundle = check_inline(schema, law, &map);
    bundle.workspace.limits.max_enum_points = 10_000;
    let ir = lower_bundle(&bundle, None).unwrap();
    let opts = VerifyEvalOptions {
        snapshot: Some("v0".to_owned()),
        ..VerifyEvalOptions::default()
    };
    let s1 = evaluate_invariants_with_jobs(&ir, &opts, Some(&Control::unlimited()), 1).unwrap();
    let s4 = evaluate_invariants_with_jobs(&ir, &opts, Some(&Control::unlimited()), 4).unwrap();
    assert_eq!(s1, s4);
    assert!(matches!(
        s4[0].status,
        InvariantStatus::Established {
            checked_tuples: 400,
            ..
        }
    ));
    match &s4[1].status {
        InvariantStatus::Refuted { bindings, .. } => {
            assert_eq!(
                bindings.get("i"),
                Some(&IrValue::SubjectRef {
                    snapshot: "v0".to_owned(),
                    subject: "it_350".to_owned()
                })
            );
        }
        other => panic!("expected first counterexample it_350, got {other:?}"),
    }
    assert!(matches!(s4[2].status, InvariantStatus::Undetermined { .. }));
}
