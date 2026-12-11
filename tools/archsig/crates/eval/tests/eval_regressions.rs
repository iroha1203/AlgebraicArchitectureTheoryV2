//! 評価器・有限修復分解・`eval_pow` 上限/協調中断の回帰テスト。

use archsig_common::control::Checkpoint;
use archsig_common::control::Control;
use archsig_common::control::Signal;
use archsig_common::limits::DEFAULT_MAX_BIGINT_BITS;
use archsig_eval::EvalError;
use archsig_eval::EvalVal;
use archsig_eval::InvariantStatus;
use archsig_eval::VerifyEvalOptions;
use archsig_eval::eval_expr;
use archsig_eval::evaluate_invariants_with_jobs;
use archsig_eval::value_ops::eval_pow;
use archsig_ir::IrRat;
use archsig_ir::IrValue;
use archsig_ir::UndeterminedCode;
use archsig_ir::lower_bundle;
use archsig_lang::test_support::check_inline;
use num_bigint::BigInt;
use num_bigint::BigUint;
use std::collections::BTreeMap;
use std::collections::BTreeSet;
use std::sync::Arc;
use std::sync::atomic::AtomicI32;

// --- merged from issue6914_eval_regressions ---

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

// --- merged from issue7043_pow_limits ---

#[test]
fn eval_pow_rejects_huge_exponents_without_oom_or_hang() {
    let err_int = eval_pow(
        EvalVal::Known(IrValue::Int(BigInt::from(2))),
        100_000_000,
        DEFAULT_MAX_BIGINT_BITS,
        None,
    )
    .unwrap_err();
    assert!(matches!(
        err_int,
        EvalError::Undetermined {
            code: UndeterminedCode::ResourceLimitExceeded,
            ..
        }
    ));

    let err_rat = eval_pow(
        EvalVal::Known(IrValue::Rat(
            IrRat::try_new(BigInt::from(1), BigInt::from(2)).unwrap(),
        )),
        100_000_000,
        DEFAULT_MAX_BIGINT_BITS,
        None,
    )
    .unwrap_err();
    assert!(matches!(
        err_rat,
        EvalError::Undetermined {
            code: UndeterminedCode::ResourceLimitExceeded,
            ..
        }
    ));

    // (-1) / 1 の巨大指数もハングせず O(1) で評価される
    let ok_one = eval_pow(
        EvalVal::Known(IrValue::Int(BigInt::from(1))),
        u32::MAX,
        DEFAULT_MAX_BIGINT_BITS,
        None,
    )
    .unwrap();
    assert_eq!(ok_one, EvalVal::Known(IrValue::Int(BigInt::from(1))));

    let ok_fp = eval_pow(
        EvalVal::Known(IrValue::Fp {
            value: BigInt::from(3),
            modulus: BigUint::from(7u32),
        }),
        u32::MAX,
        DEFAULT_MAX_BIGINT_BITS,
        None,
    )
    .unwrap();
    assert!(matches!(ok_fp, EvalVal::Known(IrValue::Fp { .. })));
}

#[test]
fn eval_pow_honors_cooperative_cancellation() {
    let flag = Arc::new(AtomicI32::new(2));
    let cancelled = Control::from_signal_flag(flag, 2, 15);
    let err = eval_pow(
        EvalVal::Known(IrValue::Fp {
            value: BigInt::from(2),
            modulus: BigUint::from(101u32),
        }),
        99,
        DEFAULT_MAX_BIGINT_BITS,
        Some(&cancelled),
    )
    .unwrap_err();
    assert!(matches!(
        err,
        EvalError::Interrupted {
            signal: Signal::Int,
            ..
        }
    ));

    let probe_ctl = Control::new(|pt| {
        if pt == Checkpoint::Expression {
            Some(Signal::Timeout)
        } else {
            None
        }
    });
    let err2 = eval_pow(
        EvalVal::Known(IrValue::Int(BigInt::from(2))),
        4,
        DEFAULT_MAX_BIGINT_BITS,
        Some(&probe_ctl),
    )
    .unwrap_err();
    assert!(matches!(
        err2,
        EvalError::Interrupted {
            signal: Signal::Timeout,
            ..
        }
    ));
}
