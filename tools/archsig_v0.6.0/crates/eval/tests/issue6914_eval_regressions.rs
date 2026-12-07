//! Issue #6914 評価器・有限修復分解・`--jobs` タプル並列化回帰テスト。

use archsig_common::control::Control;
use archsig_eval::{
    EvalVal, FiniteRepairOptions, FiniteRepairStatus, InvariantStatus, VerifyEvalOptions,
    eval_expr, evaluate_invariants_with_jobs, solve_finite_repair_with_options,
};
use archsig_ir::{IrValue, lower_bundle};
use archsig_lang::check::check_bundle;
use archsig_lang::parser::{
    archmap::parse_archmap_file, law::parse_law_file, schema::parse_schema_file,
    workspace::parse_workspace_file,
};
use archsig_lang::span::SourceFile;
use std::collections::{BTreeMap, BTreeSet};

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
        &archsig_lang::ast::expr::Expr {
            kind: archsig_lang::ast::expr::ExprKind::Call {
                callee: Box::new(archsig_lang::ast::expr::Expr {
                    kind: archsig_lang::ast::expr::ExprKind::Var("test_shadow".to_owned()),
                    span: archsig_lang::span::Span::default(),
                }),
                args: vec![archsig_lang::ast::expr::Expr {
                    kind: archsig_lang::ast::expr::ExprKind::Var("p".to_owned()),
                    span: archsig_lang::span::Span::default(),
                }],
            },
            span: archsig_lang::span::Span::default(),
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
    assert!(matches!(filtered[0].status, InvariantStatus::Established { .. }));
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
        },
        Some(&Control::unlimited()),
    )
    .unwrap_err();
    assert!(matches!(err, archsig_eval::EvalError::Undetermined { .. }));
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
            map.push_str(&format!(
                "    subject it_{idx:03}: Item {{ v = {idx}; }}\n"
            ));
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
