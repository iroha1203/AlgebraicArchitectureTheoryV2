//! Issue #7005 Wave 3 (P-3・P-10・S-3 eval/lowering) 回帰テスト:
//! - P-3: `plan-obs --from-trace --compare <LawModule>` のガード付き操作で `guarded_operations` に
//!   実際の `op.qname` 列が格納されること
//! - P-10: `SnapshotOverlay::lookup_field` が 7 状態（`OverrideKnown`, `OverrideMissing`,
//!   `BaselineKnown`, `BaselineMissing`, `SnapshotMissing`, `SubjectMissing`, `FieldMissing`）を厳密区別すること
//! - S-3: 深い合成 `TypedExpr` に対する `eval_expr` および深い `ValueExpr` の `lower_value_expr` が
//!   スタックオーバーフローせず安全に終了すること

mod common;

use archsig_common::control::Control;
use archsig_compiler::{CompileCtx, PlanObsMode, PlanObsRequest, compile_and_run_plan_obs};
use archsig_eval::{EvalCtx, EvalTrace, EvalVal, eval_expr};
use archsig_ir::{
    IrValue, OverlayEntry, OverlayFieldState, ProvenanceRef, SnapshotOverlay, SourceFreshness,
    TypedExpr, TypedExprKind, UndeterminedCode, Verdict, WireJson, lower_value_expr,
    validate_finding_detail,
};
use archsig_lang::ast::archmap::{ValueExpr, ValueExprKind};
use archsig_lang::ast::expr::UnaryOp;
use archsig_lang::check::schema::ResolvedType;
use archsig_lang::span::Span;
use common::compile_inline;
use std::collections::BTreeMap;

fn wire_field<'a>(w: &'a WireJson, key: &str) -> Option<&'a WireJson> {
    match w {
        WireJson::Obj(m) => m.get(key),
        _ => None,
    }
}

#[test]
fn p3_plan_obs_compare_guarded_law_populates_actual_guarded_operations() {
    let schema = r#"
schema GSch version 1 {
  entity Counter "c" {
    x: Z "x";
  }
}
"#;
    let law = r#"
law GLaw using GSch {
  invariant required pos(c: Counter) { c.x >= 0 }
  operation inc_a(c: Counter) when c.x < 10 {
    c.x' = c.x + 1;
  }
  operation inc_b(c: Counter) when c.x >= 0 {
    c.x' = c.x + 2;
  }
}
"#;
    let map = r#"
archmap GMap using GSch {
  origin o1 observed via runtime_observation @ "src/c.rs:1";
  snapshot s0 by o1 {
    subject c1: Counter { x = 1; }
  }
  trace tr1 on Counter observing Z by o1 {
    [ ] => 1;
    [ inc_a() ] => 2;
  }
}
"#;
    let ir = compile_inline(schema, law, map);
    let ctrl = Control::unlimited();
    let ctx = CompileCtx {
        ir: &ir,
        state_dir: None,
        control: &ctrl,
        no_cache: true,
        no_fsync: false,
        source_freshness: SourceFreshness::Fresh,
    };
    let req = PlanObsRequest {
        mode: PlanObsMode::FromTrace,
        trace: Some("tr1".to_owned()),
        compare: Some("GLaw".to_owned()),
        snapshot: Some("s0".to_owned()),
        ..PlanObsRequest::default()
    };
    let (env, _ev) = compile_and_run_plan_obs(&ctx, &req).unwrap();
    assert_eq!(env.verdict, Verdict::Undetermined);
    assert!(env.validate(true).is_ok(), "issues={:?}", env.issues);

    let f = env
        .findings
        .iter()
        .find(|f| f.code == UndeterminedCode::GuardedOperationRequiresModelCheck.as_str())
        .expect("expected guarded_operation_requires_model_check finding");
    validate_finding_detail(f).unwrap();
    assert_eq!(
        wire_field(&f.detail, "guarded_operations"),
        Some(&WireJson::Arr(vec![
            WireJson::Str("GLaw.inc_a".to_owned()),
            WireJson::Str("GLaw.inc_b".to_owned()),
        ])),
        "guarded_operations must list actual op.qname values: {:?}",
        f.detail
    );
}

#[test]
fn p10_snapshot_overlay_encapsulation_and_seven_field_states() {
    let schema = r#"
schema OvSch version 1 {
  entity Item "item" {
    a: Z "a";
    b: Z "b";
  }
}
"#;
    let law = r#"
law OvLaw using OvSch {
  invariant required ok(i: Item) { i.a == i.a }
}
"#;
    let map = r#"
archmap OvMap using OvSch {
  origin o1 observed via static_analysis @ "a.rs:1";
  snapshot s0 by o1 {
    subject i1: Item { a = 10; }
  }
}
"#;
    let ir = compile_inline(schema, law, map);

    let mut ov = SnapshotOverlay::for_snapshot("s0");
    assert!(ov.is_empty());
    assert_eq!(ov.override_len(), 0);

    // BaselineKnown vs BaselineMissing vs absence states before any override
    assert_eq!(
        ov.lookup_field(&ir, "s0", "i1", "a"),
        OverlayFieldState::BaselineKnown(&IrValue::Int(10.into()))
    );
    assert_eq!(
        ov.lookup_field(&ir, "s0", "i1", "b"),
        OverlayFieldState::BaselineMissing
    );
    assert!(ov.lookup_field(&ir, "s0", "i1", "b").is_missing());
    assert!(!ov.lookup_field(&ir, "s0", "i1", "b").is_absent());

    assert_eq!(
        ov.lookup_field(&ir, "no_snap", "i1", "a"),
        OverlayFieldState::SnapshotMissing
    );
    assert!(ov.lookup_field(&ir, "no_snap", "i1", "a").is_absent());
    assert_eq!(
        ov.lookup_field(&ir, "s0", "no_subj", "a"),
        OverlayFieldState::SubjectMissing
    );
    assert_eq!(
        ov.lookup_field(&ir, "s0", "i1", "no_field"),
        OverlayFieldState::FieldMissing
    );

    // OverrideKnown & OverrideMissing & provenance & removal
    ov.insert_known(("i1".to_owned(), "b".to_owned()), IrValue::Int(42.into()));
    ov.insert_missing(("i1".to_owned(), "a".to_owned()));
    ov.set_provenance(
        ("i1".to_owned(), "b".to_owned()),
        ProvenanceRef {
            origin_id: "o1".to_owned(),
            origin_mode: archsig_ir::OriginMode::Observed,
            origin_kind: archsig_ir::OriginKind::StaticAnalysis,
            anchor_path: Some("a.rs".to_owned()),
            range_label: None,
            byte_span: None,
            line_start: Some(1),
            line_end: Some(1),
        },
    );
    assert_eq!(ov.override_len(), 2);
    assert_eq!(
        ov.get_override("i1", "b"),
        Some(&OverlayEntry::Known(IrValue::Int(42.into())))
    );
    assert_eq!(ov.get_override("i1", "a"), Some(&OverlayEntry::Missing));
    assert_eq!(
        ov.lookup_field(&ir, "s0", "i1", "b"),
        OverlayFieldState::OverrideKnown(&IrValue::Int(42.into()))
    );
    assert_eq!(
        ov.lookup_field(&ir, "s0", "i1", "a"),
        OverlayFieldState::OverrideMissing
    );
    assert!(ov.provenance("i1", "b").is_some());

    // remove_override restores baseline state and drops provenance
    let removed = ov.remove_override(&("i1".to_owned(), "b".to_owned()));
    assert_eq!(removed, Some(OverlayEntry::Known(IrValue::Int(42.into()))));
    assert!(ov.provenance("i1", "b").is_none());
    assert_eq!(
        ov.lookup_field(&ir, "s0", "i1", "b"),
        OverlayFieldState::BaselineMissing
    );
}

#[test]
fn s3_eval_and_ir_lowering_bound_deep_synthetic_ast() {
    let schema = r#"schema E version 1 { entity A "a" { x: Bool "x"; } }"#;
    let law = r#"law L using E { invariant required ok(a: A) { a.x == a.x } }"#;
    let map = r#"
archmap M using E {
  origin o1 observed via static_analysis @ "a.rs:1";
  snapshot s0 by o1 { subject a1: A { x = true; } }
}
"#;
    let ir = compile_inline(schema, law, map);
    let snap = &ir.object_model.snapshots["s0"];

    // 1. 600 段の合成 TypedExpr を eval_expr に渡してもスタックオーバーフローせず EvalError を返す
    let mut te = TypedExpr {
        kind: TypedExprKind::Bool(true),
        ty: ResolvedType::Bool,
    };
    for _ in 0..600 {
        te = TypedExpr {
            kind: TypedExprKind::Unary {
                op: UnaryOp::Not,
                expr: Box::new(te),
            },
            ty: ResolvedType::Bool,
        };
    }
    let ectx = EvalCtx {
        ir: &ir,
        snapshot_id: "s0",
        overlay: None,
        post_overlay: None,
        module_name: "L",
        using_schemas: &snap.using_schemas,
        control: None,
        excluded_subjects: None,
    };
    let env: BTreeMap<String, EvalVal> = BTreeMap::new();
    let mut trace = EvalTrace::default();
    let err = eval_expr(&ectx, &te, &env, &mut trace, 0)
        .expect_err("600-deep TypedExpr must be rejected cleanly by eval depth guard");
    assert!(
        err.to_string().contains("nesting depth"),
        "unexpected eval error: {err}"
    );

    // 2. 300 段の合成 ValueExpr を lower_value_expr に渡してもスタックオーバーフローせず None を返す
    let sp = Span::new(0, 0, 1);
    let mut ve = ValueExpr {
        kind: ValueExprKind::None,
        span: sp,
    };
    for _ in 0..300 {
        ve = ValueExpr {
            kind: ValueExprKind::Some(Box::new(ve)),
            span: sp,
        };
    }
    assert!(lower_value_expr(&ve).is_none());
}
