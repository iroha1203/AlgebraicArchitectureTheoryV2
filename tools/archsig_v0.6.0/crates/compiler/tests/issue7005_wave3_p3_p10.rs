//! Issue #7005 Wave 3 (P-3・P-10・S-3 eval/lowering) 回帰テスト:
//! - P-3: `plan-obs --from-trace --compare <LawModule>` のガード付き操作で `guarded_operations` に
//!   実際の `op.qname` 列が格納されること
//! - P-10: `SnapshotOverlay::lookup_field` が 7 状態（`OverrideKnown`, `OverrideMissing`,
//!   `BaselineKnown`, `BaselineMissing`, `SnapshotMissing`, `SubjectMissing`, `FieldMissing`）を厳密区別すること
//! - S-3: 深い合成 `TypedExpr` に対する `eval_expr` および深い `ValueExpr` の `lower_value_expr` が
//!   スタックオーバーフローせず安全に終了すること

use crate::common;

use archsig_common::control::Control;
use archsig_compiler::{
    CompileCtx, ComposeMode, ComposeRequest, PlanObsMode, PlanObsRequest, compile_and_run_compose,
    compile_and_run_plan_obs,
};
use archsig_eval::{EvalCtx, EvalTrace, EvalVal, eval_expr};
use archsig_ir::{
    CandidateEntry, IrValue, OverlayEntry, OverlayFieldState, ProofScope, ProofScopeKind,
    ProvenanceRef, RESPONSE_FORMAT, RESPONSE_SEMANTICS, ResponseEnvelope, SnapshotOverlay,
    SourceFreshness, StoredHandle, TypedExpr, TypedExprKind, UndeterminedCode, Verdict, WireJson,
    lower_value_expr, save_handle, try_lower_value_expr, validate_finding_detail,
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
  snapshot s1 by o1 {
    subject i1: Item { a = 10; b = 99; }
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

    // 上書き挿入後も snapshot_id とスナップショット/subject/field 存在確認を尊重すること（Review F2）
    assert_eq!(
        ov.lookup_field(&ir, "no_snap", "i1", "b"),
        OverlayFieldState::SnapshotMissing
    );
    assert_eq!(
        ov.lookup_field(&ir, "s1", "i1", "b"),
        OverlayFieldState::BaselineKnown(&IrValue::Int(99.into()))
    );
    assert_eq!(
        ov.lookup_field(&ir, "s1", "i1", "a"),
        OverlayFieldState::BaselineKnown(&IrValue::Int(10.into()))
    );
    assert_eq!(
        ov.lookup_field(&ir, "s0", "no_subj", "b"),
        OverlayFieldState::SubjectMissing
    );
    assert_eq!(
        ov.lookup_field(&ir, "s0", "i1", "no_field"),
        OverlayFieldState::FieldMissing
    );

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

    // 2. 300 段の合成 ValueExpr を try_lower_value_expr に渡してもスタックオーバーフローせず
    //    `Missing` (Ok(None)) ではなく明示エラー (`nesting_depth_exceeded`) を返す（Review F6）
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
    let err = try_lower_value_expr(&ve)
        .expect_err("300-deep ValueExpr must return explicit nesting_depth_exceeded error");
    assert!(
        err.to_string().contains("nesting_depth_exceeded"),
        "unexpected ir error: {err}"
    );
    assert!(lower_value_expr(&ve).is_none());
}

#[test]
fn p10_triple_lift_merge_rejects_overlay_entry_missing_as_unobserved() {
    let schema = r#"
schema M3Sch version 1 {
  entity T "t" {
    x1: Q "x1";
    x2: Q "x2";
    x3: Q "x3";
  }
}
"#;
    let law = r#"
law M3Law using M3Sch {
  invariant required sum_zero(t: T) { t.x1 + t.x2 + t.x3 == 0 }
  change amb(t: T, a: Q, b: Q, c: Q) {
    allow t.x1 = a;
    allow t.x2 = b;
    allow t.x3 = c;
  }
}
"#;
    let map = r#"
archmap M3Map using M3Sch {
  origin o1 observed via static_analysis @ "m3.rs:1";
  snapshot s0 by o1 {
    subject t1: T { x1 = 0; x2 = 0; x3 = 0; }
  }
}
"#;
    let ir = compile_inline(schema, law, map);
    let tmp = std::env::temp_dir().join(format!("archsig_i7005_w3_m3_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&tmp);
    std::fs::create_dir_all(&tmp).unwrap();

    let mk_handle = |id: &str, fld: &str, val: WireJson| {
        let sh = StoredHandle {
            handle: id.to_owned(),
            command: "solve".to_owned(),
            ir_digest: ir.ir_digest.clone(),
            envelope: ResponseEnvelope {
                format: RESPONSE_FORMAT.to_owned(),
                semantics: RESPONSE_SEMANTICS.to_owned(),
                command: "solve".to_owned(),
                verdict: Verdict::Established,
                exit_code: 0,
                interrupt_kind: None,
                handle: Some(id.to_owned()),
                summary: id.to_owned(),
                findings: Vec::new(),
                candidates: vec![CandidateEntry {
                    index: 0,
                    kind: "repair".to_owned(),
                    label: id.to_owned(),
                    cost: Some("1".to_owned()),
                    payload: WireJson::obj([
                        ("snapshot", WireJson::Str("s0".to_owned())),
                        (
                            "assignments",
                            WireJson::Arr(vec![WireJson::obj([
                                ("subject", WireJson::Str("t1".to_owned())),
                                ("field", WireJson::Str(fld.to_owned())),
                                ("value", val),
                            ])]),
                        ),
                    ]),
                }],
                missing_slots: Vec::new(),
                next_actions: Vec::new(),
                proof_scope: Some(ProofScope {
                    scope_kind: ProofScopeKind::ExactAlgebraicModel,
                    backends_used: Vec::new(),
                    source_freshness: SourceFreshness::Fresh,
                    applicability_satisfied: true,
                    bounded: false,
                    vacuously_true_empty_fiber: false,
                    reevaluation_verified: true,
                    caveat: String::new(),
                }),
                evidence_ref: Some(format!(".archsig/evidence/{id}.json")),
                issues: Vec::new(),
            },
        };
        save_handle(&tmp, &sh).unwrap();
        format!("{id}#0")
    };

    let h1 = mk_handle(
        "h_sol_aaaaaaaaaaaa",
        "x1",
        archsig_ir::encode_ir_value(&IrValue::Int(1.into())),
    );
    let h2 = mk_handle(
        "h_sol_bbbbbbbbbbbb",
        "x2",
        archsig_ir::encode_ir_value(&IrValue::Int((-1).into())),
    );
    // 3 本目のオーバーレイが x3 を明示的に欠測 (`OverlayEntry::Missing`) にする
    let h3 = mk_handle(
        "h_sol_cccccccccccc",
        "x3",
        archsig_ir::encode_opt_ir_value(None),
    );

    let ctrl = Control::unlimited();
    let ctx = CompileCtx {
        ir: &ir,
        state_dir: Some(&tmp),
        control: &ctrl,
        no_cache: true,
        no_fsync: true,
        source_freshness: SourceFreshness::Fresh,
    };
    let req = ComposeRequest {
        mode: ComposeMode::Merge,
        handles: vec![h1, h2, h3],
        change: Some("M3Law.amb".to_owned()),
        snapshots: vec!["s0".to_owned()],
        ..ComposeRequest::default()
    };
    let (env, _) = compile_and_run_compose(&ctx, &req).unwrap();
    let _ = std::fs::remove_dir_all(&tmp);

    assert_eq!(env.verdict, Verdict::Undetermined);
    assert!(
        env.findings
            .iter()
            .any(|f| f.code == UndeterminedCode::UnobservedDependency.as_str()),
        "expected unobserved_dependency finding, got {:?}",
        env.findings
    );
    assert!(
        env.missing_slots
            .iter()
            .any(|ms| ms.subject == "t1" && ms.field == "x3"),
        "expected missing_slots to cite t1.x3, got {:?}",
        env.missing_slots
    );
}
