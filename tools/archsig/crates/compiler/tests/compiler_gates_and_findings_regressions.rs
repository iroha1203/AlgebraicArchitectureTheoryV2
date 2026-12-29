//! FindingCode 網羅・Overlay 7状態・ガード操作記録・鮮度ゲート回帰テスト。

use crate::common;
use crate::common::TempDir;
use crate::common::compile_inline;
use archsig_common::control::Control;
use archsig_compiler::CompileCtx;
use archsig_compiler::ComposeRequest;
use archsig_compiler::DiffMode;
use archsig_compiler::DiffRequest;
use archsig_compiler::PlanObsMode;
use archsig_compiler::PlanObsRequest;
use archsig_compiler::SolveRequest;
use archsig_compiler::TriageRequest;
use archsig_compiler::VerifyMode;
use archsig_compiler::VerifyRequest;
use archsig_compiler::ViolationLimit;
use archsig_compiler::compile_and_run_compose;
use archsig_compiler::compile_and_run_diff;
use archsig_compiler::compile_and_run_plan_obs;
use archsig_compiler::compile_and_run_solve;
use archsig_compiler::compile_and_run_triage;
use archsig_compiler::compile_and_run_verify;
use archsig_compiler::compile_and_run_verify_with_jobs;
use archsig_eval::EvalCtx;
use archsig_eval::EvalTrace;
use archsig_eval::EvalVal;
use archsig_eval::SlotKey;
use archsig_eval::eval_expr;
use archsig_eval::plan_needed_observations;
use archsig_ir::CandidateEntry;
use archsig_ir::DomainFindingCode;
use archsig_ir::FindingCode;
use archsig_ir::IrValue;
use archsig_ir::NextAction;
use archsig_ir::OverlayEntry;
use archsig_ir::OverlayFieldState;
use archsig_ir::ProofScope;
use archsig_ir::ProofScopeKind;
use archsig_ir::ProvenanceRef;
use archsig_ir::RESPONSE_FORMAT;
use archsig_ir::RESPONSE_SEMANTICS;
use archsig_ir::ResponseEnvelope;
use archsig_ir::SnapshotOverlay;
use archsig_ir::SourceFreshness;
use archsig_ir::StoredHandle;
use archsig_ir::TypedExpr;
use archsig_ir::TypedExprKind;
use archsig_ir::UndeterminedCode;
use archsig_ir::Verdict;
use archsig_ir::WireJson;
use archsig_ir::WireJsonExt;
use archsig_ir::save_handle;
use archsig_ir::store::load_handle;
use archsig_ir::validate_finding_detail;
use archsig_lang::ast::archmap::ValueExpr;
use archsig_lang::ast::archmap::ValueExprKind;
use archsig_lang::ast::expr::UnaryOp;
use archsig_lang::check::schema::ResolvedType;
use archsig_lang::check::value_type::normalize_untyped_value_expr;
use archsig_lang::span::Span;
use std::collections::BTreeMap;
use std::collections::BTreeSet;
use std::fs;
use std::path::Path;
use std::path::PathBuf;

// --- merged from issue6912_regressions ---

#[test]
fn issue6912_when_unobserved_guard_and_not_applicable_separation() {
    let schema = r#"
schema Web version 1 {
  entity Endpoint "Endpoint" {
    public_api: Bool "public";
    auth: Bool "auth";
    logging: Bool "logging";
  }
}
"#;
    let law = r#"
law Rules using Web {
  invariant required check_auth(e: Endpoint) when e.public_api {
    e.auth
  }
}
"#;

    // 1. Standalone unobserved guard (`public_api` missing, `auth = true`) -> Undetermined
    let map_unobs_guard = r#"
archmap Api using Web {
  origin sa observed via static_analysis @ "routes.rs:10-15";
  snapshot v1 by sa {
    subject pay: Endpoint { auth = true; }
  }
}
"#;
    let ir1 = compile_inline(schema, law, map_unobs_guard);
    let tmp1 = TempDir::new("when_unobs");
    let _ctx1_ctl = Control::unlimited();
    let ctx1 = common::test_ctx_with_state(&ir1, Some(&tmp1.path), &_ctx1_ctl);
    let (env1, _) = compile_and_run_verify(
        &ctx1,
        &VerifyRequest {
            snapshot: Some("v1".to_owned()),
            ..VerifyRequest::default()
        },
    )
    .unwrap();
    assert_eq!(env1.verdict, Verdict::Undetermined, "{env1:?}");
    assert!(
        env1.missing_slots
            .iter()
            .any(|m| m.subject == "pay" && m.field == "public_api"),
        "expected pay.public_api in missing_slots: {:?}",
        env1.missing_slots
    );

    // 2. Standalone `public_api = false` -> Established with status `not_applicable`, 0 checked
    let map_not_app = r#"
archmap Api using Web {
  origin sa observed via static_analysis @ "routes.rs:10-15";
  snapshot v1 by sa {
    subject internal: Endpoint { public_api = false; auth = false; }
  }
}
"#;
    let ir2 = compile_inline(schema, law, map_not_app);
    let _ctx2_ctl = Control::unlimited();
    let ctx2 = common::test_ctx_with_state(&ir2, Some(&tmp1.path), &_ctx2_ctl);
    let (env2, ev2) = compile_and_run_verify(
        &ctx2,
        &VerifyRequest {
            snapshot: Some("v1".to_owned()),
            ..VerifyRequest::default()
        },
    )
    .unwrap();
    assert_eq!(env2.verdict, Verdict::Established, "{env2:?}");
    let ge2 = ev2.certificates["ground_eval"].as_obj("ge").unwrap();
    assert_eq!(ge2["checked_tuples"].as_u64("checked").unwrap(), 0);
    assert_eq!(ge2["not_applicable_tuples"].as_u64("na").unwrap(), 1);
    let invs2 = ge2["invariants"].as_arr("invs").unwrap();
    assert_eq!(
        invs2[0].as_obj("inv").unwrap()["status"]
            .as_str("st")
            .unwrap(),
        "not_applicable"
    );

    // 3. Mixed (`internal`: public_api=false, `pay`: public_api=true, auth=true) -> checked=1, not_applicable=1
    let map_mixed = r#"
archmap Api using Web {
  origin sa observed via static_analysis @ "routes.rs:10-15";
  snapshot v1 by sa {
    subject internal: Endpoint { public_api = false; auth = false; }
    subject pay: Endpoint { public_api = true; auth = true; }
  }
}
"#;
    let ir3 = compile_inline(schema, law, map_mixed);
    let _ctx3_ctl = Control::unlimited();
    let ctx3 = common::test_ctx_with_state(&ir3, Some(&tmp1.path), &_ctx3_ctl);
    let (env3, ev3) = compile_and_run_verify(
        &ctx3,
        &VerifyRequest {
            snapshot: Some("v1".to_owned()),
            ..VerifyRequest::default()
        },
    )
    .unwrap();
    assert_eq!(env3.verdict, Verdict::Established, "{env3:?}");
    let ge3 = ev3.certificates["ground_eval"].as_obj("ge").unwrap();
    assert_eq!(ge3["checked_tuples"].as_u64("checked").unwrap(), 1);
    assert_eq!(ge3["not_applicable_tuples"].as_u64("na").unwrap(), 1);
}

#[test]
fn issue6912_partial_refuted_locations_point_to_refuted_subject() {
    let schema = r#"
schema S version 1 {
  entity Node "Node" {
    a: Bool "a";
    b: Bool "b";
    c: Bool "c";
  }
}
"#;
    let law = r#"
law L using S {
  invariant required ok(n: Node) {
    ((not n.b) or (n.a and not n.a)) and (n.b or n.c)
  }
}
"#;
    let map = r#"
archmap M using S {
  origin o_miss observed via static_analysis @ "src/missing_node.rs:10-12";
  origin o_bad observed via static_analysis @ "src/bad_node.rs:42-48";
  snapshot v1 by o_miss {
    subject n_miss: Node { a = true; b = false; }
    subject n_bad: Node by o_bad { b = true; c = true; }
  }
}
"#;
    let ir = compile_inline(schema, law, map);
    let tmp = TempDir::new("partial_locs");
    let _ctx_ctl = Control::unlimited();
    let ctx = common::test_ctx_with_state(&ir, Some(&tmp.path), &_ctx_ctl);
    let (env, _) = compile_and_run_verify(
        &ctx,
        &VerifyRequest {
            snapshot: Some("v1".to_owned()),
            ..VerifyRequest::default()
        },
    )
    .unwrap();
    assert_eq!(env.verdict, Verdict::Refuted, "{env:?}");
    assert!(
        env.proof_scope
            .as_ref()
            .is_some_and(|ps| ps.backends_used.contains(&archsig_ir::BackendKind::Partial)),
        "expected BackendKind::Partial in proof_scope, got {:?}",
        env.proof_scope
    );
    assert!(!env.findings.is_empty());
    assert_eq!(
        env.findings[0].code, "partial_refuted",
        "{:?}",
        env.findings
    );
    let locs = &env.findings[0].locations;
    assert!(
        locs.iter()
            .any(|l| l.path == "src/bad_node.rs" && l.line_start == 42),
        "expected refuted subject location src/bad_node.rs:42, got {locs:?}"
    );
    assert!(
        locs.iter().all(|l| l.path != "src/missing_node.rs"),
        "unexpected unrelated missing-slot location in {locs:?}"
    );
}

#[test]
fn issue6912_next_actions_real_handle_plan_obs_narrowing_limit_and_observe_cost() {
    let schema = r#"
schema Web version 1 {
  entity Endpoint "Endpoint" {
    public_api: Bool "public";
    auth: Bool "auth";
    logging: Bool "logging";
  }
}
"#;
    let law = r#"
law Rules using Web {
  invariant required check_auth(e: Endpoint) when e.public_api {
    e.auth
  }
  change protect(e: Endpoint) {
    allow e.auth = true;
    observe_cost e.auth = 2;
    observe_cost e.logging = 10;
  }
  change protect_log(e: Endpoint) {
    allow e.logging = true;
  }
}
"#;
    let map = r#"
archmap Api using Web {
  origin sa observed via static_analysis @ "routes.rs:10-15";
  snapshot v1 by sa {
    subject pay: Endpoint { public_api = true; }
  }
}
"#;
    let ir = compile_inline(schema, law, map);
    let tmp = TempDir::new("next_actions");
    let ctx = CompileCtx {
        ir: &ir,
        state_dir: Some(&tmp.path),
        control: &Control::unlimited(),
        no_cache: false,
        no_fsync: false,
        source_freshness: SourceFreshness::Fresh,
    };

    // 1. verify undetermined -> next_actions has real `archsig plan-obs --from h_ver_...`
    let (v_env, _) = compile_and_run_verify(
        &ctx,
        &VerifyRequest {
            snapshot: Some("v1".to_owned()),
            ..VerifyRequest::default()
        },
    )
    .unwrap();
    assert_eq!(v_env.verdict, Verdict::Undetermined);
    let v_handle = v_env.handle.as_ref().unwrap();
    let expected_cmd = format!("archsig plan-obs --from {v_handle}");
    assert!(
        v_env.next_actions.iter().any(|a| matches!(
            a,
            NextAction::RunCommand { command, .. } if command == &expected_cmd
        )),
        "expected `{expected_cmd}` in {:?}",
        v_env.next_actions
    );

    // 2. Follow `plan-obs --from <v_handle>` -> only pay.auth is requested (pay.logging excluded)
    let (po_env, _) = compile_and_run_plan_obs(
        &ctx,
        &PlanObsRequest {
            mode: PlanObsMode::FromHandle,
            from_handle: Some(v_handle.clone()),
            ..PlanObsRequest::default()
        },
    )
    .unwrap();
    assert_eq!(po_env.verdict, Verdict::Established);
    assert_eq!(po_env.missing_slots.len(), 1, "{:?}", po_env.missing_slots);
    assert_eq!(po_env.missing_slots[0].field, "auth");

    // 3. solve undetermined -> next_actions has real `archsig plan-obs --from h_sol_...`
    let (s_env, _) = compile_and_run_solve(
        &ctx,
        &SolveRequest {
            change: "Rules.protect_log".to_owned(),
            snapshot: Some("v1".to_owned()),
            ..SolveRequest::default()
        },
    )
    .unwrap();
    assert_eq!(s_env.verdict, Verdict::Undetermined);
    let s_handle = s_env.handle.as_ref().unwrap();
    let s_expected = format!("archsig plan-obs --from {s_handle}");
    assert!(
        s_env.next_actions.iter().any(|a| matches!(
            a,
            NextAction::RunCommand { command, .. } if command == &s_expected
        )),
        "expected `{s_expected}` in {:?}",
        s_env.next_actions
    );

    // 4. observe_cost per-field matching + targets filtering in plan_needed_observations
    let all_missing: BTreeSet<SlotKey> = [
        SlotKey::new("v1", "pay", "auth"),
        SlotKey::new("v1", "pay", "logging"),
    ]
    .into_iter()
    .collect();
    let obs_all = plan_needed_observations(&ir, Some("v1"), &all_missing, &[], None).unwrap();
    assert_eq!(obs_all.missing_slots.len(), 2);
    assert_eq!(obs_all.missing_slots[0].field, "auth");
    assert_eq!(
        obs_all.missing_slots[0].observe_cost.to_display_string(),
        "2"
    );
    assert_eq!(obs_all.missing_slots[1].field, "logging");
    assert_eq!(
        obs_all.missing_slots[1].observe_cost.to_display_string(),
        "10"
    );

    let obs_filtered = plan_needed_observations(
        &ir,
        Some("v1"),
        &all_missing,
        &["Rules.check_auth".to_owned()],
        None,
    )
    .unwrap();
    assert_eq!(obs_filtered.missing_slots.len(), 1);
    assert_eq!(obs_filtered.missing_slots[0].field, "auth");

    // 5. verify exceeding max_enum_points -> AdjustLimit in next_actions (never fooled by `rule100` digits)
    let lim_schema = r#"
schema LimS version 1 {
  entity E "E" {
    x: Bool "x";
    y: Bool "y";
  }
}
"#;
    let lim_law = r#"
law LimL using LimS {
  invariant required rule100(a: E, b: E) { a.x == b.x }
}
"#;
    let lim_map = r#"
archmap LimM using LimS {
  origin o observed via static_analysis @ "a.rs:1";
  snapshot v1 by o {
    subject e1: E { x = true; }
    subject e2: E { x = true; }
    subject e3: E { x = true; }
  }
}
"#;
    let mut lim_ir = compile_inline(lim_schema, lim_law, lim_map);
    lim_ir.limits.max_enum_points = 4; // 3 * 3 = 9 > 4
    let _lim_ctx_ctl = Control::unlimited();
    let lim_ctx = common::test_ctx_with_state(&lim_ir, Some(&tmp.path), &_lim_ctx_ctl);
    let (lim_env, _) = compile_and_run_verify(
        &lim_ctx,
        &VerifyRequest {
            snapshot: Some("v1".to_owned()),
            ..VerifyRequest::default()
        },
    )
    .unwrap();
    assert_eq!(lim_env.verdict, Verdict::Undetermined);
    assert_eq!(
        lim_env.findings[0].code,
        UndeterminedCode::ResourceLimitExceeded.as_str()
    );
    assert!(
        lim_env.next_actions.iter().any(|a| matches!(
            a,
            NextAction::AdjustLimit {
                limit_name,
                current: 4,
                observed: 9,
                ..
            } if limit_name == "max_enum_points"
        )),
        "expected AdjustLimit(max_enum_points, 4, 9) in {:?}",
        lim_env.next_actions
    );

    // 6. verify with missing slot + ResourceLimitExceeded -> verify_partial preserves AdjustLimit
    let mixed_law = r#"
law LimL using LimS {
  invariant required need_obs(e: E) { e.y }
  invariant required rule100(a: E, b: E) { a.x == b.x }
}
"#;
    let mut mixed_ir = compile_inline(lim_schema, mixed_law, lim_map);
    mixed_ir.limits.max_enum_points = 4;
    let _mixed_ctx_ctl = Control::unlimited();
    let mixed_ctx = common::test_ctx_with_state(&mixed_ir, Some(&tmp.path), &_mixed_ctx_ctl);
    let (mixed_env, _) = compile_and_run_verify(
        &mixed_ctx,
        &VerifyRequest {
            snapshot: Some("v1".to_owned()),
            ..VerifyRequest::default()
        },
    )
    .unwrap();
    assert_eq!(mixed_env.verdict, Verdict::Undetermined);
    assert!(
        mixed_env.next_actions.iter().any(|a| matches!(
            a,
            NextAction::AdjustLimit {
                limit_name,
                current: 4,
                observed: 9,
                ..
            } if limit_name == "max_enum_points"
        )),
        "expected verify_partial to preserve AdjustLimit(max_enum_points, 4, 9) in {:?}",
        mixed_env.next_actions
    );
}

#[test]
fn issue6912_cache_freshness_updates_envelope_and_store_and_recovers_missing_evidence_all_6() {
    let schema = r#"
schema S version 1 {
  entity Acct "acct" {
    bal: Q "bal";
    mode: Bool "mode";
  }
}
"#;
    let law = r#"
law R using S {
  expose pub(a: Acct) { reads a.bal; }
  invariant required ok(a: Acct) { a.bal >= 0 and a.mode }
  change adj(a: Acct, d: Q) { allow a.bal = a.bal + d; }
}
"#;
    let map = r#"
archmap M using S {
  origin o0 observed via static_analysis @ "a.rs:1";
  origin o_cand proposed via llm_candidate note "cand";
  snapshot v1 by o0 {
    subject a1: Acct { bal = 5; mode = true; }
    candidate a1.bal = 10 by o_cand;
  }
  snapshot v2 extends v1 by o0 {
    update a1 { bal = 6; }
  }
}
"#;
    let ir = compile_inline(schema, law, map);
    let tmp = TempDir::new("cache_6");

    // 1. Fresh -> Stale cache hit updates stdout AND .archsig/store/<handle>.json without recomputing
    let ctx_fresh = CompileCtx {
        ir: &ir,
        state_dir: Some(&tmp.path),
        control: &Control::unlimited(),
        no_cache: false,
        no_fsync: false,
        source_freshness: SourceFreshness::Fresh,
    };
    let (v_fresh, _) = compile_and_run_verify(
        &ctx_fresh,
        &VerifyRequest {
            snapshot: Some("v1".to_owned()),
            ..VerifyRequest::default()
        },
    )
    .unwrap();
    let vh = v_fresh.handle.clone().unwrap();
    assert_eq!(
        v_fresh.proof_scope.as_ref().unwrap().source_freshness,
        SourceFreshness::Fresh
    );
    let cache_files_before: Vec<_> = fs::read_dir(tmp.path.join("cache")).unwrap().collect();

    let ctx_stale = CompileCtx {
        ir: &ir,
        state_dir: Some(&tmp.path),
        control: &Control::unlimited(),
        no_cache: false,
        no_fsync: false,
        source_freshness: SourceFreshness::Stale,
    };
    let (v_stale, _) = compile_and_run_verify(
        &ctx_stale,
        &VerifyRequest {
            snapshot: Some("v1".to_owned()),
            ..VerifyRequest::default()
        },
    )
    .unwrap();
    assert_eq!(
        v_stale.proof_scope.as_ref().unwrap().source_freshness,
        SourceFreshness::Stale
    );
    let cache_files_after: Vec<_> = fs::read_dir(tmp.path.join("cache")).unwrap().collect();
    assert_eq!(
        cache_files_before.len(),
        cache_files_after.len(),
        "Fresh -> Stale must reuse the single cache entry without adding another key"
    );
    let stored_after = load_handle(&tmp.path, &vh).unwrap();
    assert_eq!(
        stored_after.envelope.proof_scope.unwrap().source_freshness,
        SourceFreshness::Stale
    );

    // 2. Across all 6 compute commands: corrupt or delete evidence/store on cache hit -> recompute & resave
    type CmdRunner = Box<dyn Fn(&CompileCtx<'_>) -> archsig_ir::ResponseEnvelope>;
    let runs: Vec<(&str, CmdRunner)> = vec![
        (
            "verify",
            Box::new(|c| {
                compile_and_run_verify(
                    c,
                    &VerifyRequest {
                        snapshot: Some("v1".to_owned()),
                        ..VerifyRequest::default()
                    },
                )
                .unwrap()
                .0
            }),
        ),
        (
            "solve",
            Box::new(|c| {
                compile_and_run_solve(
                    c,
                    &SolveRequest {
                        change: "R.adj".to_owned(),
                        snapshot: Some("v1".to_owned()),
                        ..SolveRequest::default()
                    },
                )
                .unwrap()
                .0
            }),
        ),
        (
            "compose",
            Box::new(|c| {
                compile_and_run_compose(
                    c,
                    &ComposeRequest::Visibility {
                        exposes: vec!["R.pub".to_owned()],
                        snapshots: vec!["v1".to_owned()],
                        change: Some("R.adj".to_owned()),
                    },
                )
                .unwrap()
                .0
            }),
        ),
        (
            "triage",
            Box::new(|c| {
                compile_and_run_triage(
                    c,
                    &TriageRequest {
                        snapshot: Some("v1".to_owned()),
                        ..TriageRequest::default()
                    },
                )
                .unwrap()
                .0
            }),
        ),
        (
            "plan-obs",
            Box::new(|c| {
                compile_and_run_plan_obs(
                    c,
                    &PlanObsRequest {
                        mode: PlanObsMode::Needed,
                        snapshot: Some("v1".to_owned()),
                        ..PlanObsRequest::default()
                    },
                )
                .unwrap()
                .0
            }),
        ),
        (
            "diff",
            Box::new(|c| {
                compile_and_run_diff(
                    c,
                    &DiffRequest {
                        mode: DiffMode::Snapshots,
                        base_snapshot: Some("v1".to_owned()),
                        target_snapshot: Some("v2".to_owned()),
                        ..DiffRequest::default()
                    },
                )
                .unwrap()
                .0
            }),
        ),
    ];

    for (name, run_fn) in runs {
        let first = run_fn(&ctx_fresh);
        let h = first.handle.clone().unwrap();
        let ev_path = tmp.path.join("evidence").join(format!("{h}.json"));
        let st_path = tmp.path.join("store").join(format!("{h}.json"));
        assert!(ev_path.exists(), "{name}: missing evidence");
        assert!(st_path.exists(), "{name}: missing store");

        // Delete evidence -> must recompute cleanly and restore non-empty evidence
        fs::remove_file(&ev_path).unwrap();
        let recovered_del = run_fn(&ctx_fresh);
        assert_eq!(recovered_del.handle.as_deref(), Some(h.as_str()));
        assert!(
            ev_path.exists(),
            "{name}: evidence not recreated after delete"
        );

        // Corrupt evidence + store -> must recompute cleanly and restore valid JSON
        fs::write(&ev_path, "{broken").unwrap();
        fs::write(&st_path, "{broken").unwrap();
        let recovered_corrupt = run_fn(&ctx_fresh);
        assert_eq!(recovered_corrupt.handle.as_deref(), Some(h.as_str()));
        assert!(
            archsig_ir::store::load_evidence(&tmp.path, &h).is_ok(),
            "{name}: corrupt evidence not healed"
        );
        assert!(
            load_handle(&tmp.path, &h).is_ok(),
            "{name}: corrupt store not healed"
        );
    }
}

// --- merged from issue7005_wave3_p3_p10 ---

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
    let ctx = common::test_ctx(&ir, &ctrl);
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

    // 2. 300 段の合成 ValueExpr を normalize_untyped_value_expr に渡してもスタックオーバーフローせず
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
    let err = normalize_untyped_value_expr(&ve, &[], &BTreeMap::new(), &[])
        .expect_err("300-deep ValueExpr must return explicit nesting_depth_exceeded error");
    assert!(
        err.to_string().contains("nesting_depth_exceeded"),
        "unexpected lang error: {err}"
    );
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
    let req = ComposeRequest::Merge {
        handles: vec![h1, h2, h3],
        exposes: Vec::new(),
        correspondences: Vec::new(),
        snapshots: vec!["s0".to_owned()],
        change: Some("M3Law.amb".to_owned()),
        law_module: None,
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

// --- merged from issue7005_wave4_p4_p5_p14 ---

fn walk_rs_files(dir: &Path, out: &mut Vec<PathBuf>) {
    let Ok(entries) = std::fs::read_dir(dir) else {
        return;
    };
    for entry in entries.flatten() {
        let p = entry.path();
        if p.is_dir() {
            walk_rs_files(&p, out);
        } else if p.extension().and_then(|e| e.to_str()) == Some("rs") {
            out.push(p);
        }
    }
}

#[test]
fn p5_all_workspace_finding_code_emissions_are_registered_and_non_dynamic() {
    let manifest_dir = Path::new(env!("CARGO_MANIFEST_DIR"));
    let crates_dir = manifest_dir.parent().expect("crates dir");

    let mut rs_files = Vec::new();
    for entry in std::fs::read_dir(crates_dir).expect("read crates dir") {
        let p = entry.expect("entry").path();
        let src_dir = p.join("src");
        if src_dir.is_dir() {
            walk_rs_files(&src_dir, &mut rs_files);
        }
    }
    rs_files.sort();
    assert!(!rs_files.is_empty());

    let mut checked_literals = 0usize;
    let mut checked_typed = 0usize;
    for path in &rs_files {
        let content = std::fs::read_to_string(path).expect("read rs");
        let lines: Vec<&str> = content.lines().collect();
        let mut idx = 0usize;
        while idx < lines.len() {
            let trimmed = lines[idx].trim();
            if trimmed.starts_with("//") {
                idx += 1;
                continue;
            }
            // 直近 12 行以内に `Finding {` がある場合のみ `code:` を検査
            let lo = idx.saturating_sub(12);
            let in_finding = lines[lo..=idx].iter().any(|l| {
                let lt = l.trim();
                !lt.starts_with("//") && lt.contains("Finding {")
            });
            if !in_finding || !trimmed.starts_with("code:") {
                idx += 1;
                continue;
            }
            // 改行折返しを含めてカンマ `,` まで式を結合する
            let mut expr = trimmed.trim_start_matches("code:").trim().to_owned();
            let mut cur = idx;
            while !expr.contains(',') && cur + 1 < lines.len() {
                cur += 1;
                let cont = lines[cur].trim();
                if !cont.starts_with("//") {
                    if !expr.is_empty() {
                        expr.push(' ');
                    }
                    expr.push_str(cont);
                }
            }
            let expr_clean = expr.split(',').next().unwrap_or("").trim();
            assert!(
                !expr_clean.is_empty(),
                "empty Finding.code expression at {}:{}",
                path.display(),
                idx + 1
            );
            assert!(
                !expr_clean.contains("format!("),
                "dynamic format! Finding.code forbidden at {}:{}: {expr_clean}",
                path.display(),
                idx + 1
            );
            if let Some(after_quote) = expr_clean.strip_prefix('"')
                && let Some((lit, _)) = after_quote.split_once('"')
            {
                assert!(
                    FindingCode::parse(lit).is_some(),
                    "unregistered Finding.code `{lit}` at {}:{}",
                    path.display(),
                    idx + 1
                );
                checked_literals += 1;
            } else {
                // 非リテラル経路は型付き enum（`FindingCode` / `.as_str()` / `SilenceReason::code()`）のみ許可（fail-closed）
                let is_typed = expr_clean.contains(".as_str()")
                    || expr_clean.contains("reason.code()")
                    || expr_clean.contains("DomainFindingCode::")
                    || expr_clean.contains("UndeterminedCode::")
                    || expr_clean.contains("FindingCode::Domain(")
                    || expr_clean.contains("FindingCode::Undetermined(");
                assert!(
                    is_typed,
                    "untyped non-literal Finding.code `{expr_clean}` at {}:{}",
                    path.display(),
                    idx + 1
                );
                checked_typed += 1;
            }
            idx = cur + 1;
        }
    }
    assert!(
        checked_literals + checked_typed >= 100,
        "expected static workspace scan to verify >= 100 Finding.code emissions, got {} literals + {} typed",
        checked_literals,
        checked_typed
    );
}

#[test]
fn p4_visibility_emits_false_match_counterexample_finding_passing_validator() {
    // 2 パッチ（ModA.pub, ModB.pub）が共有座標 x を観測せず、各自の局所値（a=1, b=1）では
    // 共有座標 x の食い違いを検出できない偽一致反例を構成する。
    let schema = r#"
schema FmSch version 1 {
  entity Pair "pair" {
    x: Fp(2) "x";
    a: Fp(2) "a";
    b: Fp(2) "b";
  }
}
"#;
    let law = r#"
law FmLaw using FmSch {
  invariant required eq_a(p: Pair) { p.a == p.x }
  invariant required eq_b(p: Pair) { p.b == p.x }
  expose pub_a(p: Pair) {
    reads p.a;
    optional_reads p.x cost 1;
  }
  expose pub_b(p: Pair) {
    reads p.b;
    optional_reads p.x cost 1;
  }
  change ch(p: Pair, d_x: Fp(2), d_a: Fp(2), d_b: Fp(2)) {
    allow p.x = d_x;
    allow p.a = d_a;
    allow p.b = d_b;
  }
}
"#;
    let map = r#"
archmap FmMap using FmSch {
  origin o1 observed via static_analysis @ "fm.rs:1";
  snapshot s0 by o1 {
    subject p1: Pair { x = 0 mod 2; a = 0 mod 2; b = 0 mod 2; }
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
        no_fsync: true,
        source_freshness: SourceFreshness::Fresh,
    };
    let req = ComposeRequest::Visibility {
        exposes: vec!["FmLaw.pub_a".to_owned(), "FmLaw.pub_b".to_owned()],
        snapshots: vec!["s0".to_owned()],
        change: Some("FmLaw.ch".to_owned()),
    };
    let (env, _ev) = compile_and_run_compose(&ctx, &req).unwrap();
    assert!(env.validate(true).is_ok());
    let fm = env
        .findings
        .iter()
        .find(|f| f.code == DomainFindingCode::FalseMatchCounterexample.as_str())
        .expect("expected false_match_counterexample finding from compose --visibility");
    validate_finding_detail(fm).unwrap();
    let obj = fm.detail.as_obj("fm.detail").unwrap();
    assert_eq!(obj.get("verified"), Some(&WireJson::Bool(true)));
}

fn build_n_violating_ir(n: usize) -> archsig_ir::UnifiedIr {
    let schema = r#"
schema MultiSch version 1 {
  entity Item "item" {
    v: Z "v";
  }
}
"#;
    let law = r#"
law MultiLaw using MultiSch {
  invariant required positive(it: Item) { it.v > 0 }
}
"#;
    let mut map = String::from(
        "archmap MultiMap using MultiSch {\n  origin o1 observed via static_analysis @ \"items.rs:1\";\n  snapshot s0 by o1 {\n",
    );
    for i in 0..n {
        map.push_str(&format!("    subject item_{i:03}: Item {{ v = -1; }}\n"));
    }
    map.push_str("    subject ok_item: Item { v = 10; }\n  }\n}\n");
    compile_inline(schema, law, &map)
}

#[test]
fn p14_verify_enumerates_50_by_default_supports_max_all_and_parallel_determinism() {
    // 1. 70 件違反: 既定 50 件 / `--max-violations 5` / `--all-violations`
    let ir70 = build_n_violating_ir(70);
    let ctrl = Control::unlimited();
    let ctx70 = CompileCtx {
        ir: &ir70,
        state_dir: None,
        control: &ctrl,
        no_cache: true,
        no_fsync: true,
        source_freshness: SourceFreshness::Fresh,
    };

    let (env_def, ev_def) = compile_and_run_verify_with_jobs(
        &ctx70,
        &VerifyRequest {
            snapshot: Some("s0".to_owned()),
            ..VerifyRequest::default()
        },
        1,
    )
    .unwrap();
    assert_eq!(env_def.verdict, Verdict::Refuted);
    assert_eq!(env_def.findings.len(), 50);
    assert!(env_def.summary.contains("50 of 70"));
    assert!(env_def.summary.contains("truncated"));
    let vv = ev_def
        .certificates
        .get("verify_violations")
        .expect("verify_violations cert")
        .as_obj("vv")
        .unwrap();
    assert_eq!(vv.get("reported_violations"), Some(&WireJson::Nat(50)));
    assert_eq!(vv.get("total_violations"), Some(&WireJson::Nat(70)));
    assert_eq!(vv.get("truncated"), Some(&WireJson::Bool(true)));
    assert_eq!(
        vv.get("max_violations_per_invariant"),
        Some(&WireJson::Nat(50))
    );
    for (idx, f) in env_def.findings.iter().enumerate() {
        validate_finding_detail(f).unwrap();
        let d = f.detail.as_obj("d").unwrap();
        assert_eq!(d.get("violation_index"), Some(&WireJson::Nat(idx as u64)));
        assert_eq!(d.get("total_violations"), Some(&WireJson::Nat(70)));
        assert_eq!(d.get("truncated"), Some(&WireJson::Bool(true)));
    }

    let (env_5, ev_5) = compile_and_run_verify_with_jobs(
        &ctx70,
        &VerifyRequest {
            snapshot: Some("s0".to_owned()),
            mode: VerifyMode::Invariants {
                violation_limit: Some(ViolationLimit::UpTo(5)),
            },
            ..VerifyRequest::default()
        },
        1,
    )
    .unwrap();
    assert_eq!(env_5.verdict, Verdict::Refuted);
    assert_eq!(env_5.findings.len(), 5);
    assert!(env_5.summary.contains("5 of 70"));
    let vv5 = ev_5.certificates["verify_violations"]
        .as_obj("vv5")
        .unwrap();
    assert_eq!(vv5.get("reported_violations"), Some(&WireJson::Nat(5)));
    assert_eq!(vv5.get("total_violations"), Some(&WireJson::Nat(70)));
    assert_eq!(vv5.get("truncated"), Some(&WireJson::Bool(true)));

    let (env_all, ev_all) = compile_and_run_verify_with_jobs(
        &ctx70,
        &VerifyRequest {
            snapshot: Some("s0".to_owned()),
            mode: VerifyMode::Invariants {
                violation_limit: Some(ViolationLimit::All),
            },
            ..VerifyRequest::default()
        },
        1,
    )
    .unwrap();
    assert_eq!(env_all.verdict, Verdict::Refuted);
    assert_eq!(env_all.findings.len(), 70);
    assert!(!env_all.summary.contains("truncated"));
    let vv_all = ev_all.certificates["verify_violations"]
        .as_obj("vv_all")
        .unwrap();
    assert_eq!(vv_all.get("reported_violations"), Some(&WireJson::Nat(70)));
    assert_eq!(vv_all.get("total_violations"), Some(&WireJson::Nat(70)));
    assert_eq!(vv_all.get("truncated"), Some(&WireJson::Bool(false)));
    assert_eq!(
        vv_all.get("max_violations_per_invariant"),
        Some(&WireJson::Null)
    );

    // 2. 300 件違反（並列閾値 256 超、`max_enum_points=1024`）で `--jobs 1` と `--jobs 4` がバイト完全一致すること
    let mut ir300 = build_n_violating_ir(300);
    ir300.limits.max_enum_points = 1024;
    let ctx300 = CompileCtx {
        ir: &ir300,
        state_dir: None,
        control: &ctrl,
        no_cache: true,
        no_fsync: true,
        source_freshness: SourceFreshness::Fresh,
    };
    for all_flag in [false, true] {
        let req = VerifyRequest {
            snapshot: Some("s0".to_owned()),
            mode: VerifyMode::Invariants {
                violation_limit: all_flag.then_some(archsig_compiler::ViolationLimit::All),
            },
            ..VerifyRequest::default()
        };
        let (e1, ev1) = compile_and_run_verify_with_jobs(&ctx300, &req, 1).unwrap();
        let (e4, ev4) = compile_and_run_verify_with_jobs(&ctx300, &req, 4).unwrap();
        let expected_len = if all_flag { 300 } else { 50 };
        assert_eq!(e1.findings.len(), expected_len);
        assert_eq!(
            e1.to_wire_json().to_canonical_json_line(),
            e4.to_wire_json().to_canonical_json_line(),
            "jobs=1 vs jobs=4 envelope diverged (all_violations={all_flag})"
        );
        assert_eq!(
            ev1.to_wire_json().to_canonical_json_line(),
            ev4.to_wire_json().to_canonical_json_line(),
            "jobs=1 vs jobs=4 evidence diverged (all_violations={all_flag})"
        );
    }

    // 3. 重複 `--target`（短縮名＋完全修飾名を含む）でも 1 回のみ評価され、件数・打ち切りが矛盾しないこと
    for jobs in [1usize, 4] {
        let (env_dup, ev_dup) = compile_and_run_verify_with_jobs(
            &ctx70,
            &VerifyRequest {
                snapshot: Some("s0".to_owned()),
                targets: vec![
                    "positive".to_owned(),
                    "MultiLaw.positive".to_owned(),
                    "MultiLaw.positive".to_owned(),
                ],
                ..VerifyRequest::default()
            },
            jobs,
        )
        .unwrap();
        assert_eq!(env_dup.findings.len(), 50);
        assert!(env_dup.summary.contains("50 of 70"));
        let vv_dup = ev_dup.certificates["verify_violations"]
            .as_obj("vv_dup")
            .unwrap();
        assert_eq!(vv_dup.get("reported_violations"), Some(&WireJson::Nat(50)));
        assert_eq!(vv_dup.get("total_violations"), Some(&WireJson::Nat(70)));
        assert_eq!(vv_dup.get("truncated"), Some(&WireJson::Bool(true)));
    }

    // 4. 不正値（`max_violations = 0`）は usage (exit 64) で拒否
    //    （`--max-violations` と `--all-violations` の同時指定は `ViolationLimit` により型レベルで表現不能、CLI 側は `issue7005_wave4_cli` で検証）
    assert!(
        compile_and_run_verify_with_jobs(
            &ctx70,
            &VerifyRequest {
                snapshot: Some("s0".to_owned()),
                mode: VerifyMode::Invariants {
                    violation_limit: Some(ViolationLimit::UpTo(0))
                },
                ..VerifyRequest::default()
            },
            1,
        )
        .is_err()
    );
}
