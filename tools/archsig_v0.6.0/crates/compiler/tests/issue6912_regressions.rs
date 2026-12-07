//! Issue #6912 検証健全性・キャッシュ・`next_actions`・部分評価位置・`observe_cost` 回帰テスト群。

mod common;

use archsig_common::control::Control;
use archsig_compiler::shigure_bridge::CompileCtx;
use archsig_compiler::{
    ComposeMode, ComposeRequest, DiffMode, DiffRequest, PlanObsMode, PlanObsRequest, SolveRequest,
    TriageRequest, VerifyRequest, compile_and_run_compose, compile_and_run_diff,
    compile_and_run_plan_obs, compile_and_run_solve, compile_and_run_triage,
    compile_and_run_verify,
};
use archsig_eval::{SlotKey, plan_needed_observations};
use archsig_ir::store::load_handle;
use archsig_ir::{NextAction, SourceFreshness, UndeterminedCode, Verdict};
use common::compile_inline;
use std::collections::BTreeSet;
use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

static NEXT_TMP: AtomicU64 = AtomicU64::new(1);

struct TempDir {
    path: PathBuf,
}

impl TempDir {
    fn new(tag: &str) -> Self {
        let seq = NEXT_TMP.fetch_add(1, Ordering::Relaxed);
        let path = std::env::temp_dir().join(format!(
            "archsig_comp_6912_{tag}_{}_{}",
            std::process::id(),
            seq
        ));
        fs::create_dir_all(&path).unwrap();
        Self { path }
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.path);
    }
}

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
    let ctx1 = CompileCtx {
        ir: &ir1,
        state_dir: Some(&tmp1.path),
        control: &Control::unlimited(),
        no_cache: true,
        no_fsync: false,
        source_freshness: SourceFreshness::Fresh,
    };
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
    let ctx2 = CompileCtx {
        ir: &ir2,
        state_dir: Some(&tmp1.path),
        control: &Control::unlimited(),
        no_cache: true,
        no_fsync: false,
        source_freshness: SourceFreshness::Fresh,
    };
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
    let ctx3 = CompileCtx {
        ir: &ir3,
        state_dir: Some(&tmp1.path),
        control: &Control::unlimited(),
        no_cache: true,
        no_fsync: false,
        source_freshness: SourceFreshness::Fresh,
    };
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
    let ctx = CompileCtx {
        ir: &ir,
        state_dir: Some(&tmp.path),
        control: &Control::unlimited(),
        no_cache: true,
        no_fsync: false,
        source_freshness: SourceFreshness::Fresh,
    };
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
    assert_eq!(env.findings[0].code, "partial_refuted", "{:?}", env.findings);
    let locs = &env.findings[0].locations;
    assert!(
        locs.iter().any(|l| l.path == "src/bad_node.rs" && l.line_start == 42),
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
        ("v1".to_owned(), "pay".to_owned(), "auth".to_owned()),
        ("v1".to_owned(), "pay".to_owned(), "logging".to_owned()),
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
    let lim_ctx = CompileCtx {
        ir: &lim_ir,
        state_dir: Some(&tmp.path),
        control: &Control::unlimited(),
        no_cache: true,
        no_fsync: false,
        source_freshness: SourceFreshness::Fresh,
    };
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
    let mixed_ctx = CompileCtx {
        ir: &mixed_ir,
        state_dir: Some(&tmp.path),
        control: &Control::unlimited(),
        no_cache: true,
        no_fsync: false,
        source_freshness: SourceFreshness::Fresh,
    };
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
    let cache_files_before: Vec<_> = fs::read_dir(tmp.path.join("cache"))
        .unwrap()
        .collect();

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
    let cache_files_after: Vec<_> = fs::read_dir(tmp.path.join("cache"))
        .unwrap()
        .collect();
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
                    &ComposeRequest {
                        mode: ComposeMode::Visibility,
                        exposes: vec!["R.pub".to_owned()],
                        change: Some("R.adj".to_owned()),
                        snapshots: vec!["v1".to_owned()],
                        ..ComposeRequest::default()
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
        assert!(ev_path.exists(), "{name}: evidence not recreated after delete");

        // Corrupt evidence + store -> must recompute cleanly and restore valid JSON
        fs::write(&ev_path, "{broken").unwrap();
        fs::write(&st_path, "{broken").unwrap();
        let recovered_corrupt = run_fn(&ctx_fresh);
        assert_eq!(recovered_corrupt.handle.as_deref(), Some(h.as_str()));
        assert!(archsig_ir::store::load_evidence(&tmp.path, &h).is_ok(), "{name}: corrupt evidence not healed");
        assert!(load_handle(&tmp.path, &h).is_ok(), "{name}: corrupt store not healed");
    }
}
