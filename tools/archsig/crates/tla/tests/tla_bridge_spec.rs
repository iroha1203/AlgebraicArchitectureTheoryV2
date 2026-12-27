//! `archsig-tla` 双方向ブリッジ総合テスト（ユースケース 8・5種対応・`--on <handle>`・`lock` 保持）。

use crate::common;

use archsig_common::control::Control;
use archsig_compiler::CompileCtx;
use archsig_compiler::{
    SolveRequest, VerifyMode, VerifyRequest, compile_and_run_solve, compile_and_run_verify,
};
use archsig_ir::{
    EvidenceDoc, FindingKind, NextAction, ProofScopeKind, ResponseEnvelope, SourceFreshness,
    UndeterminedCode, UnifiedIr, Verdict,
};
use archsig_lang::check::load_workspace;
use archsig_lang::lock::check_lock;
use archsig_lang::parser::archmap::parse_archmap_file;
use archsig_lang::parser::lock::parse_lock_file;
use archsig_lang::span::SourceFile;
use archsig_tla::{TlaIngestRequest, run_tla_ingest};
use common::{
    TRes, TempWs, assert_exit_err, base_ingest_req, default_export_req, exec_export, load_ir,
    write_standard_ws,
};
use std::collections::BTreeMap;
use std::fs;
use std::path::Path;

fn run_verify_with(
    ir: &UnifiedIr,
    state_dir: Option<&Path>,
    req: &VerifyRequest,
) -> TRes<(ResponseEnvelope, EvidenceDoc)> {
    let ctrl = Control::unlimited();
    let ctx = CompileCtx {
        ir,
        state_dir,
        control: &ctrl,
        no_cache: true,
        no_fsync: false,
        source_freshness: SourceFreshness::Fresh,
    };
    Ok(compile_and_run_verify(&ctx, req)?)
}

fn exec_ingest(ws: &TempWs, req: &TlaIngestRequest) -> TRes<(ResponseEnvelope, EvidenceDoc)> {
    let ctrl = Control::unlimited();
    let mut fixed = req.clone();
    if fixed.state_dir.is_none() {
        fixed.state_dir = Some(ws.state_dir());
    }
    Ok(run_tla_ingest(&fixed, &ctrl)?)
}

const REC_SCHEMA: &str = r#"
schema S version 1 {
  entity Acct "acct" {
    bal: Z "balance";
    open: Bool "open flag";
  }
  entity TlcCheckRecord "tlc check record" {
    states_generated: Z "states";
    distinct_states: Z "distinct";
    depth: Z "depth";
    counterexample_length: Z "ce len";
    deadlock_found: Bool "deadlock";
    type_ok_violated: Bool "type ok";
    bounded_variable_count: Z "bounded vars";
  }
}
"#;

const UC8_LAW: &str = r#"
law SafeRules using S {
  invariant required safe_cap(a: Acct) { a.bal <= 10 }
  invariant optional hint_open(a: Acct) { a.open }
  operation inc(a: Acct, d: Z) when a.open and d >= 1 {
    a.bal' = a.bal + d;
  }
}
law Meta using S {
  invariant required candidate_survives_bounded_check(r: TlcCheckRecord) {
    r.counterexample_length == 0 and not r.deadlock_found and not r.type_ok_violated
  }
  invariant required unbounded_domain_exhausted(r: TlcCheckRecord) {
    not r.type_ok_violated and r.bounded_variable_count == 0
  }
}
"#;

fn init_uc8_ws(tag: &str, mode: &str) -> TRes<common::TempWs> {
    let ws = common::TempWs::new(tag)?;
    let origin_line = if mode == "observed" {
        "origin o0 observed via static_analysis @ \"src/seed.rs:1\";"
    } else {
        "origin o0 specification via human_adopted note \"seed\";"
    };
    let map = format!(
        "archmap M using S {{\n  {origin_line}\n  snapshot v0 by o0 {{\n    subject s_a: Acct {{ bal = 5; open = true; }}\n  }}\n}}\n"
    );
    write_standard_ws(&ws, REC_SCHEMA, UC8_LAW, &map)?;
    Ok(ws)
}

#[test]
fn use_case_8_verify_export_ingest_roundtrip_and_refutation() -> TRes {
    let ws = init_uc8_ws("uc8", "observed")?;
    let ir0 = load_ir(&ws)?;

    // 1. ガード付き operation を含む Verify は Undetermined(GuardedOperationRequiresModelCheck) + RunTla を返す
    let (v_env, _) = run_verify_with(
        &ir0,
        Some(&ws.state_dir()),
        &VerifyRequest {
            snapshot: Some("v0".to_owned()),
            targets: vec!["SafeRules.safe_cap".to_owned()],
            mode: VerifyMode::SafeScheme {
                entity: Some("S.Acct".to_owned()),
                param_vals: std::collections::BTreeMap::new(),
                dual_probe: false,
            },
            ..VerifyRequest::default()
        },
    )?;
    assert_eq!(v_env.verdict, Verdict::Undetermined);
    assert!(v_env.findings.iter().any(|f| {
        f.kind == FindingKind::UndeterminedReason
            && f.code == UndeterminedCode::GuardedOperationRequiresModelCheck.as_str()
    }));
    assert!(
        v_env
            .next_actions
            .iter()
            .any(|a| matches!(a, NextAction::RunTla { .. }))
    );

    // 2. TLA+ エクスポート（統一キー・有限境界・optional 除外確認）
    let out_dir = ws.root.join("tla_out");
    let exp_req = default_export_req(
        "SafeRules",
        out_dir.clone(),
        &[("bal", 0, 12)],
        &[("inc.d", 1, 4)],
    );
    let (exp_env, _) = exec_export(&ir0, Some(&ws.state_dir()), &exp_req)?;
    assert_eq!(exp_env.verdict, Verdict::Established);
    let mapping_text = fs::read_to_string(out_dir.join("tla-mapping.json"))?;
    assert!(mapping_text.contains("\"format\": \"archsig.tla-mapping/1\""));
    assert!(mapping_text.contains("\"law_module\": \"SafeRules\""));
    assert!(mapping_text.contains("\"archsig_operation\": \"SafeRules.inc\""));
    assert!(mapping_text.contains("\"archsig_invariant\": \"SafeRules.safe_cap\""));
    assert!(mapping_text.contains("\"SafeRules.hint_open\""));
    assert!(mapping_text.contains("\"correspondence_kind\": \"finite_model_bounded\""));
    assert!(!mapping_text.contains("\"reading\""));
    let tla_text = fs::read_to_string(out_dir.join("SafeRules_v0.tla"))?;
    assert!(tla_text.contains("---- MODULE SafeRules_v0 ----"));
    assert!(tla_text.contains("Action_inc"));
    assert!(tla_text.contains("Inv_safe_cap"));

    // 3. 反例付き TLC ログを取り込む（--record-entity 付き）
    let log_text = r#"TLC2 Version 2.18 of Day Month 20?? (rev: abcdef0)
Parsing file /tmp/SafeRules_v0.tla
Running breadth-first search Model-Checking with fp 12 and seed 1 with 1 worker on 4 cores
Starting...
Error: Invariant Inv_safe_cap is violated.
Error: The behavior up to this point is:
State 1: <Initial predicate>
/\ bal = 5
/\ open = TRUE

State 2: <Action_inc line 20, col 1 to line 23, col 30 of module SafeRules_v0>
/\ bal = 11
/\ open = TRUE

18 states generated, 10 distinct states found, 0 states left on queue.
The depth of the complete state graph search is 2.
Finished in 00s at (2026-12-07 00:00:00)
"#;
    let log_path = ws.write("tla_out/tlc.log", log_text)?;
    let mut ing_req = base_ingest_req(&ws, &out_dir, log_path, Some("v_tlc_ce"));
    ing_req.record_entity = Some("S.TlcCheckRecord".to_owned());
    let (ing_env, _) = exec_ingest(&ws, &ing_req)?;
    assert_eq!(ing_env.verdict, Verdict::Refuted);
    assert!(
        ing_env
            .findings
            .iter()
            .any(|f| f.code == "tla_invariant_violated")
    );

    // 4. 取込後のワークスペースを再読込し、独立した `verify` が反例スナップショットを Refuted と判定すること
    let bundle_after = load_workspace(&ws.ws_path())?;
    let lock_rep = check_lock(&ws.ws_path(), &bundle_after)?;
    if !lock_rep.is_all_fresh() {
        return Err(format!("expected clean lock after ingest, got {lock_rep:?}").into());
    }
    let ir_after = load_ir(&ws)?;
    let (v_ce, _) = run_verify_with(
        &ir_after,
        Some(&ws.state_dir()),
        &VerifyRequest {
            snapshot: Some("v_tlc_ce".to_owned()),
            targets: vec!["SafeRules.safe_cap".to_owned()],
            ..VerifyRequest::default()
        },
    )?;
    assert_eq!(v_ce.verdict, Verdict::Refuted);

    // 5. ArchMap 継承関係が observed -> proposed であることと記録されたメトリクスを検証
    let map_src = SourceFile::new(
        0,
        "m.archmap".to_owned(),
        fs::read_to_string(ws.map_path())?,
    );
    let map_ast = parse_archmap_file(&map_src)?;
    let snap_line = format!("{map_ast:?}");
    assert!(snap_line.contains("v_tlc_ce"));
    let (v_meta, _) = run_verify_with(
        &ir_after,
        Some(&ws.state_dir()),
        &VerifyRequest {
            snapshot: Some("v_tlc_ce".to_owned()),
            targets: vec!["Meta.candidate_survives_bounded_check".to_owned()],
            ..VerifyRequest::default()
        },
    )?;
    assert_eq!(v_meta.verdict, Verdict::Refuted);
    Ok(())
}

#[test]
fn all_five_correspondence_kinds_and_metrics() -> TRes {
    // 1. finite_model_bounded (PASS)
    let ws1 = init_uc8_ws("kind_bounded_pass", "observed")?;
    let ir1 = load_ir(&ws1)?;
    let out1 = ws1.root.join("out1");
    let mut r1 = default_export_req(
        "SafeRules",
        out1.clone(),
        &[("bal", 0, 12)],
        &[("inc.d", 1, 2)],
    );
    r1.check_deadlock = true;
    exec_export(&ir1, None, &r1)?;
    let pass_log = r#"TLC2 Version 2.18 of Day Month 20??
Parsing file /tmp/SafeRules_v0.tla
Model checking completed. No error has been found.
  Estimates of the probability that TLC did not check all reachable states
  because two distinct states had the same fingerprint:
  calculated (optimistic): val = 1.0E-15
24 states generated, 12 distinct states found, 0 states left on queue.
The depth of the complete state graph search is 4.
Finished in 00s at (2026-12-07 00:00:00)
"#;
    let lp1 = ws1.write("out1/pass.log", pass_log)?;
    let mut ing1 = base_ingest_req(&ws1, &out1, lp1, Some("s_bounded_ok"));
    ing1.record_entity = Some("S.TlcCheckRecord".to_owned());
    let (e1, _) = exec_ingest(&ws1, &ing1)?;
    assert_eq!(e1.verdict, Verdict::Established);
    let ps1 = e1
        .proof_scope
        .as_ref()
        .ok_or("missing proof_scope on bounded pass")?;
    assert!(ps1.bounded);
    assert_eq!(ps1.scope_kind, ProofScopeKind::BoundedModelCheck);
    assert!(
        e1.next_actions
            .iter()
            .any(|a| matches!(a, NextAction::AskHuman { .. }))
    );

    let ir1_after = load_ir(&ws1)?;
    let (m_surv, _) = run_verify_with(
        &ir1_after,
        None,
        &VerifyRequest {
            snapshot: Some("s_bounded_ok".to_owned()),
            targets: vec!["Meta.candidate_survives_bounded_check".to_owned()],
            ..VerifyRequest::default()
        },
    )?;
    assert_eq!(m_surv.verdict, Verdict::Established);
    let (m_unb, _) = run_verify_with(
        &ir1_after,
        None,
        &VerifyRequest {
            snapshot: Some("s_bounded_ok".to_owned()),
            targets: vec!["Meta.unbounded_domain_exhausted".to_owned()],
            ..VerifyRequest::default()
        },
    )?;
    assert_eq!(m_unb.verdict, Verdict::Refuted);

    // 2. bound_exceeded (TypeOK violated -> Undetermined, Law Refuted と明確分離)
    let typeok_log = r#"TLC2 Version 2.18 of Day Month 20??
Parsing file /tmp/SafeRules_v0.tla
Error: Invariant TypeOK is violated.
Error: The behavior up to this point is:
State 1: <Initial predicate>
/\ bal = 5
/\ open = TRUE

State 2: <Action_inc line 20, col 1 to line 23, col 30 of module SafeRules_v0>
/\ bal = 13
/\ open = TRUE

20 states generated, 11 distinct states found, 0 states left on queue.
The depth of the complete state graph search is 3.
Finished in 00s at (2026-12-27 00:00:00)
"#;
    let lp2 = ws1.write("out1/typeok.log", typeok_log)?;
    let mut ing2 = base_ingest_req(&ws1, &out1, lp2, Some("s_bound_ex"));
    ing2.record_entity = Some("S.TlcCheckRecord".to_owned());
    let (e2, _) = exec_ingest(&ws1, &ing2)?;
    assert_eq!(e2.verdict, Verdict::Undetermined);
    assert!(e2.findings.iter().any(|f| f.code == "tla_bound_exceeded"));
    assert!(e2.proof_scope.as_ref().is_some_and(|p| p.bounded));
    let ir1_after2 = load_ir(&ws1)?;
    let (m_surv2, _) = run_verify_with(
        &ir1_after2,
        None,
        &VerifyRequest {
            snapshot: Some("s_bound_ex".to_owned()),
            targets: vec!["Meta.candidate_survives_bounded_check".to_owned()],
            ..VerifyRequest::default()
        },
    )?;
    assert_eq!(m_surv2.verdict, Verdict::Refuted);

    // 3. deadlock_counterexample
    let dead_log = r#"TLC2 Version 2.18 of Day Month 20??
Parsing file /tmp/SafeRules_v0.tla
Error: Deadlock reached.
Error: The behavior up to this point is:
State 1: <Initial predicate>
/\ bal = 5
/\ open = FALSE

9 states generated, 5 distinct states found, 0 states left on queue.
The depth of the complete state graph search is 1.
Finished in 00s at (2026-12-27 00:00:00)
"#;
    let lp3 = ws1.write("out1/dead.log", dead_log)?;
    let ing3 = base_ingest_req(&ws1, &out1, lp3, Some("s_dead"));
    let (e3, _) = exec_ingest(&ws1, &ing3)?;
    assert_eq!(e3.verdict, Verdict::Refuted);
    assert!(e3.findings.iter().any(|f| f.code == "tla_deadlock_reached"));

    // 4. counterexample_refutation on Initial state (no summary stats line emitted by TLC)
    let init_ce_log = r#"TLC2 Version 2.18 of Day Month 20??
Parsing file /tmp/SafeRules_v0.tla
Error: Invariant Inv_safe_cap is violated.
Error: The initial state itself violates the invariant:
/\ bal = 99
/\ open = TRUE

The depth of the complete state graph search is 0.
Finished in 00s at (2026-12-07 00:00:00)
"#;
    let lp4 = ws1.write("out1/init_ce.log", init_ce_log)?;
    let ing4 = base_ingest_req(&ws1, &out1, lp4, Some("s_init_ce"));
    let (e4, _) = exec_ingest(&ws1, &ing4)?;
    assert_eq!(e4.verdict, Verdict::Refuted);
    let ir1_after4 = load_ir(&ws1)?;
    let (v_init_ce, _) = run_verify_with(
        &ir1_after4,
        None,
        &VerifyRequest {
            snapshot: Some("s_init_ce".to_owned()),
            targets: vec!["SafeRules.safe_cap".to_owned()],
            ..VerifyRequest::default()
        },
    )?;
    assert_eq!(v_init_ce.verdict, Verdict::Refuted);

    // 5. exact_finite_domain (all-Bool entity/operation -> bounded = false, unbounded_domain_exhausted = Established)
    let ws2 = common::TempWs::new("kind_exact")?;
    let bool_schema = r#"
schema B version 1 {
  entity Gate "gate" {
    armed: Bool "armed";
    ok: Bool "ok";
  }
  entity TlcCheckRecord "tlc check record" {
    states_generated: Z "states";
    distinct_states: Z "distinct";
    depth: Z "depth";
    counterexample_length: Z "ce len";
    deadlock_found: Bool "deadlock";
    type_ok_violated: Bool "type ok";
    bounded_variable_count: Z "bounded vars";
  }
}
"#;
    let bool_law = r#"
law BoolRules using B {
  invariant required safe(g: Gate) { not g.armed or g.ok }
  operation trip(g: Gate, b: Bool) when b {
    g.armed' = true;
    g.ok' = true;
  }
}
law Meta using B {
  invariant required unbounded_domain_exhausted(r: TlcCheckRecord) {
    not r.type_ok_violated and r.bounded_variable_count == 0
  }
}
"#;
    let bool_map = r#"
archmap M using B {
  origin o0 specification via human_adopted note "spec";
  snapshot s0 by o0 {
    subject g1: Gate { armed = false; ok = true; }
  }
}
"#;
    write_standard_ws(&ws2, bool_schema, bool_law, bool_map)?;
    let ir2 = load_ir(&ws2)?;
    let out2 = ws2.root.join("out2");
    exec_export(
        &ir2,
        None,
        &default_export_req("BoolRules", out2.clone(), &[], &[]),
    )?;
    let map2_txt = fs::read_to_string(out2.join("tla-mapping.json"))?;
    assert!(map2_txt.contains("\"correspondence_kind\": \"exact_finite_domain\""));
    assert!(map2_txt.contains("\"bounded_variable_count\": 0"));
    assert!(map2_txt.contains("\"source_origin_mode\": \"specification\""));
    let exact_log = r#"TLC2 Version 2.18 of Day Month 20??
Parsing file /tmp/BoolRules_s0.tla
Model checking completed. No error has been found.
4 states generated, 2 distinct states found, 0 states left on queue.
The depth of the complete state graph search is 1.
Finished in 00s at (2026-12-27 00:00:00)
"#;
    let lp5 = ws2.write("out2/exact.log", exact_log)?;
    let mut ing5 = base_ingest_req(&ws2, &out2, lp5, Some("s_exact"));
    ing5.record_entity = Some("B.TlcCheckRecord".to_owned());
    let (e5, _) = exec_ingest(&ws2, &ing5)?;
    assert_eq!(e5.verdict, Verdict::Established);
    let ps5 = e5
        .proof_scope
        .as_ref()
        .ok_or("missing proof_scope on exact finite domain")?;
    assert!(!ps5.bounded);
    assert_eq!(ps5.scope_kind, ProofScopeKind::ExactAlgebraicModel);

    let ir2_after = load_ir(&ws2)?;
    let (m_exact, _) = run_verify_with(
        &ir2_after,
        None,
        &VerifyRequest {
            snapshot: Some("s_exact".to_owned()),
            targets: vec!["Meta.unbounded_domain_exhausted".to_owned()],
            ..VerifyRequest::default()
        },
    )?;
    assert_eq!(m_exact.verdict, Verdict::Established);
    Ok(())
}

#[test]
fn export_on_solve_handle_and_stale_handle_check() -> TRes {
    let ws = common::TempWs::new("on_handle")?;
    let schema = r#"
schema S version 1 {
  entity Acct "acct" {
    bal: Z "balance";
  }
}
"#;
    let law = r#"
law Rules using S {
  invariant required min_bal(a: Acct) { a.bal == 10 }
  change boost(a: Acct, d: Z) {
    allow a.bal = a.bal + d;
  }
  operation step_up(a: Acct) when a.bal >= 10 {
    a.bal' = a.bal + 1;
  }
}
"#;
    let map = r#"
archmap M using S {
  origin o0 observed via static_analysis @ "src/seed.rs:1";
  snapshot v0 by o0 {
    subject s_a: Acct { bal = 3; }
  }
}
"#;
    write_standard_ws(&ws, schema, law, map)?;
    let ir = load_ir(&ws)?;
    let ctrl = Control::unlimited();
    let mut bindings = BTreeMap::new();
    bindings.insert("a".to_owned(), ("v0".to_owned(), "s_a".to_owned()));
    let (solve_env, _) = compile_and_run_solve(
        &CompileCtx {
            ir: &ir,
            state_dir: Some(&ws.state_dir()),
            control: &ctrl,
            no_cache: true,
            no_fsync: false,
            source_freshness: SourceFreshness::Fresh,
        },
        &SolveRequest {
            change: "Rules.boost".to_owned(),
            snapshot: Some("v0".to_owned()),
            targets: vec!["Rules.min_bal".to_owned()],
            bindings,
            ..SolveRequest::default()
        },
    )?;
    assert_eq!(solve_env.verdict, Verdict::Established);

    let handle_str = solve_env.handle.as_deref().ok_or("missing solve handle")?;
    let out_dir = ws.root.join("tla_handle");
    let mut req = default_export_req("Rules", out_dir.clone(), &[("bal", 0, 50)], &[]);
    req.on_handle = Some(format!("{handle_str}#0"));
    let (exp_env, _) = exec_export(&ir, Some(&ws.state_dir()), &req)?;
    assert_eq!(exp_env.verdict, Verdict::Established);
    let tla_txt = fs::read_to_string(out_dir.join("Rules_v0.tla"))?;
    assert!(tla_txt.contains("bal = 10"), "tla={tla_txt}");
    let mapping_txt = fs::read_to_string(out_dir.join("tla-mapping.json"))?;
    assert!(mapping_txt.contains(&format!(
        "\"source_handle\": \"{}\"",
        req.on_handle.as_deref().unwrap_or("")
    )));
    assert!(mapping_txt.contains("\"source_origin_mode\": \"proposed\""));

    // ArchMap を編集して ir_digest を変えると旧ハンドルは exit 65 (`stale_handle`) で拒否される
    let modified_map = map.replace("bal = 3;", "bal = 4;");
    ws.write("maps/m.archmap", &modified_map)?;
    let ir_stale = load_ir(&ws)?;
    let out_stale = ws.root.join("tla_stale");
    let mut stale_req = default_export_req("Rules", out_stale, &[("bal", 0, 50)], &[]);
    stale_req.on_handle = req.on_handle;
    let err = assert_exit_err(
        run_err_export(&ir_stale, &ws.state_dir(), &stale_req),
        65,
        "stale handle export",
    )?;
    assert_eq!(err.code, "stale_handle");
    Ok(())
}

fn run_err_export(
    ir: &archsig_ir::UnifiedIr,
    state_dir: &std::path::Path,
    req: &archsig_tla::TlaExportRequest,
) -> archsig_ir::IrResult<(archsig_ir::ResponseEnvelope, archsig_ir::EvidenceDoc)> {
    let ctrl = Control::unlimited();
    archsig_tla::run_tla_export(
        archsig_tla::TlaExportCtx {
            ir,
            state_dir: Some(state_dir),
            control: &ctrl,
            source_freshness: SourceFreshness::Fresh,
        },
        req,
    )
}

#[test]
fn specification_mode_lock_anchor_preservation_and_write_lock_cleanup() -> TRes {
    let ws = common::TempWs::new("spec_lock")?;
    ws.write("src/fresh.rs", "fn fresh() {}\n")?;
    ws.write("src/drifted.rs", "fn before_drift() {}\n")?;
    let map = r#"
archmap M using S {
  origin o_spec specification via human_adopted note "spec";
  origin o_fresh observed via static_analysis @ "src/fresh.rs:1";
  origin o_drift observed via static_analysis @ "src/drifted.rs:1";
  snapshot v0 by o_spec {
    subject s_a: Acct { bal = 5; open = true; }
  }
}
"#;
    write_standard_ws(&ws, REC_SCHEMA, UC8_LAW, map)?;
    let initial_bundle = load_workspace(&ws.ws_path())?;
    let init_lock = archsig_lang::lock::build_full_lock(&ws.root, &initial_bundle)?;
    archsig_lang::lock::write_lock_atomic(&ws.root.join("archsig.lock"), &init_lock)?;

    // 既存ソースのアンカーを意図的にドリフトさせる（`tla ingest` は既存エントリを黙って上書きしない）
    ws.write("src/drifted.rs", "fn drifted_now() {}\n")?;

    let ir = load_ir(&ws)?;
    let out_dir = ws.root.join("tla_out");
    let mut exp_req = default_export_req(
        "SafeRules",
        out_dir.clone(),
        &[("bal", 0, 12)],
        &[("inc.d", 1, 2)],
    );
    exp_req.snapshot = Some("v0".to_owned());
    exec_export(&ir, Some(&ws.state_dir()), &exp_req)?;
    let log_text = r#"TLC2 Version 2.18 of Day Month 20??
Parsing file /tmp/SafeRules_v0.tla
Model checking completed. No error has been found.
12 states generated, 6 distinct states found, 0 states left on queue.
The depth of the complete state graph search is 2.
Finished in 00s at (2026-12-27 00:00:00)
"#;
    let lp = ws.write("tla_out/tlc.log", log_text)?;
    let ing_req = base_ingest_req(&ws, &out_dir, lp, Some("v_spec_check"));
    exec_ingest(&ws, &ing_req)?;

    // 1. `.archsig/write.lock` の OS 排他ロックが解放され再取得できること
    assert!(archsig_common::fs::WriteLockGuard::try_acquire(&ws.root).is_ok());

    // 2. specification 由来で追記されたこと
    let map_txt = fs::read_to_string(ws.map_path())?;
    assert!(
        map_txt.contains("specification via runtime_observation"),
        "map={map_txt}"
    );
    assert!(map_txt.contains("snapshot v_spec_check extends v0"));

    // 3. `archsig.lock` に `tla_out/tlc.log` が追記されつつ、既存の `src/drifted.rs` の旧ダイジェストが保持されていること
    let lock_txt = fs::read_to_string(ws.root.join("archsig.lock"))?;
    let lock_ast = parse_lock_file(&SourceFile::new(0, "archsig.lock".to_owned(), lock_txt))?;
    assert!(
        lock_ast.sources.iter().any(|s| s.path == "tla_out/tlc.log"),
        "missing tlc.log entry in lock"
    );
    let old_drift = init_lock
        .sources
        .iter()
        .find(|s| s.path == "src/drifted.rs")
        .ok_or("missing initial drifted.rs")?;
    let new_drift = lock_ast
        .sources
        .iter()
        .find(|s| s.path == "src/drifted.rs")
        .ok_or("missing preserved drifted.rs")?;
    assert_eq!(old_drift.digest, new_drift.digest);
    Ok(())
}
