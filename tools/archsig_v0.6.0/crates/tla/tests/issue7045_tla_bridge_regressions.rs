//! Issue #7045 回帰テスト: `tla ingest` ハンドル整合、`owned by`/短縮型還流、複数行折り返し TLC ログ解析、ロック衝突保護/`Finding.locations`、`tla export` `observed_facts` 保持。

use crate::common;

use archsig_common::control::Control;
use archsig_compiler::{CompileCtx, VerifyRequest, compile_and_run_verify};
use archsig_ir::store::{HandleRef, load_evidence, load_handle_checked};
use archsig_ir::{
    EvidenceDoc, FindingKind, NextAction, OriginKind, ResponseEnvelope, Severity, SourceFreshness,
    UnifiedIr, Verdict, WireJson,
};
use archsig_lang::check::load_workspace;
use archsig_lang::lock::check_lock;
use archsig_lang::parser::lock::parse_lock_file;
use archsig_lang::span::SourceFile;
use archsig_tla::{TlaIngestRequest, parse_tlc_log, run_tla_ingest};
use common::{
    TRes, TempWs, assert_exit_err, base_ingest_req, default_export_req, exec_export, load_ir,
    write_standard_ws,
};
use std::collections::BTreeSet;
use std::fs;
use std::path::Path;

const BASE_SCHEMA: &str = r#"
schema S version 1 {
  entity Acct "acct" {
    bal: Z "balance";
    open: Bool "open flag";
  }
}
"#;

const BASE_LAW: &str = r#"
law SafeRules using S {
  invariant required safe_cap(a: Acct) { a.bal <= 10 }
  operation inc(a: Acct, d: Z) when a.open and d >= 1 {
    a.bal' = a.bal + d;
  }
}
"#;

const BASE_MAP: &str = r#"
archmap M using S {
  origin o0 observed via static_analysis @ "src/seed.rs:1";
  snapshot v0 by o0 {
    subject s_a: Acct { bal = 5; open = true; }
  }
}
"#;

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

#[test]
fn issue7045_ingest_handle_matches_post_ingest_ir_digest_and_keeps_observed_facts() -> TRes {
    let ws = common::TempWs::new("7045_handle")?;
    write_standard_ws(&ws, BASE_SCHEMA, BASE_LAW, BASE_MAP)?;
    let ir0 = load_ir(&ws)?;
    let out_dir = ws.root.join("tla_out");
    exec_export(
        &ir0,
        Some(&ws.state_dir()),
        &default_export_req(
            "SafeRules",
            out_dir.clone(),
            &[("bal", 0, 12)],
            &[("inc.d", 1, 4)],
        ),
    )?;

    let ce_log = "\
TLC2 Version 2.18
Parsing file /tmp/SafeRules_v0.tla
Error: Invariant Inv_safe_cap is violated.
Error: The behavior up to this point is:
State 1: <Initial predicate>
/\\ bal = 5
/\\ open = TRUE

State 2: <Action_inc>
/\\ bal = 11
/\\ open = TRUE

10 states generated, 6 distinct states found, 0 states left on queue.
The depth of the complete state graph search is 2.
";
    let lp = ws.write("tla_out/tlc.log", ce_log)?;
    let req = base_ingest_req(&ws, &out_dir, lp, Some("v_post"));
    let (ing_env, ing_ev) = exec_ingest(&ws, &req)?;
    assert_eq!(ing_env.verdict, Verdict::Refuted);
    let ing_handle = ing_env.handle.as_deref().ok_or("missing ingest handle")?;

    let ir_after = load_ir(&ws)?;
    let href = HandleRef::parse(ing_handle)?;
    let loaded = load_handle_checked(&ws.state_dir(), &href, &ir_after.ir_digest)?;
    assert_eq!(loaded.stored.ir_digest, ir_after.ir_digest);

    let WireJson::Obj(inputs_obj) = &ing_ev.inputs else {
        return Err("expected EvidenceDoc.inputs object".into());
    };
    let Some(WireJson::Arr(facts)) = inputs_obj.get("observed_facts") else {
        return Err("expected observed_facts array in ingest EvidenceDoc".into());
    };
    assert!(!facts.is_empty(), "ingest observed_facts must not be empty");
    Ok(())
}

#[test]
fn issue7045_owned_by_and_short_type_ingest_roundtrip_and_owner_errors() -> TRes {
    let owned_schema = r#"
schema S version 1 {
  entity Account "account" {
    active: Bool "active";
  }
  entity Ledger owned by a: Account "ledger" {
    bal: Z "balance";
    flag: Bool "flag";
  }
  entity OwnedTlcRecord owned by a: Account "owned tlc record" {
    states_generated: Z "states";
    distinct_states: Z "distinct";
    depth: Z "depth";
    counterexample_length: Z "ce len";
    deadlock_found: Bool "deadlock";
    type_ok_violated: Bool "type ok";
    bounded_variable_count: Z "bounded vars";
  }
  entity Ghost "ghost" {
    marker: Bool "marker";
  }
  entity NeedGhostRec owned by g: Ghost "needs ghost" {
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
    let owned_law = r#"
law LedgerRules using S {
  invariant required safe_bal(l: Ledger) { l.bal <= 10 }
  operation add_bal(l: Ledger, d: Z) when l.flag and d >= 1 {
    l.bal' = l.bal + d;
  }
}
"#;
    let owned_map = r#"
archmap M using S {
  origin o0 observed via static_analysis @ "src/seed.rs:1";
  snapshot v0 by o0 {
    subject acc0: Account { active = true; }
    subject l0: Ledger owned by acc0 { bal = 2; flag = true; }
  }
}
"#;

    let ws = common::TempWs::new("7045_owned")?;
    write_standard_ws(&ws, owned_schema, owned_law, owned_map)?;
    let ir0 = load_ir(&ws)?;
    let out_dir = ws.root.join("tla_out");
    exec_export(
        &ir0,
        Some(&ws.state_dir()),
        &default_export_req(
            "LedgerRules",
            out_dir.clone(),
            &[("bal", 0, 15)],
            &[("add_bal.d", 1, 5)],
        ),
    )?;

    let ce_log = "\
TLC2 Version 2.18
Parsing file /tmp/LedgerRules_v0.tla
Error: Invariant Inv_safe_bal is violated.
Error: The behavior up to this point is:
State 1: <Initial predicate>
/\\ bal = 2
/\\ flag = TRUE

State 2: <Action_add_bal>
/\\ bal = 12
/\\ flag = TRUE

12 states generated, 7 distinct states found, 0 states left on queue.
The depth of the complete state graph search is 2.
";
    let lp = ws.write("tla_out/tlc.log", ce_log)?;

    // 1. owned by エンティティ + 単一モジュール短縮 `--record-entity OwnedTlcRecord` の往復
    let mut req = base_ingest_req(&ws, &out_dir, lp.clone(), Some("v_owned_ce"));
    req.record_entity = Some("OwnedTlcRecord".to_owned());
    let (ing_env, _) = exec_ingest(&ws, &req)?;
    assert_eq!(ing_env.verdict, Verdict::Refuted);

    let map_txt = fs::read_to_string(ws.map_path())?;
    assert!(
        map_txt.contains("subject l0_ce: S.Ledger owned by acc0"),
        "map={map_txt}"
    );
    assert!(
        map_txt.contains("subject rec_v_owned_ce: OwnedTlcRecord owned by acc0"),
        "map={map_txt}"
    );

    let ir_after = load_ir(&ws)?;
    let (v_env, _) = run_verify_with(
        &ir_after,
        Some(&ws.state_dir()),
        &VerifyRequest {
            snapshot: Some("v_owned_ce".to_owned()),
            targets: vec!["LedgerRules.safe_bal".to_owned()],
            ..VerifyRequest::default()
        },
    )?;
    assert_eq!(v_env.verdict, Verdict::Refuted);

    // 2. スタンドアロン (`workspace_path: None`) でも短縮型 `Ledger` 親定義から owner を継承する
    let mut req_standalone = base_ingest_req(&ws, &out_dir, lp.clone(), Some("v_owned_standalone"));
    req_standalone.workspace_path = None;
    let (standalone_env, _) = exec_ingest(&ws, &req_standalone)?;
    assert_eq!(standalone_env.verdict, Verdict::Refuted);

    // 3. owner 不在 (`missing_owner`) は exit 65 で明示拒否
    let mut req_missing = base_ingest_req(&ws, &out_dir, lp.clone(), Some("v_missing_owner"));
    req_missing.record_entity = Some("NeedGhostRec".to_owned());
    let err_missing = assert_exit_err(
        run_tla_ingest(&req_missing, &Control::unlimited()),
        65,
        "missing owner",
    )?;
    assert_eq!(err_missing.code, "missing_owner");

    // 4. 複数 owner 候補がありタイブレーク不可 (`ambiguous_owner`) は exit 65 で明示拒否
    let amb_ws = common::TempWs::new("7045_amb_owner")?;
    let amb_law = r#"
law BucketRules using S {
  invariant required ok_g(g: Ghost) { g.marker }
  operation flip(g: Ghost) when g.marker {
    g.marker' = false;
  }
}
"#;
    let amb_map = r#"
archmap M using S {
  origin o0 observed via static_analysis @ "src/seed.rs:1";
  snapshot v0 by o0 {
    subject acc0: Account { active = true; }
    subject acc1: Account { active = false; }
    subject g0: Ghost { marker = true; }
  }
}
"#;
    write_standard_ws(&amb_ws, owned_schema, amb_law, amb_map)?;
    let amb_ir = load_ir(&amb_ws)?;
    let amb_out = amb_ws.root.join("tla_out");
    exec_export(
        &amb_ir,
        None,
        &default_export_req("BucketRules", amb_out.clone(), &[], &[]),
    )?;
    let amb_log = amb_ws.write(
        "tla_out/ok.log",
        "TLC2 Version 2.18\nParsing file /tmp/BucketRules_v0.tla\nModel checking completed. No error has been found.\n2 states generated, 2 distinct states found, 0 states left on queue.\nThe depth of the complete state graph search is 1.\n",
    )?;
    let mut req_amb = base_ingest_req(&amb_ws, &amb_out, amb_log, Some("v_amb"));
    req_amb.record_entity = Some("OwnedTlcRecord".to_owned());
    let err_amb = assert_exit_err(
        run_tla_ingest(&req_amb, &Control::unlimited()),
        65,
        "ambiguous owner",
    )?;
    assert_eq!(err_amb.code, "ambiguous_owner");
    Ok(())
}

#[test]
fn issue7045_multiline_wrapped_tlc_trace_and_negative_guards() -> TRes {
    let wrapped_log = "\
TLC2 Version 2.18
Parsing file /tmp/Demo.tla
Error: Invariant Inv_ok is violated.
Error: The behavior up to this point is:
State 1: <Initial predicate>
/\\ meta = [
  a |-> 0,
  b |-> {\"x\"}
]
/\\ bal =
   5
/\\ open = TRUE

State 2: <Action_inc>
/\\ meta = [
  a |-> 1,
  b |-> {
    \"x\",
    \"y\"
  }
]
/\\ bal =
   11
/\\ open =
   FALSE

12 states generated, 8 distinct states found, 0 states left on queue.
The depth of the complete state graph search is 2.
";
    let expected = BTreeSet::from(["Inv_ok".to_owned()]);
    let parsed = parse_tlc_log(wrapped_log, "Demo", "finite_model_bounded", &expected)?;
    assert_eq!(
        parsed.final_state.get("bal").map(String::as_str),
        Some("11")
    );
    assert_eq!(
        parsed.final_state.get("open").map(String::as_str),
        Some("FALSE")
    );
    let meta = parsed.final_state.get("meta").ok_or("missing meta")?;
    assert!(
        meta.contains("a |-> 1") && meta.contains("\"y\""),
        "meta={meta}"
    );

    // 単一変数 bare 形式 + 改行直後の値も復元できる
    let bare_wrapped = "\
TLC2 Version 2.18
Parsing file /tmp/Single.tla
Error: Invariant Inv_ok is violated.
Error: The behavior up to this point is:
State 1: <Initial predicate>
x =
  42

2 states generated, 2 distinct states found, 0 states left on queue.
The depth of the complete state graph search is 1.
";
    let parsed_bare = parse_tlc_log(bare_wrapped, "Single", "finite_model_bounded", &expected)?;
    assert_eq!(
        parsed_bare.final_state.get("x").map(String::as_str),
        Some("42")
    );

    // E2E 折り返し値での tla ingest -> verify
    let ws = common::TempWs::new("7045_wrap_ingest")?;
    write_standard_ws(&ws, BASE_SCHEMA, BASE_LAW, BASE_MAP)?;
    let ir0 = load_ir(&ws)?;
    let out_dir = ws.root.join("tla_out");
    exec_export(
        &ir0,
        Some(&ws.state_dir()),
        &default_export_req(
            "SafeRules",
            out_dir.clone(),
            &[("bal", 0, 12)],
            &[("inc.d", 1, 4)],
        ),
    )?;
    let ce_wrapped_log = "\
TLC2 Version 2.18
Parsing file /tmp/SafeRules_v0.tla
Error: Invariant Inv_safe_cap is violated.
Error: The behavior up to this point is:
State 1: <Initial predicate>
/\\ bal = 5
/\\ open = TRUE

State 2: <Action_inc>
/\\ bal =
   11
/\\ open =
   TRUE

8 states generated, 5 distinct states found, 0 states left on queue.
The depth of the complete state graph search is 2.
";
    let lp = ws.write("tla_out/tlc_wrap.log", ce_wrapped_log)?;
    let (ing_env, _) = exec_ingest(&ws, &base_ingest_req(&ws, &out_dir, lp, Some("v_wrap_ce")))?;
    assert_eq!(ing_env.verdict, Verdict::Refuted);

    let ir_after = load_ir(&ws)?;
    let (v_env, _) = run_verify_with(
        &ir_after,
        Some(&ws.state_dir()),
        &VerifyRequest {
            snapshot: Some("v_wrap_ce".to_owned()),
            targets: vec!["SafeRules.safe_cap".to_owned()],
            ..VerifyRequest::default()
        },
    )?;
    assert_eq!(v_env.verdict, Verdict::Refuted);

    // 負例: 値欠損 `/\ bal =\n/\ open = TRUE`・未知 `Error:`・結論注入識別子
    let missing_val = "\
TLC2 Version 2.18
Parsing file /tmp/SafeRules_v0.tla
Error: Invariant Inv_safe_cap is violated.
Error: The behavior up to this point is:
State 1: <Initial predicate>
/\\ bal =
/\\ open = TRUE

3 states generated, 2 distinct states found, 0 states left on queue.
";
    assert!(
        parse_tlc_log(
            missing_val,
            "SafeRules",
            "finite_model_bounded",
            &BTreeSet::from(["Inv_safe_cap".to_owned()]),
        )
        .is_err()
    );
    let lp_unk = ws.write(
        "tla_out/unk_err.log",
        "TLC2 Version 2.18\nParsing file /tmp/SafeRules_v0.tla\nError: Unexpected failure.\n",
    )?;
    assert_exit_err(
        run_tla_ingest(
            &base_ingest_req(&ws, &out_dir, lp_unk, Some("v_unk")),
            &Control::unlimited(),
        ),
        65,
        "unknown Error line",
    )?;
    let lp_ok = ws.write(
        "tla_out/ok.log",
        "TLC2 Version 2.18\nParsing file /tmp/SafeRules_v0.tla\nModel checking completed. No error has been found.\n4 states generated, 2 distinct states found, 0 states left on queue.\nThe depth of the complete state graph search is 1.\n",
    )?;
    let inj_err = assert_exit_err(
        run_tla_ingest(
            &base_ingest_req(&ws, &out_dir, lp_ok, Some("is_violation_snap")),
            &Control::unlimited(),
        ),
        65,
        "conclusion injection snap",
    )?;
    assert_eq!(inj_err.code, "conclusion_injection");
    Ok(())
}

#[test]
fn issue7045_lock_conflict_preserved_and_finding_locations_populated() -> TRes {
    let ws = common::TempWs::new("7045_lock_locs")?;
    write_standard_ws(&ws, BASE_SCHEMA, BASE_LAW, BASE_MAP)?;
    let ir0 = load_ir(&ws)?;
    let out_dir = ws.root.join("tla_out");
    exec_export(
        &ir0,
        Some(&ws.state_dir()),
        &default_export_req(
            "SafeRules",
            out_dir.clone(),
            &[("bal", 0, 12)],
            &[("inc.d", 1, 4)],
        ),
    )?;

    // 1. 同一行番号 (3-3) がアンカーとなる pass ログでまずロックを構築
    let log_v1 = "\
TLC2 Version 2.18
Parsing file /tmp/SafeRules_v0.tla
Model checking completed. No error has been found.
6 states generated, 3 distinct states found, 0 states left on queue.
The depth of the complete state graph search is 1.
";
    let lp = ws.write("tla_out/tlc.log", log_v1)?;
    exec_ingest(
        &ws,
        &base_ingest_req(&ws, &out_dir, lp.clone(), Some("v_run1")),
    )?;
    let lock1_txt = fs::read_to_string(ws.root.join("archsig.lock"))?;
    let lock1 = parse_lock_file(&SourceFile::new(0, "archsig.lock".to_owned(), lock1_txt))?;
    let before_entry = lock1
        .sources
        .iter()
        .find(|s| s.path == "tla_out/tlc.log")
        .ok_or("missing tlc.log in lock1")?
        .clone();

    // 2. 同じファイル同じ行 (3-3) に異なる内容（Invariant 違反）を上書きして再 ingest
    let log_v2 = "\
TLC2 Version 2.18
Parsing file /tmp/SafeRules_v0.tla
Error: Invariant Inv_safe_cap is violated.
Error: The behavior up to this point is:
State 1: <Initial predicate>
/\\ bal = 5
/\\ open = TRUE

State 2: <Action_inc>
/\\ bal = 11
/\\ open = TRUE

10 states generated, 6 distinct states found, 0 states left on queue.
The depth of the complete state graph search is 2.
";
    fs::write(&lp, log_v2)?;
    let (env2, _) = exec_ingest(&ws, &base_ingest_req(&ws, &out_dir, lp, Some("v_run2")))?;
    assert_eq!(env2.verdict, Verdict::Refuted);
    assert_eq!(
        env2.proof_scope.as_ref().map(|p| p.source_freshness),
        Some(SourceFreshness::Stale)
    );
    assert!(
        env2.findings
            .iter()
            .any(|f| f.code == "existing_anchor_drift_preserved" && f.severity == Severity::Warning),
        "expected existing_anchor_drift_preserved finding, got {:?}",
        env2.findings
    );
    assert!(env2.next_actions.iter().any(|a| matches!(
        a,
        NextAction::RunCommand { command, .. } if command == "archsig lock --relocate"
    )));

    let lock2_txt = fs::read_to_string(ws.root.join("archsig.lock"))?;
    let lock2 = parse_lock_file(&SourceFile::new(0, "archsig.lock".to_owned(), lock2_txt))?;
    let after_entry = lock2
        .sources
        .iter()
        .find(|s| s.path == "tla_out/tlc.log")
        .ok_or("missing tlc.log in lock2")?;
    assert_eq!(after_entry.digest, before_entry.digest);
    assert_eq!(
        after_entry.anchors[0].excerpt_digest,
        before_entry.anchors[0].excerpt_digest
    );

    let bundle_after = load_workspace(&ws.ws_path())?;
    let lock_rep = check_lock(&ws.ws_path(), &bundle_after)?;
    assert!(!lock_rep.is_all_fresh(), "drifted lock must report stale");

    // Finding.locations check on InvariantViolated
    let inv_finding = env2
        .findings
        .iter()
        .find(|f| f.code == "tla_invariant_violated" && f.kind == FindingKind::Counterexample)
        .ok_or("missing tla_invariant_violated")?;
    assert_eq!(inv_finding.locations.len(), 2);
    assert_eq!(inv_finding.locations[0].path, "tla_out/tlc.log");
    assert_eq!(inv_finding.locations[0].line_start, 3);
    assert_eq!(inv_finding.locations[0].origin_id, "o_tlc_run_v_run2");
    assert_eq!(
        inv_finding.locations[0].origin_kind,
        OriginKind::RuntimeObservation
    );
    assert_eq!(inv_finding.locations[1].line_start, 9);
    assert_eq!(inv_finding.locations[1].line_end, 11);
    assert_eq!(inv_finding.locations[1].origin_id, "o_tlc_trace_v_run2");

    // 3. Deadlock / BoundExceeded でも Finding.locations にログ行番号が付与されること
    let dead_lp = ws.write(
        "tla_out/dead.log",
        "TLC2 Version 2.18\nParsing file /tmp/SafeRules_v0.tla\nError: Deadlock reached.\nError: The behavior up to this point is:\nState 1: <Initial predicate>\n/\\ bal = 5\n/\\ open = FALSE\n\n4 states generated, 2 distinct states found, 0 states left on queue.\n",
    )?;
    let (dead_env, _) = exec_ingest(
        &ws,
        &base_ingest_req(&ws, &out_dir, dead_lp, Some("v_dead")),
    )?;
    let dead_f = dead_env
        .findings
        .iter()
        .find(|f| f.code == "tla_deadlock_reached")
        .ok_or("missing tla_deadlock_reached")?;
    assert_eq!(dead_f.locations.len(), 2);
    assert_eq!(dead_f.locations[0].line_start, 3);
    assert_eq!(dead_f.locations[1].line_start, 5);
    assert_eq!(dead_f.locations[1].line_end, 7);

    let bound_lp = ws.write(
        "tla_out/bound.log",
        "TLC2 Version 2.18\nParsing file /tmp/SafeRules_v0.tla\nError: Invariant TypeOK is violated.\nError: The behavior up to this point is:\nState 1: <Initial predicate>\n/\\ bal = 13\n/\\ open = TRUE\n\n4 states generated, 2 distinct states found, 0 states left on queue.\n",
    )?;
    let (bound_env, _) = exec_ingest(
        &ws,
        &base_ingest_req(&ws, &out_dir, bound_lp, Some("v_bound")),
    )?;
    let bound_f = bound_env
        .findings
        .iter()
        .find(|f| f.code == "tla_bound_exceeded")
        .ok_or("missing tla_bound_exceeded")?;
    assert_eq!(bound_f.locations.len(), 2);
    assert_eq!(bound_f.locations[0].line_start, 3);
    assert_eq!(bound_f.locations[1].line_start, 5);
    assert_eq!(bound_f.locations[1].line_end, 7);
    Ok(())
}

#[test]
fn issue7045_export_retains_observed_facts_after_workspace_change() -> TRes {
    let ws = common::TempWs::new("7045_exp_facts")?;
    write_standard_ws(&ws, BASE_SCHEMA, BASE_LAW, BASE_MAP)?;
    let ir0 = load_ir(&ws)?;
    let out_dir = ws.root.join("tla_out");
    let (exp_env, _) = exec_export(
        &ir0,
        Some(&ws.state_dir()),
        &default_export_req("SafeRules", out_dir, &[("bal", 0, 12)], &[("inc.d", 1, 4)]),
    )?;
    let exp_h = exp_env.handle.as_deref().ok_or("missing export handle")?;

    // ワークスペースの ArchMap を変更して ir_digest を変える
    ws.write("maps/m.archmap", &BASE_MAP.replace("bal = 5;", "bal = 6;"))?;
    let ir1 = load_ir(&ws)?;
    assert_ne!(ir0.ir_digest, ir1.ir_digest);

    // 保存済み EvidenceDoc に observed_facts が保持されていること
    let ev = load_evidence(&ws.state_dir(), exp_h)?;
    let WireJson::Obj(obj) = &ev.inputs else {
        return Err("expected inputs object".into());
    };
    let Some(WireJson::Arr(facts)) = obj.get("observed_facts") else {
        return Err("missing observed_facts in export EvidenceDoc".into());
    };
    assert!(!facts.is_empty(), "export observed_facts must be non-empty");
    let total = obj
        .get("observed_facts_total")
        .and_then(|v| match v {
            WireJson::Nat(n) => Some(*n),
            _ => None,
        })
        .unwrap_or(0);
    assert!(total >= 1);
    Ok(())
}
