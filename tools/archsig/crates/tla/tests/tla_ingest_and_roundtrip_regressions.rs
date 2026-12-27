//! TLA+ export/ingest 往復・ハンドル整合・TLC ログ解析・ロック衝突保護の回帰テスト。

use crate::common;
use crate::common::TRes;
use crate::common::TempWs;
use crate::common::assert_exit_err;
use crate::common::base_ingest_req;
use crate::common::default_export_req;
use crate::common::exec_export;
use crate::common::load_ir;
use crate::common::write_standard_ws;
use archsig_common::control::Control;
use archsig_compiler::CompileCtx;
use archsig_compiler::VerifyRequest;
use archsig_compiler::compile_and_run_verify;
use archsig_ir::EvidenceDoc;
use archsig_ir::FindingKind;
use archsig_ir::NextAction;
use archsig_ir::OriginKind;
use archsig_ir::ResponseEnvelope;
use archsig_ir::Severity;
use archsig_ir::SourceFreshness;
use archsig_ir::UnifiedIr;
use archsig_ir::Verdict;
use archsig_ir::WireJson;
use archsig_ir::lower_bundle;
use archsig_ir::store::HandleRef;
use archsig_ir::store::load_evidence;
use archsig_ir::store::load_handle_checked;
use archsig_lang::check::load_workspace;
use archsig_lang::lock::check_lock;
use archsig_lang::parser::lock::parse_lock_file;
use archsig_lang::span::SourceFile;
use archsig_tla::IntBound;
use archsig_tla::TlaExportRequest;
use archsig_tla::TlaIngestRequest;
use archsig_tla::TlaOutOptions;
use archsig_tla::parse_tlc_log;
use archsig_tla::run_tla_ingest;
use std::collections::BTreeMap;
use std::collections::BTreeSet;
use std::fs;
use std::path::Path;
use std::path::PathBuf;

// --- merged from issue6913_tla_regressions ---

fn env_next_actions_have(env: &ResponseEnvelope, needle: &str) -> bool {
    env.next_actions.iter().any(|na| match na {
        NextAction::RunTla { command, .. } | NextAction::RunCommand { command, .. } => {
            command.contains(needle)
        }
        _ => false,
    })
}

#[test]
fn tla_ingest_allows_workspace_dir_under_separate_root_and_rejects_external_or_symlink() -> TRes {
    let base = TempWs::new("tla_sep_root")?;
    base.write("app/src/main.rs", "pub fn ok() {}\n")?;
    base.write(
        "archsig/archsig.workspace",
        "workspace SepRoot {\n  root \"../app\";\n  schemas [\"schemas/s.atoms\"];\n  laws [\"laws/l.law\"];\n  maps [\"maps/m.archmap\"];\n}\n",
    )?;
    base.write(
        "archsig/schemas/s.atoms",
        "schema S version 1 {\n  entity Box {\n    n: Z \"num\";\n  }\n}\n",
    )?;
    base.write(
        "archsig/laws/l.law",
        "law L using S {\n  invariant required ok(b: Box) { b.n <= 2 }\n  operation inc(b: Box) when b.n < 5 {\n    b.n' = b.n + 1;\n  }\n}\n",
    )?;
    base.write("archsig/maps/m.archmap", "archmap M using S {\n  origin seed_o observed via static_analysis @ \"src/main.rs:1-1\";\n  snapshot seed by seed_o {\n    subject b: Box by seed_o {\n      n = 0;\n    }\n  }\n}\n")?;

    let ws_path = base.root.join("archsig/archsig.workspace");
    let app_root = base.root.join("app");
    let ws_dir = base.root.join("archsig");
    let checked = load_workspace(&ws_path)?;
    let ir = lower_bundle(&checked, Some(&app_root))?;

    let out_dir = ws_dir.join(".archsig/tla/run1");
    let mut bounds = BTreeMap::new();
    bounds.insert("n".to_owned(), IntBound { min: 0, max: 5 });
    let export_req = TlaExportRequest {
        law_module: "L".to_owned(),
        bounds,
        out_dir: out_dir.clone(),
        out_opts: TlaOutOptions {
            create_parents: true,
            overwrite: true,
            no_fsync: true,
        },
        target_map_path: Some("maps/m.archmap".to_owned()),
        ..TlaExportRequest::default()
    };
    let (exp_env, _) = exec_export(&ir, Some(&ws_dir.join(".archsig/state")), &export_req)?;
    assert!(env_next_actions_have(&exp_env, "--map"));
    assert!(env_next_actions_have(&exp_env, "maps/m.archmap"));

    let tlc_log = out_dir.join("tlc.log");
    fs::write(
        &tlc_log,
        concat!(
            "TLC2 Version 2.18 of Day Month 20?? (rev: abcdef0)\n",
            "Parsing file /tmp/L_seed.tla\n",
            "Error: Invariant Inv_ok is violated.\n",
            "State 1: <Initial predicate>\n",
            "/\\ n = 2\n",
            "State 2: <Action_inc line 10, col 3 to line 12, col 20 of module L_seed>\n",
            "/\\ n = 3\n",
            "18 states generated, 10 distinct states found, 0 states left on queue.\nFinished in 00s at (2026-12-27 00:00:00)\n",
            "The depth of the complete state graph search is 2.\nFinished in 00s at (2026-12-27 00:00:00)\n",
            "Finished in 00s at (2026-12-07 00:00:00)\n"
        ),
    )?;

    let ingest_req = archsig_tla::TlaIngestRequest {
        mapping_path: out_dir.join("tla-mapping.json"),
        tlc_log_path: tlc_log,
        map_path: ws_dir.join("maps/m.archmap"),
        workspace_path: Some(ws_path.clone()),
        root_dir: Some(app_root),
        state_dir: Some(ws_dir.join(".archsig/state")),
        snapshot_id: Some("tlc_counter".to_owned()),
        record_entity: None,
        record_subject: None,
        out_opts: TlaOutOptions {
            create_parents: true,
            overwrite: true,
            no_fsync: true,
        },
        limits: std::collections::BTreeMap::new(),
        no_root: false,
        max_file_bytes: 0,
        source_freshness: archsig_ir::SourceFreshness::Fresh,
    };

    let ctrl = Control::unlimited();
    let (ing_env, _) = run_tla_ingest(&ingest_req, &ctrl)?;
    assert_eq!(ing_env.verdict, Verdict::Refuted);

    // ワークスペース外にあるファイルを指定した場合は引き続き path_outside_root (exit 65)
    let external_dir = TempWs::new("tla_external_bad")?;
    external_dir.write(
        "ext.log",
        concat!(
            "TLC2 Version 2.18 of Day Month 20?? (rev: abcdef0)\n",
            "Parsing file /tmp/L_seed.tla\n",
            "Model checking completed. No error has been found.\n",
            "1 states generated, 1 distinct states found, 0 states left on queue.\nFinished in 00s at (2026-12-27 00:00:00)\n",
            "The depth of the complete state graph search is 0.\nFinished in 00s at (2026-12-27 00:00:00)\n",
            "Finished in 00s at (2026-12-07 00:00:00)\n"
        ),
    )?;
    let mut bad_req = ingest_req.clone();
    bad_req.tlc_log_path = external_dir.root.join("ext.log");
    let err_ext = assert_exit_err(run_tla_ingest(&bad_req, &ctrl), 65, "external tlc log")?;
    assert_eq!(err_ext.code, "path_outside_root");

    // ワークスペース内へのシンボリックリンク脱出も引き続き拒否
    #[cfg(unix)]
    {
        use std::os::unix::fs::symlink;
        let sym_log = out_dir.join("sym.log");
        symlink(external_dir.root.join("ext.log"), &sym_log)?;
        let mut sym_req = ingest_req;
        sym_req.tlc_log_path = sym_log;
        let err_sym = assert_exit_err(run_tla_ingest(&sym_req, &ctrl), 65, "symlink tlc log")?;
        assert!(err_sym.code == "symlink_rejected" || err_sym.code == "path_outside_root");
    }

    // root 外パスに対する無効な `@` アンカーは書かれず、`note` に記録されるため check_lock は鮮度を壊さない
    let updated_map = fs::read_to_string(ws_dir.join("maps/m.archmap"))?;
    assert!(updated_map.contains("tlc_log=.archsig/tla/run1/tlc.log"));
    let reloaded = load_workspace(&ws_path)?;
    let lrep = check_lock(&ws_path, &reloaded)?;
    assert!(
        !lrep.has_drift_on_locked(),
        "unexpected lock drift: {lrep:?}"
    );
    Ok(())
}

#[test]
fn tla_export_nullary_data_enum_annotation_view_and_ingest_roundtrip() -> TRes {
    let ws = TempWs::new("tla_enum_view")?;
    write_standard_ws(
        &ws,
        r#"schema OrderSchema version 1 {
  data OrderStatus {
    Pending "awaiting payment";
    Paid "paid order";
    Shipped "shipped order";
  }
  entity Order {
    status: OrderStatus "current status";
    total: Z "order total";
  }
}
"#,
        r#"law OrderLaw using OrderSchema {
  view double_val(v: Z) : Z = v + v;

  view effective_total(o: Order) : Z =
    if o.status == OrderStatus.Pending then (0 : Z) else double_val(double_val(o.total));

  invariant required shipped_has_total(o: Order) {
    o.status != OrderStatus.Shipped or effective_total(o) > 0
  }

  operation pay(o: Order) when o.status == OrderStatus.Pending and o.total >= (0 : Z) {
    o.status' = OrderStatus.Paid;
  }

  operation ship_unpaid(o: Order) when o.status == OrderStatus.Paid {
    o.status' = OrderStatus.Shipped;
    o.total' = (0 : Z);
  }
}
"#,
        "archmap M using OrderSchema {\n  origin seed_o observed via static_analysis @ \"src/seed.rs:1-1\";\n  snapshot seed by seed_o {\n    subject o: Order by seed_o {\n      status = OrderStatus.Pending;\n      total = 5;\n    }\n  }\n}\n",
    )?;

    let ir = load_ir(&ws)?;
    let out_dir: PathBuf = ws.root.join(".archsig/tla/enum_run");
    let req = default_export_req("OrderLaw", out_dir.clone(), &[("total", 0, 10)], &[]);
    let (exp_env, _) = exec_export(&ir, Some(&ws.state_dir()), &req)?;
    assert_eq!(exp_env.verdict, Verdict::Established);

    let tla_src = fs::read_to_string(out_dir.join("OrderLaw_seed.tla"))?;
    assert!(tla_src.contains("{\"Pending\", \"Paid\", \"Shipped\"}"));
    // 非再帰のネストされた view 呼出し `double_val(double_val(o.total))` が静的展開されていること
    assert!(
        tla_src.contains("((total) + (total))"),
        "expected expanded nested double_val in tla_src:\n{tla_src}"
    );
    let mapping_src = fs::read_to_string(out_dir.join("tla-mapping.json"))?;
    let compact: String = mapping_src.chars().filter(|c| !c.is_whitespace()).collect();
    assert!(
        compact.contains("\"variants\":[\"Pending\",\"Paid\",\"Shipped\"]"),
        "mapping={mapping_src}"
    );

    // 反例トレース (Ctor 文字列値) の ingest 往復と検査パス
    let tlc_log = out_dir.join("tlc.log");
    fs::write(
        &tlc_log,
        concat!(
            "TLC2 Version 2.18 of Day Month 20?? (rev: abcdef0)\n",
            "Parsing file /tmp/OrderLaw_seed.tla\n",
            "Error: Invariant Inv_shipped_has_total is violated.\n",
            "State 1: <Initial predicate>\n",
            "/\\ status = \"Paid\"\n",
            "/\\ total = 5\n",
            "State 2: <Action_ship_unpaid line 20, col 3 to line 22, col 25 of module OrderLaw_seed>\n",
            "/\\ status = \"Shipped\"\n",
            "/\\ total = 0\n",
            "18 states generated, 10 distinct states found, 0 states left on queue.\nFinished in 00s at (2026-12-27 00:00:00)\n",
            "The depth of the complete state graph search is 2.\nFinished in 00s at (2026-12-27 00:00:00)\n",
            "Finished in 00s at (2026-12-07 00:00:00)\n"
        ),
    )?;
    let ing_req = base_ingest_req(&ws, &out_dir, tlc_log, Some("s_enum"));
    let ctrl = Control::unlimited();
    let (ing_env, _) = run_tla_ingest(&ing_req, &ctrl)?;
    assert_eq!(ing_env.verdict, Verdict::Refuted);

    let map_after = fs::read_to_string(ws.map_path())?;
    assert!(map_after.contains("OrderSchema.OrderStatus.Shipped"));
    // 再読込して Schema 型検査に通ることを確認
    let _reloaded_ir = load_ir(&ws)?;

    // 非対応型注釈 `(1 : Q)` を含む式は exit 69 で fail-closed 拒否されること
    let ws_bad_ann = TempWs::new("tla_bad_ann_q")?;
    write_standard_ws(
        &ws_bad_ann,
        "schema S version 1 {\n  entity E {\n    x: Z \"val\";\n  }\n}\n",
        "law BadQ using S {\n  invariant required q_ok(e: E) { (1 : Q) + (2 : Q) == (3 : Q) and e.x >= 0 }\n  operation inc(e: E) when e.x < 2 {\n    e.x' = e.x + 1;\n  }\n}\n",
        "archmap M using S {\n  origin seed_o observed via static_analysis @ \"src/seed.rs:1-1\";\n  snapshot seed by seed_o {\n    subject e: E by seed_o {\n      x = 0;\n    }\n  }\n}\n",
    )?;
    let bad_ir = load_ir(&ws_bad_ann)?;
    let bad_req = default_export_req(
        "BadQ",
        ws_bad_ann.root.join(".archsig/tla/bad_q"),
        &[("x", 0, 2)],
        &[],
    );
    let err_q = assert_exit_err(
        archsig_tla::run_tla_export(
            archsig_tla::TlaExportCtx {
                ir: &bad_ir,
                state_dir: Some(&ws_bad_ann.state_dir()),
                control: &ctrl,
                source_freshness: archsig_ir::SourceFreshness::Fresh,
            },
            &bad_req,
        ),
        69,
        "(1 : Q) annotation",
    )?;
    assert_eq!(err_q.code, "unsupported_expr");
    Ok(())
}

#[test]
fn tla_export_default_check_deadlock_and_runnable_next_actions() -> TRes {
    let ws = TempWs::new("tla_defaults")?;
    write_standard_ws(
        &ws,
        "schema S version 1 {\n  entity E {\n    x: Z \"val\";\n  }\n}\n",
        "law L using S {\n  invariant required ok(e: E) { e.x >= 0 }\n  operation bump(e: E) when e.x < 3 {\n    e.x' = e.x + 1;\n  }\n}\n",
        "archmap M using S {\n  origin seed_o observed via static_analysis @ \"src/seed.rs:1-1\";\n  snapshot seed by seed_o {\n    subject e: E by seed_o {\n      x = 0;\n    }\n  }\n}\n",
    )?;
    let ir = load_ir(&ws)?;
    let mut req = default_export_req(
        "L",
        ws.root.join(".archsig/tla/default_dl"),
        &[("x", 0, 3)],
        &[],
    );
    req.target_map_path = Some("maps/m.archmap".to_owned());
    assert!(req.check_deadlock);
    let (env, _) = exec_export(&ir, Some(&ws.state_dir()), &req)?;
    let cfg = fs::read_to_string(ws.root.join(".archsig/tla/default_dl/L_seed.cfg"))?;
    assert!(cfg.contains("CHECK_DEADLOCK TRUE"));
    assert!(env_next_actions_have(&env, "--map maps/m.archmap"));
    Ok(())
}

// --- merged from issue7045_tla_bridge_regressions ---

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
Finished in 00s at (2026-12-27 00:00:00)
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
Finished in 00s at (2026-12-27 00:00:00)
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
        "TLC2 Version 2.18\nParsing file /tmp/BucketRules_v0.tla\nModel checking completed. No error has been found.\n2 states generated, 2 distinct states found, 0 states left on queue.\nThe depth of the complete state graph search is 1.\nFinished in 00s at (2026-12-27 00:00:00)\n",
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
Finished in 00s at (2026-12-27 00:00:00)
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
Finished in 00s at (2026-12-27 00:00:00)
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
Finished in 00s at (2026-12-27 00:00:00)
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
Finished in 00s at (2026-12-27 00:00:00)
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
        "TLC2 Version 2.18\nParsing file /tmp/SafeRules_v0.tla\nModel checking completed. No error has been found.\n4 states generated, 2 distinct states found, 0 states left on queue.\nThe depth of the complete state graph search is 1.\nFinished in 00s at (2026-12-27 00:00:00)\n",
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
Finished in 00s at (2026-12-27 00:00:00)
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
Finished in 00s at (2026-12-27 00:00:00)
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
        "TLC2 Version 2.18\nParsing file /tmp/SafeRules_v0.tla\nError: Deadlock reached.\nError: The behavior up to this point is:\nState 1: <Initial predicate>\n/\\ bal = 5\n/\\ open = FALSE\n\n4 states generated, 2 distinct states found, 0 states left on queue.\nFinished in 00s at (2026-12-27 00:00:00)\n",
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
        "TLC2 Version 2.18\nParsing file /tmp/SafeRules_v0.tla\nError: Invariant TypeOK is violated.\nError: The behavior up to this point is:\nState 1: <Initial predicate>\n/\\ bal = 13\n/\\ open = TRUE\n\n4 states generated, 2 distinct states found, 0 states left on queue.\nFinished in 00s at (2026-12-27 00:00:00)\n",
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

#[test]
fn issue8531_ingest_rejects_tampered_mapping_digests() -> TRes {
    let ws = common::TempWs::new("8531_tamper")?;
    write_standard_ws(&ws, BASE_SCHEMA, BASE_LAW, BASE_MAP)?;
    archsig_lang::lock::update_lock_safe(&ws.ws_path())?;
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

    let log_path = out_dir.join("tlc.log");
    fs::write(
        &log_path,
        "TLC2 Version 2.18\nParsing file /tmp/SafeRules_v0.tla\nModel checking completed. No error has been found.\n10 states generated, 5 distinct states found, 0 states left on queue.\nThe depth of the complete state graph search is 3.\nFinished in 00s at (2026-12-27 00:00:00)\n",
    )?;
    let mapping_path = out_dir.join("tla-mapping.json");
    let orig_mapping = fs::read_to_string(&mapping_path)?;
    let orig_archmap = fs::read_to_string(ws.root.join("maps/m.archmap"))?;
    let orig_lock = fs::read_to_string(ws.root.join("archsig.lock"))?;
    let fake_digest = format!("sha256:{}", "0".repeat(64));

    for key in [
        "law_model_digest",
        "archmap_model_digest",
        "tla_bytes_digest",
        "cfg_bytes_digest",
    ] {
        let key_pat = format!("\"{key}\"");
        let key_pos = orig_mapping
            .find(&key_pat)
            .ok_or_else(|| format!("missing key {key} in tla-mapping.json"))?
            + key_pat.len();
        let val_quote = orig_mapping[key_pos..]
            .find("\"sha256:")
            .ok_or_else(|| format!("missing sha256 value for {key}"))?
            + key_pos
            + 1;
        let end = orig_mapping[val_quote..]
            .find('"')
            .ok_or("unterminated digest string")?
            + val_quote;
        let mut tampered = orig_mapping.clone();
        tampered.replace_range(val_quote..end, &fake_digest);
        fs::write(&mapping_path, &tampered)?;

        let req = base_ingest_req(&ws, &out_dir, log_path.clone(), Some("v_tampered"));
        let err = assert_exit_err(
            run_tla_ingest(&req, &Control::unlimited()),
            65,
            &format!("tampered {key}"),
        )?;
        assert_eq!(err.code, "mapping_digest_mismatch", "key={key}");
        assert_eq!(
            fs::read_to_string(ws.root.join("maps/m.archmap"))?,
            orig_archmap,
            ".archmap must not be mutated on tampered {key}"
        );
        assert_eq!(
            fs::read_to_string(ws.root.join("archsig.lock"))?,
            orig_lock,
            "archsig.lock must not be mutated on tampered {key}"
        );
    }

    // 元のマッピングに戻せば正常に還流できること
    fs::write(&mapping_path, &orig_mapping)?;
    let (ok_env, _) = exec_ingest(
        &ws,
        &base_ingest_req(&ws, &out_dir, log_path, Some("v_valid")),
    )?;
    assert_eq!(ok_env.exit_code, 0);
    Ok(())
}
