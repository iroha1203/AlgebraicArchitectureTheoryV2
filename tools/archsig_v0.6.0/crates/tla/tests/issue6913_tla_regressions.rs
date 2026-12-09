//! Issue #6913 TLA+ ハブ回帰テスト:
//! - Area 4:
//!   1. `workspace.root` と分離されたワークスペース dir 配下の `tla-mapping.json` / TLC ログを `tla ingest` が受理し、
//!      workspace 外 / シンボリックリンクは引き続き exit 65 で拒否すること
//!   2. 有限直和 `data` enum（nullary constructors）+ `(0 : Z)` 型注釈 + 非再帰 `view` の export/ingest 往復
//!   3. デフォルト `CHECK_DEADLOCK TRUE` および `next_actions` の実行可能コマンドテンプレート

use crate::common;

use archsig_common::control::Control;
use archsig_ir::{NextAction, ResponseEnvelope, Verdict, lower_bundle};
use archsig_lang::check::load_workspace;
use archsig_lang::lock::check_lock;
use archsig_tla::{IntBound, TlaExportRequest, TlaOutOptions, run_tla_ingest};
use common::{
    TRes, TempWs, assert_exit_err, base_ingest_req, default_export_req, exec_export, load_ir,
    write_standard_ws,
};
use std::collections::BTreeMap;
use std::fs;
use std::path::PathBuf;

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
            "18 states generated, 10 distinct states found, 0 states left on queue.\n",
            "The depth of the complete state graph search is 2.\n",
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
            "1 states generated, 1 distinct states found, 0 states left on queue.\n",
            "The depth of the complete state graph search is 0.\n",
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
            "18 states generated, 10 distinct states found, 0 states left on queue.\n",
            "The depth of the complete state graph search is 2.\n",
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
