//! `$tool-review` 指摘 1〜4 および残余観察項目の回帰・fail-closed テスト。

use crate::common;

use archsig_common::canonical::sha256_digest;
use archsig_common::control::Control;
use archsig_compiler::CompileCtx;
use archsig_compiler::{SolveRequest, compile_and_run_solve};
use archsig_ir::store::{StoredHandle, load_handle_checked, save_handle};
use archsig_ir::{HandleRef, IrResult, SourceFreshness, Verdict, WireJson};
use archsig_lang::parser::lock::parse_lock_file;
use archsig_lang::span::SourceFile;
use archsig_tla::{
    TlaExportCtx, TlaExportRequest, TlaIngestRequest, run_tla_export, run_tla_ingest,
};
use common::{
    TRes, assert_exit_err, base_ingest_req, default_export_req, exec_export, load_ir,
    write_standard_ws,
};
use std::collections::BTreeMap;
use std::fs;

const SCHEMA: &str = r#"
schema S version 1 {
  entity Acct "acct" {
    bal: Z "balance";
    open: Bool "open";
  }
}
"#;

const LAW: &str = r#"
law Rules using S {
  invariant required cap(a: Acct) { a.bal <= 10 }
  operation step_p(a: Acct, flag: Bool, d: Z) when flag and d >= 1 {
    a.bal' = a.bal + d;
  }
}
"#;

const MAP_OBS: &str = r#"
archmap M using S {
  origin o0 observed via static_analysis @ "src/seed.rs:1";
  snapshot v0 by o0 {
    subject s_a: Acct { bal = 5; open = true; }
  }
}
"#;

fn try_export(ir: &archsig_ir::UnifiedIr, req: &TlaExportRequest) -> IrResult<()> {
    run_tla_export(
        TlaExportCtx {
            ir,
            state_dir: None,
            control: &Control::unlimited(),
            source_freshness: SourceFreshness::Fresh,
        },
        req,
    )?;
    Ok(())
}

fn try_ingest(req: &TlaIngestRequest) -> IrResult<()> {
    run_tla_ingest(req, &Control::unlimited())?;
    Ok(())
}

#[test]
fn finding1_root_override_updates_lock_with_custom_root_digest() -> TRes {
    let ws = common::TempWs::new("f1_root")?;
    ws.write("other_repo/src/seed.rs", "fn other() {}\n")?;
    ws.write("custom_root/src/seed.rs", "fn custom() {}\n")?;
    // workspace.root は "other_repo" を指すが、ingest は `--root` 側を優先する
    ws.write(
        "archsig.workspace",
        "workspace T {\n  root \"other_repo\";\n  schemas [\"schemas/s.atoms\"];\n  laws [\"laws/l.law\"];\n  maps [\"maps/m.archmap\"];\n}\n",
    )?;
    ws.write("schemas/s.atoms", SCHEMA)?;
    ws.write("laws/l.law", LAW)?;
    ws.write("maps/m.archmap", MAP_OBS)?;
    let ir = load_ir(&ws)?;

    let custom_root = ws.root.join("custom_root");
    let out_dir = custom_root.join("tla_out");
    exec_export(
        &ir,
        None,
        &default_export_req(
            "Rules",
            out_dir.clone(),
            &[("bal", 0, 12)],
            &[("step_p.d", 1, 2)],
        ),
    )?;
    let log_text = "TLC2 Version 2.18\nParsing file /tmp/Rules_v0.tla\nModel checking completed. No error has been found.\n6 states generated, 3 distinct states found, 0 states left on queue.\nThe depth of the complete state graph search is 1.\nFinished in 00s at (2026-12-27 00:00:00)\n";
    let custom_log = custom_root.join("tla_out/tlc.log");
    fs::write(&custom_log, log_text)?;

    let mut req = base_ingest_req(&ws, &out_dir, custom_log.clone(), Some("s_custom"));
    req.root_dir = Some(custom_root.clone());
    // 既存の lock に対して anchor 追加経路を通すため、custom_root 基準の seed lock を作る
    let bundle = archsig_lang::check::load_workspace(&ws.ws_path())?;
    let init_lock = archsig_lang::lock::build_full_lock(&custom_root, &bundle)?;
    archsig_lang::lock::write_lock_atomic(&ws.root.join("archsig.lock"), &init_lock)?;

    run_tla_ingest(&req, &Control::unlimited())?;
    let lock_txt = fs::read_to_string(ws.root.join("archsig.lock"))?;
    let lock_ast = parse_lock_file(&SourceFile::new(0, "archsig.lock".to_owned(), lock_txt))?;
    let entry = lock_ast
        .sources
        .iter()
        .find(|s| s.path == "tla_out/tlc.log")
        .ok_or("missing custom_root tlc.log entry in archsig.lock")?;
    assert_eq!(entry.digest, sha256_digest(log_text.as_bytes()));
    Ok(())
}

#[test]
fn finding2_standalone_ingest_checks_origin_mode_cross_mod_dup_lock_base_and_record_subject() -> TRes
{
    let ws = common::TempWs::new("f2_standalone")?;
    let dual_map = r#"
archmap M1 using S {
  origin o_obs observed via static_analysis @ "src/seed.rs:1";
  origin o_spec specification via human_adopted note "spec";
  snapshot v_obs by o_obs { subject s_a: Acct { bal = 5; open = true; } }
  snapshot v_spec by o_spec { subject s_b: Acct { bal = 5; open = true; } }
}
archmap M2 using S {
  origin o2 specification via human_adopted note "m2";
  snapshot taken_in_m2 by o2 { subject s_c: Acct { bal = 5; open = true; } }
}
"#;
    write_standard_ws(&ws, SCHEMA, LAW, dual_map)?;
    let ir = load_ir(&ws)?;
    let ok_log = ws.write(
        "ok.log",
        "TLC2 Version 2.18\nParsing file /tmp/Rules_v_spec.tla\nModel checking completed. No error has been found.\n4 states generated, 2 distinct states found, 0 states left on queue.\nThe depth of the complete state graph search is 1.\nFinished in 00s at (2026-12-27 00:00:00)\n",
    )?;

    // (A1) specification スナップショットに対して tampered mapping (`source_origin_mode: proposed`) で workspace 無し取込 -> exit 65
    let out_spec = ws.root.join("out_spec");
    let mut exp_spec = default_export_req(
        "Rules",
        out_spec.clone(),
        &[("bal", 0, 12)],
        &[("step_p.d", 1, 2)],
    );
    exp_spec.snapshot = Some("v_spec".to_owned());
    exec_export(&ir, None, &exp_spec)?;
    let m_spec = fs::read_to_string(out_spec.join("tla-mapping.json"))?;
    let bad_prop = ws.write(
        "out_spec/tamper_prop.json",
        &m_spec.replace(
            "\"source_origin_mode\": \"specification\"",
            "\"source_origin_mode\": \"proposed\"",
        ),
    )?;
    let mut r1 = base_ingest_req(&ws, &out_spec, ok_log.clone(), Some("s_bad_p"));
    r1.workspace_path = None;
    r1.mapping_path = bad_prop;
    let err1 = assert_exit_err(try_ingest(&r1), 65, "proposed extends specification")?;
    assert!(
        matches!(
            err1.code.as_str(),
            "mapping_digest_mismatch" | "origin_mode_mismatch"
        ),
        "unexpected err1.code={}",
        err1.code
    );

    // (A2) observed スナップショットに対して tampered mapping (`source_origin_mode: specification`) -> exit 65
    let out_obs = ws.root.join("out_obs");
    let mut exp_obs = default_export_req(
        "Rules",
        out_obs.clone(),
        &[("bal", 0, 12)],
        &[("step_p.d", 1, 2)],
    );
    exp_obs.snapshot = Some("v_obs".to_owned());
    exec_export(&ir, None, &exp_obs)?;
    let m_obs = fs::read_to_string(out_obs.join("tla-mapping.json"))?;
    let bad_spec = ws.write(
        "out_obs/tamper_spec.json",
        &m_obs.replace(
            "\"source_origin_mode\": \"observed\"",
            "\"source_origin_mode\": \"specification\"",
        ),
    )?;
    let ok_obs_log = ws.write(
        "ok_obs.log",
        "TLC2 Version 2.18\nParsing file /tmp/Rules_v_obs.tla\nModel checking completed. No error has been found.\n4 states generated, 2 distinct states found, 0 states left on queue.\nThe depth of the complete state graph search is 1.\nFinished in 00s at (2026-12-27 00:00:00)\n",
    )?;
    let mut r2 = base_ingest_req(&ws, &out_obs, ok_obs_log.clone(), Some("s_bad_s"));
    r2.workspace_path = None;
    r2.mapping_path = bad_spec;
    let err2 = assert_exit_err(try_ingest(&r2), 65, "specification extends observed")?;
    assert!(
        matches!(
            err2.code.as_str(),
            "mapping_digest_mismatch" | "origin_mode_mismatch"
        ),
        "unexpected err2.code={}",
        err2.code
    );

    // (A3) 別 archmap モジュール M2 既存 snapshot 名との重複 -> exit 65
    let mut r3 = base_ingest_req(&ws, &out_obs, ok_obs_log.clone(), Some("taken_in_m2"));
    r3.workspace_path = None;
    let err3 = assert_exit_err(try_ingest(&r3), 65, "cross-module duplicate snapshot")?;
    assert_eq!(err3.code, "duplicate_snapshot");

    // (B) `--record-subject` 単独指定 (`--record-entity` 無し) -> exit 64
    let mut r_sub_only = base_ingest_req(&ws, &out_obs, ok_obs_log.clone(), Some("s_only_sub"));
    r_sub_only.record_subject = Some("rec_one".to_owned());
    let err4 = assert_exit_err(
        try_ingest(&r_sub_only),
        64,
        "--record-subject without --record-entity",
    )?;
    assert_eq!(err4.code, "missing_record_entity");

    // (A4) workspace_path: None 正常取込時、lock_base は root_dir 優先 (maps/.archsig を作らない)
    let mut r_ok = base_ingest_req(&ws, &out_obs, ok_obs_log, Some("s_standalone_ok"));
    r_ok.workspace_path = None;
    run_tla_ingest(&r_ok, &Control::unlimited())?;
    assert!(!ws.root.join("maps/.archsig").exists());
    assert!(archsig_common::fs::WriteLockGuard::try_acquire(&ws.root).is_ok());
    Ok(())
}

#[test]
fn finding3_unified_dsl_lexical_ident_rejections() -> TRes {
    let ws = common::TempWs::new("f3_idents")?;
    write_standard_ws(&ws, SCHEMA, LAW, MAP_OBS)?;
    let ir = load_ir(&ws)?;
    let out = ws.root.join("out");
    exec_export(
        &ir,
        None,
        &default_export_req(
            "Rules",
            out.clone(),
            &[("bal", 0, 12)],
            &[("step_p.d", 1, 2)],
        ),
    )?;
    let log = ws.write(
        "ok.log",
        "TLC2 Version 2.18\nParsing file /tmp/Rules_v0.tla\nModel checking completed. No error has been found.\n4 states generated, 2 distinct states found, 0 states left on queue.\nThe depth of the complete state graph search is 1.\nFinished in 00s at (2026-12-27 00:00:00)\n",
    )?;

    for bad_snap in ["snap-1", "BadId", "snapshot"] {
        let r = base_ingest_req(&ws, &out, log.clone(), Some(bad_snap));
        assert_exit_err(try_ingest(&r), 65, bad_snap)?;
    }

    let orig_m = fs::read_to_string(out.join("tla-mapping.json"))?;
    for (tag, needle, repl) in [
        ("bad_sub", "\"subject\": \"s_a\"", "\"subject\": \"bad-id\""),
        (
            "bad_ent",
            "\"entity\": \"S.Acct\"",
            "\"entity\": \"s.acct\"",
        ),
        (
            "bad_fld",
            "\"archsig_field\": \"S.Acct.bal\"",
            "\"archsig_field\": \"s.acct.bal\"",
        ),
        (
            "builtin_law",
            "\"law_module\": \"Rules\"",
            "\"law_module\": \"Z\"",
        ),
        (
            "builtin_ent",
            "\"entity\": \"S.Acct\"",
            "\"entity\": \"S.Option\"",
        ),
        (
            "builtin_fld",
            "\"archsig_field\": \"S.Acct.bal\"",
            "\"archsig_field\": \"S.Z.bal\"",
        ),
        (
            "builtin_op",
            "\"archsig_operation\": \"Rules.step_p\"",
            "\"archsig_operation\": \"Map.inc\"",
        ),
        (
            "builtin_inv",
            "\"archsig_invariant\": \"Rules.cap\"",
            "\"archsig_invariant\": \"Bool.cap\"",
        ),
    ] {
        let p = ws.write(&format!("out/{tag}.json"), &orig_m.replace(needle, repl))?;
        let mut r = base_ingest_req(&ws, &out, log.clone(), Some(&format!("ok_{tag}")));
        r.mapping_path = p;
        assert_exit_err(try_ingest(&r), 65, tag)?;
    }

    // --record-entity で組み込み型名も拒否
    for bad_ent in ["Z", "S.Bool"] {
        let mut r = base_ingest_req(&ws, &out, log.clone(), Some("rec_builtin"));
        r.record_entity = Some(bad_ent.to_owned());
        let err = assert_exit_err(try_ingest(&r), 65, bad_ent)?;
        assert_eq!(err.code, "invalid_record_entity");
    }

    // Finding B: workspace_path: None 経路での mapping.subject / <subject>_ce の結論注入拒否
    let inj_m = ws.write(
        "out/inj_sub.json",
        &orig_m.replace("\"subject\": \"s_a\"", "\"subject\": \"is_violation_item\""),
    )?;
    let mut r_inj = base_ingest_req(&ws, &out, log, Some("ok_inj"));
    r_inj.workspace_path = None;
    r_inj.mapping_path = inj_m;
    let err_inj = assert_exit_err(try_ingest(&r_inj), 65, "mapping conclusion injection")?;
    assert_eq!(err_inj.code, "conclusion_injection");
    Ok(())
}

#[cfg(unix)]
#[test]
fn finding4_and_residuals_symlinks_mixed_handle_and_bad_bounds_logs() -> TRes {
    let ws = common::TempWs::new("f4_res")?;
    write_standard_ws(&ws, SCHEMA, LAW, MAP_OBS)?;
    let ir = load_ir(&ws)?;

    // Residual: --param on Bool / min > max on --bound and --param
    let r_bool_p = default_export_req(
        "Rules",
        ws.root.join("o_bp"),
        &[("bal", 0, 12)],
        &[("step_p.d", 1, 2), ("step_p.flag", 0, 1)],
    );
    assert_exit_err(try_export(&ir, &r_bool_p), 65, "--param on Bool")?;

    let r_minmax_b = default_export_req(
        "Rules",
        ws.root.join("o_mmb"),
        &[("bal", 10, 2)],
        &[("step_p.d", 1, 2)],
    );
    assert_exit_err(try_export(&ir, &r_minmax_b), 65, "min > max --bound")?;

    let r_minmax_p = default_export_req(
        "Rules",
        ws.root.join("o_mmp"),
        &[("bal", 0, 12)],
        &[("step_p.d", 5, 1)],
    );
    assert_exit_err(try_export(&ir, &r_minmax_p), 65, "min > max --param")?;

    let out = ws.root.join("out");
    exec_export(
        &ir,
        None,
        &default_export_req(
            "Rules",
            out.clone(),
            &[("bal", 0, 12)],
            &[("step_p.d", 1, 2)],
        ),
    )?;

    // Residual logs: unknown Error line, missing module header, mixed pass+error
    for (tag, txt) in [
        (
            "unk_err",
            "TLC2 Version 2.18\nParsing file /tmp/Rules_v0.tla\nError: Something unexpected happened.\n",
        ),
        (
            "no_mod",
            "TLC2 Version 2.18\nModel checking completed. No error has been found.\n4 states generated, 2 distinct states found, 0 states left on queue.\nThe depth of the complete state graph search is 1.\nFinished in 00s at (2026-12-27 00:00:00)\n",
        ),
        (
            "mixed",
            "TLC2 Version 2.18\nParsing file /tmp/Rules_v0.tla\nModel checking completed. No error has been found.\nError: Deadlock reached.\n4 states generated, 2 distinct states found, 0 states left on queue.\nThe depth of the complete state graph search is 1.\nFinished in 00s at (2026-12-27 00:00:00)\n",
        ),
    ] {
        let lp = ws.write(&format!("out/{tag}.log"), txt)?;
        let r = base_ingest_req(&ws, &out, lp, Some(&format!("r_{tag}")));
        assert_exit_err(try_ingest(&r), 65, tag)?;
    }

    // Residual: symlink `--tlc-log` input to `tla ingest`
    let real_log = ws.write(
        "out/real.log",
        "TLC2 Version 2.18\nParsing file /tmp/Rules_v0.tla\nModel checking completed. No error has been found.\n4 states generated, 2 distinct states found, 0 states left on queue.\nThe depth of the complete state graph search is 1.\nFinished in 00s at (2026-12-27 00:00:00)\n",
    )?;
    let sym_log = ws.root.join("out/sym.log");
    std::os::unix::fs::symlink(&real_log, &sym_log)?;
    let r_sym_log = base_ingest_req(&ws, &out, sym_log, Some("r_sym_log"));
    let err_sl = assert_exit_err(try_ingest(&r_sym_log), 65, "symlink --tlc-log")?;
    assert_eq!(err_sl.code, "symlink_rejected");

    // 末尾スラッシュ付き `--out sym_dir/` も symlink として拒否されること
    let real_out_dir = ws.root.join("real_out_dir");
    fs::create_dir_all(&real_out_dir)?;
    let sym_out_dir = ws.root.join("sym_out_dir");
    std::os::unix::fs::symlink(&real_out_dir, &sym_out_dir)?;
    let slash_path = std::path::PathBuf::from(format!("{}/", sym_out_dir.display()));
    let mut r_slash = default_export_req(
        "Rules",
        slash_path,
        &[("bal", 0, 12)],
        &[("step_p.d", 1, 2)],
    );
    r_slash.out_opts.overwrite = true;
    let err_slash = assert_exit_err(
        try_export(&ir, &r_slash),
        64,
        "trailing slash symlink --out",
    )?;
    assert_eq!(err_slash.code, "invalid_out_dir");

    // Finding 4a: workspace 内の schemas 読込時中間 symlink ディレクトリを拒否
    let sym_ws = common::TempWs::new("f4_sym_ws")?;
    let real_sub = sym_ws.root.join("real_sub");
    fs::create_dir_all(&real_sub)?;
    fs::write(real_sub.join("s.atoms"), SCHEMA)?;
    std::os::unix::fs::symlink(&real_sub, sym_ws.root.join("sym_sub"))?;
    sym_ws.write(
        "archsig.workspace",
        "workspace T {\n  root \".\";\n  schemas [\"sym_sub/s.atoms\"];\n  laws [\"laws/l.law\"];\n  maps [\"maps/m.archmap\"];\n}\n",
    )?;
    sym_ws.write("src/seed.rs", "fn s() {}\n")?;
    sym_ws.write("laws/l.law", LAW)?;
    sym_ws.write("maps/m.archmap", MAP_OBS)?;
    sym_ws.write(
        "out/tla-mapping.json",
        &fs::read_to_string(out.join("tla-mapping.json"))?,
    )?;
    let sym_ws_log = sym_ws.write(
        "out/ws.log",
        "TLC2 Version 2.18\nParsing file /tmp/Rules_v0.tla\nModel checking completed. No error has been found.\n4 states generated, 2 distinct states found, 0 states left on queue.\nThe depth of the complete state graph search is 1.\nFinished in 00s at (2026-12-27 00:00:00)\n",
    )?;
    let r_inter = base_ingest_req(
        &sym_ws,
        &sym_ws.root.join("out"),
        sym_ws_log,
        Some("r_inter"),
    );
    let err_inter = assert_exit_err(try_ingest(&r_inter), 65, "intermediate symlink dir in ws")?;
    assert_eq!(err_inter.code, "symlink_rejected");
    Ok(())
}

#[test]
fn finding4b_on_handle_ignores_unrelated_q_subject_assignment() -> TRes {
    let ws = common::TempWs::new("f4_handle_q")?;
    let schema = r#"
schema S version 1 {
  entity Acct "acct" {
    bal: Z "bal";
  }
  entity Budget "budget" {
    amt: Q "amt";
  }
}
"#;
    let law = r#"
law Combined using S {
  invariant required acct_eq(a: Acct) { a.bal == 10 }
  change fix_acct(a: Acct, da: Z) {
    allow a.bal = a.bal + da;
  }
}
law AcctOnly using S {
  invariant required acct_eq(a: Acct) { a.bal == 10 }
  operation step_a(a: Acct) when a.bal >= 10 {
    a.bal' = a.bal + 1;
  }
}
"#;
    let map = r#"
archmap M using S {
  origin o0 observed via static_analysis @ "src/seed.rs:1";
  snapshot v0 by o0 {
    subject s_a: Acct { bal = 3; }
    subject s_b: Budget { amt = 2; }
  }
}
"#;
    write_standard_ws(&ws, schema, law, map)?;
    let ir = load_ir(&ws)?;
    let ctrl = Control::unlimited();
    let mut bindings = BTreeMap::new();
    bindings.insert("a".to_owned(), ("v0".to_owned(), "s_a".to_owned()));
    let (mut solve_env, _) = compile_and_run_solve(
        &CompileCtx {
            ir: &ir,
            state_dir: Some(&ws.state_dir()),
            control: &ctrl,
            no_cache: true,
            no_fsync: false,
            source_freshness: SourceFreshness::Fresh,
        },
        &SolveRequest {
            change: "Combined.fix_acct".to_owned(),
            snapshot: Some("v0".to_owned()),
            targets: vec!["Combined.acct_eq".to_owned()],
            bindings,
            ..SolveRequest::default()
        },
    )?;
    assert_eq!(
        solve_env.verdict,
        Verdict::Established,
        "summary={}",
        solve_env.summary
    );

    // 同一 candidate の assignments[] に他 subject `s_b` (Q型) の更新が混在しても `AcctOnly` export が通ること
    let base_h = solve_env
        .handle
        .as_deref()
        .ok_or("missing handle")?
        .to_owned();
    let href_parsed = HandleRef::parse(&base_h)?;
    let _loaded = load_handle_checked(&ws.state_dir(), &href_parsed, &ir.ir_digest)?;
    if let Some(cand0) = solve_env.candidates.get_mut(0)
        && let WireJson::Obj(map_obj) = &mut cand0.payload
        && let Some(WireJson::Arr(arr)) = map_obj.get_mut("assignments")
    {
        arr.push(WireJson::obj([
            ("subject", WireJson::Str("s_b".to_owned())),
            ("field", WireJson::Str("amt".to_owned())),
            (
                "value",
                WireJson::obj([
                    ("kind", WireJson::Str("q".to_owned())),
                    ("v", WireJson::Str("5/2".to_owned())),
                ]),
            ),
        ]));
    }
    let mixed_h = "h_slv_mixed0001".to_owned();
    solve_env.handle = Some(mixed_h.clone());
    save_handle(
        &ws.state_dir(),
        &StoredHandle {
            handle: mixed_h.clone(),
            command: "solve".to_owned(),
            ir_digest: ir.ir_digest.clone(),
            envelope: solve_env,
        },
    )?;

    let out = ws.root.join("tla_on_q");
    let mut req = default_export_req("AcctOnly", out.clone(), &[("bal", 0, 20)], &[]);
    req.on_handle = Some(format!("{mixed_h}#0"));
    let (exp_env, _) = exec_export(&ir, Some(&ws.state_dir()), &req)?;
    assert_eq!(exp_env.verdict, Verdict::Established);
    let tla_txt = fs::read_to_string(out.join("AcctOnly_v0.tla"))?;
    assert!(tla_txt.contains("bal = 10"), "tla={tla_txt}");

    // 対象 subject `s_a` 自身が非スカラー (`q`) 割当を持つ候補は fail-closed (exit 69)
    let mut bad_env =
        load_handle_checked(&ws.state_dir(), &HandleRef::parse(&mixed_h)?, &ir.ir_digest)?
            .stored
            .envelope;
    if let Some(cand0) = bad_env.candidates.get_mut(0)
        && let WireJson::Obj(map_obj) = &mut cand0.payload
        && let Some(WireJson::Arr(arr)) = map_obj.get_mut("assignments")
    {
        arr.clear();
        arr.push(WireJson::obj([
            ("subject", WireJson::Str("s_a".to_owned())),
            ("field", WireJson::Str("bal".to_owned())),
            (
                "value",
                WireJson::obj([
                    ("kind", WireJson::Str("q".to_owned())),
                    ("v", WireJson::Str("5/2".to_owned())),
                ]),
            ),
        ]));
    }
    let bad_h = "h_slv_badq0001".to_owned();
    bad_env.handle = Some(bad_h.clone());
    save_handle(
        &ws.state_dir(),
        &StoredHandle {
            handle: bad_h.clone(),
            command: "solve".to_owned(),
            ir_digest: ir.ir_digest.clone(),
            envelope: bad_env,
        },
    )?;
    let mut bad_req = default_export_req(
        "AcctOnly",
        ws.root.join("tla_bad_q"),
        &[("bal", 0, 20)],
        &[],
    );
    bad_req.on_handle = Some(format!("{bad_h}#0"));
    let bad_res = run_tla_export(
        TlaExportCtx {
            ir: &ir,
            state_dir: Some(&ws.state_dir()),
            control: &Control::unlimited(),
            source_freshness: SourceFreshness::Fresh,
        },
        &bad_req,
    );
    let err_q = assert_exit_err(bad_res, 69, "target subject q assignment in handle")?;
    assert_eq!(err_q.code, "unsupported_handle_value");
    Ok(())
}
