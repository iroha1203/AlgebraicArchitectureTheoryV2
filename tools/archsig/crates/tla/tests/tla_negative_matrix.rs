//! `archsig-tla` fail-closed 負例マトリクス（exit 64 / 65 / 69）。

use crate::common;

use archsig_common::control::Control;
use archsig_ir::{IrResult, SourceFreshness};
use archsig_tla::{
    TlaExportCtx, TlaExportRequest, TlaIngestRequest, run_tla_export, run_tla_ingest,
};
use common::{
    TRes, assert_exit_err, base_ingest_req, default_export_req, exec_export, load_ir,
    write_standard_ws,
};
use std::fs;
use std::path::Path;

const BASE_SCHEMA: &str = r#"
schema S version 1 {
  entity Acct "acct" {
    bal: Z "balance";
    open: Bool "open flag";
  }
  entity Record "tlc record" {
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

const BASE_LAW: &str = r#"
law Rules using S {
  invariant required cap(a: Acct) { a.bal <= 10 }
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

fn try_export(
    ir: &archsig_ir::UnifiedIr,
    state_dir: Option<&Path>,
    req: &TlaExportRequest,
) -> IrResult<()> {
    let ctrl = Control::unlimited();
    run_tla_export(
        TlaExportCtx {
            ir,
            state_dir,
            control: &ctrl,
            source_freshness: SourceFreshness::Fresh,
        },
        req,
    )?;
    Ok(())
}

fn try_ingest(req: &TlaIngestRequest) -> IrResult<()> {
    let ctrl = Control::unlimited();
    run_tla_ingest(req, &ctrl)?;
    Ok(())
}

#[test]
fn fail_closed_exit_64_usage_and_output_conflicts() -> TRes {
    let ws = common::TempWs::new("neg64")?;
    write_standard_ws(&ws, BASE_SCHEMA, BASE_LAW, BASE_MAP)?;
    let ir = load_ir(&ws)?;

    // 1. 既存 --out で --overwrite 無し -> exit 64
    let existing_out = ws.root.join("existing_out");
    fs::create_dir_all(&existing_out)?;
    fs::write(existing_out.join("keep.txt"), "keep")?;
    let mut r1 = default_export_req(
        "Rules",
        existing_out.clone(),
        &[("bal", 0, 12)],
        &[("inc.d", 1, 2)],
    );
    r1.out_opts.overwrite = false;
    assert_exit_err(
        try_export(&ir, None, &r1),
        64,
        "existing out_dir without overwrite",
    )?;

    // 2. symlink --out -> exit 64 または 65（`reject_symlink` 確認; ここで `--out` が symlink の場合）
    #[cfg(unix)]
    {
        let target = ws.root.join("sym_target");
        fs::create_dir_all(&target)?;
        let link = ws.root.join("sym_out");
        std::os::unix::fs::symlink(&target, &link)?;
        let mut r_sym = default_export_req("Rules", link, &[("bal", 0, 12)], &[("inc.d", 1, 2)]);
        r_sym.out_opts.overwrite = true;
        let err = assert_exit_err(try_export(&ir, None, &r_sym), 64, "symlink --out")?;
        assert!(err.code == "invalid_out_dir" || err.code == "symlink_rejected");
    }

    // 3. --on と --snapshot の併用 -> exit 64
    let mut r_combo = default_export_req(
        "Rules",
        ws.root.join("out_c"),
        &[("bal", 0, 12)],
        &[("inc.d", 1, 2)],
    );
    r_combo.on_handle = Some("h_slv_deadbeef".to_owned());
    r_combo.snapshot = Some("v0".to_owned());
    assert_exit_err(
        try_export(&ir, Some(&ws.state_dir()), &r_combo),
        64,
        "--on + --snapshot",
    )?;

    // 4. 複数の独立スナップショットでデフォルト一意解決不能 -> exit 64
    let multi_map = r#"
archmap M using S {
  origin o0 observed via static_analysis @ "src/seed.rs:1";
  snapshot v0 by o0 { subject s_a: Acct { bal = 5; open = true; } }
  snapshot v1 by o0 { subject s_b: Acct { bal = 6; open = true; } }
}
"#;
    ws.write("maps/m.archmap", multi_map)?;
    let ir_m = load_ir(&ws)?;
    let r_amb = default_export_req(
        "Rules",
        ws.root.join("out_amb"),
        &[("bal", 0, 12)],
        &[("inc.d", 1, 2)],
    );
    assert_exit_err(
        try_export(&ir_m, None, &r_amb),
        64,
        "ambiguous default snapshot",
    )?;
    Ok(())
}

#[test]
fn fail_closed_exit_65_export_bounds_and_idents() -> TRes {
    // 1. 未観測フィールド（既定値補完なし）
    let ws = common::TempWs::new("neg65_exp")?;
    let partial_map = r#"
archmap M using S {
  origin o0 observed via static_analysis @ "src/seed.rs:1";
  snapshot v0 by o0 { subject s_a: Acct { bal = 5; } }
}
"#;
    write_standard_ws(&ws, BASE_SCHEMA, BASE_LAW, partial_map)?;
    let ir_part = load_ir(&ws)?;
    let r_part = default_export_req(
        "Rules",
        ws.root.join("o1"),
        &[("bal", 0, 12)],
        &[("inc.d", 1, 2)],
    );
    let e_unobs = assert_exit_err(try_export(&ir_part, None, &r_part), 65, "unobserved field")?;
    assert_eq!(e_unobs.code, "unobserved_field");

    // 以下は完全観測 BASE_MAP
    ws.write("maps/m.archmap", BASE_MAP)?;
    let ir = load_ir(&ws)?;

    // 2. 初期値範囲外 (--bound bal=0..3 when bal=5)
    let r_oob = default_export_req(
        "Rules",
        ws.root.join("o2"),
        &[("bal", 0, 3)],
        &[("inc.d", 1, 2)],
    );
    assert_exit_err(try_export(&ir, None, &r_oob), 65, "init out of bound")?;

    // 3. 未使用 --bound & 競合 --bound & Bool への --bound
    let r_unused = default_export_req(
        "Rules",
        ws.root.join("o3"),
        &[("bal", 0, 12), ("extra", 0, 5)],
        &[("inc.d", 1, 2)],
    );
    assert_exit_err(try_export(&ir, None, &r_unused), 65, "unused --bound")?;

    let r_conflict = default_export_req(
        "Rules",
        ws.root.join("o4"),
        &[("bal", 0, 12), ("S.Acct.bal", 0, 12)],
        &[("inc.d", 1, 2)],
    );
    assert_exit_err(
        try_export(&ir, None, &r_conflict),
        65,
        "conflicting --bound",
    )?;

    let r_bool_b = default_export_req(
        "Rules",
        ws.root.join("o5"),
        &[("bal", 0, 12), ("open", 0, 1)],
        &[("inc.d", 1, 2)],
    );
    assert_exit_err(try_export(&ir, None, &r_bool_b), 65, "--bound on Bool")?;

    // 4. 未使用 --param / 欠落 --param
    let r_miss_p = default_export_req("Rules", ws.root.join("o6"), &[("bal", 0, 12)], &[]);
    assert_exit_err(try_export(&ir, None, &r_miss_p), 65, "missing --param")?;

    let r_extra_p = default_export_req(
        "Rules",
        ws.root.join("o7"),
        &[("bal", 0, 12)],
        &[("inc.d", 1, 2), ("inc.nope", 0, 1)],
    );
    assert_exit_err(try_export(&ir, None, &r_extra_p), 65, "unused --param")?;

    // 5. 不正モジュール名・標準ライブラリモジュール名
    for bad_mod in ["123bad", "Integers", "Init", "Naturals"] {
        let mut r_mod = default_export_req(
            "Rules",
            ws.root.join(format!("om_{bad_mod}")),
            &[("bal", 0, 12)],
            &[("inc.d", 1, 2)],
        );
        r_mod.module = Some(bad_mod.to_owned());
        assert_exit_err(try_export(&ir, None, &r_mod), 65, bad_mod)?;
    }

    // 6. operation 0 個
    let no_op_law = "law NoOp using S {\n  invariant required cap(a: Acct) { a.bal <= 10 }\n}\n";
    ws.write("laws/l.law", no_op_law)?;
    let ir_noop = load_ir(&ws)?;
    let r_noop = default_export_req("NoOp", ws.root.join("o8"), &[("bal", 0, 12)], &[]);
    let e_noop = assert_exit_err(try_export(&ir_noop, None, &r_noop), 65, "zero operations")?;
    assert_eq!(e_noop.code, "missing_operations");
    Ok(())
}

#[test]
fn fail_closed_exit_65_ingest_tampered_mapping_bad_logs_and_collisions() -> TRes {
    let ws = common::TempWs::new("neg65_ing")?;
    write_standard_ws(&ws, BASE_SCHEMA, BASE_LAW, BASE_MAP)?;
    let ir = load_ir(&ws)?;
    let out = ws.root.join("out");
    exec_export(
        &ir,
        None,
        &default_export_req("Rules", out.clone(), &[("bal", 0, 12)], &[("inc.d", 1, 2)]),
    )?;

    let ok_log = "TLC2 Version 2.18\nParsing file /tmp/Rules_v0.tla\nModel checking completed. No error has been found.\n10 states generated, 5 distinct states found, 0 states left on queue.\nThe depth of the complete state graph search is 2.\nFinished in 00s at (2026-12-27 00:00:00)\n";
    let lp_ok = ws.write("out/ok.log", ok_log)?;

    // 1. 結論注入 ID (`--snapshot-id is_violation`) -> exit 65
    let req_inj = base_ingest_req(&ws, &out, lp_ok.clone(), Some("is_violation"));
    let err_inj = assert_exit_err(try_ingest(&req_inj), 65, "conclusion injection snap_id")?;
    assert_eq!(err_inj.code, "conclusion_injection");

    // 2. 重複 snapshot ID (`v0`) -> exit 65
    let req_dup_snap = base_ingest_req(&ws, &out, lp_ok.clone(), Some("v0"));
    assert_exit_err(try_ingest(&req_dup_snap), 65, "duplicate snapshot id")?;

    // 3. --record-subject 衝突 (`s_a_ce` が counterexample subject と衝突, `s_a` が親 subject と衝突)
    let ce_log = "TLC2 Version 2.18\nParsing file /tmp/Rules_v0.tla\nError: Invariant Inv_cap is violated.\nError: The behavior up to this point is:\nState 1: <Initial predicate>\n/\\ bal = 5\n/\\ open = TRUE\nState 2: <Action_inc line 10, col 1 to line 12, col 10 of module Rules_v0>\n/\\ bal = 11\n/\\ open = TRUE\n8 states generated, 4 distinct states found, 0 states left on queue.\nThe depth of the complete state graph search is 2.\nFinished in 00s at (2026-12-27 00:00:00)\n";
    let lp_ce = ws.write("out/ce.log", ce_log)?;
    let mut req_col_ce = base_ingest_req(&ws, &out, lp_ce.clone(), Some("s_col_ce"));
    req_col_ce.record_entity = Some("S.Record".to_owned());
    req_col_ce.record_subject = Some("s_a_ce".to_owned());
    assert_exit_err(
        try_ingest(&req_col_ce),
        65,
        "record-subject collides with ce",
    )?;

    let mut req_col_parent = base_ingest_req(&ws, &out, lp_ce.clone(), Some("s_col_p"));
    req_col_parent.record_entity = Some("S.Record".to_owned());
    req_col_parent.record_subject = Some("s_a".to_owned());
    assert_exit_err(
        try_ingest(&req_col_parent),
        65,
        "record-subject collides with parent",
    )?;

    // 4. --root 外パス -> exit 65
    let outside_ws = common::TempWs::new("outside_root")?;
    let outside_log = outside_ws.write("outside.log", ok_log)?;
    let req_out_root = base_ingest_req(&ws, &out, outside_log, Some("s_out_root"));
    assert_exit_err(try_ingest(&req_out_root), 65, "log path outside --root")?;

    // 5. 異常 TLC ログ群（別モジュール / 連結ログ / nonzero queue / 空 state / depth 欠損）
    let bad_logs = [
        (
            "wrong_mod",
            "TLC2 Version 2.18\nParsing file /tmp/OtherMod.tla\nError: Invariant Inv_cap is violated.\nError: The behavior up to this point is:\nState 1: <Initial predicate>\n/\\ v_bal = 5\nState 2: <Action_inc line 10, col 1 to line 12, col 10 of module OtherMod>\n/\\ v_bal = 11\n8 states generated, 4 distinct states found, 0 states left on queue.\nThe depth of the complete state graph search is 2.\nFinished in 00s at (2026-12-27 00:00:00)\n",
        ),
        (
            "concat",
            "TLC2 Version 2.18\nParsing file /tmp/Rules_v0.tla\nModel checking completed. No error has been found.\nTLC2 Version 2.18\n4 states generated, 2 distinct states found, 0 states left on queue.\nThe depth of the complete state graph search is 1.\nFinished in 00s at (2026-12-27 00:00:00)\n",
        ),
        (
            "nonzero_q",
            "TLC2 Version 2.18\nParsing file /tmp/Rules_v0.tla\nModel checking completed. No error has been found.\n10 states generated, 5 distinct states found, 2 states left on queue.\nThe depth of the complete state graph search is 2.\nFinished in 00s at (2026-12-27 00:00:00)\n",
        ),
        (
            "empty_state",
            "TLC2 Version 2.18\nParsing file /tmp/Rules_v0.tla\nError: Invariant Inv_cap is violated.\nError: The behavior up to this point is:\nState 1: <Initial predicate>\n8 states generated, 4 distinct states found, 0 states left on queue.\nThe depth of the complete state graph search is 1.\nFinished in 00s at (2026-12-27 00:00:00)\n",
        ),
        (
            "missing_depth",
            "TLC2 Version 2.18\nParsing file /tmp/Rules_v0.tla\nModel checking completed. No error has been found.\n10 states generated, 5 distinct states found, 0 states left on queue.\nFinished in 00s at (2026-12-27 00:00:00)\n",
        ),
    ];
    for (tag, body) in bad_logs {
        let p = ws.write(&format!("out/bad_{tag}.log"), body)?;
        let req_bad = base_ingest_req(&ws, &out, p, Some(&format!("s_{tag}")));
        assert_exit_err(try_ingest(&req_bad), 65, tag)?;
    }

    // 6. 改ざん bounded_variable_count -> exit 65
    let orig_map = fs::read_to_string(out.join("tla-mapping.json"))?;
    let tampered = orig_map.replace(
        "\"bounded_variable_count\": 2",
        "\"bounded_variable_count\": 99",
    );
    let tampered_path = ws.write("out/tampered_mapping.json", &tampered)?;
    let mut req_tamp = base_ingest_req(&ws, &out, lp_ok, Some("s_tamp"));
    req_tamp.mapping_path = tampered_path;
    assert_exit_err(try_ingest(&req_tamp), 65, "tampered bounded_variable_count")?;
    Ok(())
}

#[test]
fn fail_closed_exit_69_unsupported_types_exprs_and_mapping_versions() -> TRes {
    // 1. 未対応フィールド型 (Q / Fp / Ref / Option<Q> / Option<Option<Z>> / Text)
    for (tag, field_decl) in [
        ("q", "x: Q \"q field\";"),
        ("fp", "x: Fp(5) \"fp field\";"),
        ("ref", "x: Ref<Other> \"ref field\";"),
        ("opt_q", "x: Option<Q> \"opt q field\";"),
        ("opt_nested", "x: Option<Option<Z>> \"nested opt field\";"),
        ("text", "x: Text \"text field\";"),
    ] {
        let ws = common::TempWs::new(&format!("neg69_{tag}"))?;
        let val = match tag {
            "q" => "x = 1;",
            "fp" => "",
            "ref" => "x = o_ref;",
            "opt_q" | "opt_nested" => "x = none;",
            _ => "x = \"hi\";",
        };
        let extra = if tag == "ref" {
            "  entity Other \"other\" { id_k: Bool \"k\"; }\n"
        } else {
            ""
        };
        let schema = format!(
            "schema S version 1 {{\n{extra}  entity Item \"item\" {{ ok: Bool \"ok\"; {field_decl} }}\n}}\n"
        );
        let law = "law L using S {\n  invariant required p(i: Item) { i.ok }\n  operation flip(i: Item) { i.ok' = not i.ok; }\n}\n";
        let ref_subj = if tag == "ref" {
            "  subject o_ref: Other { id_k = true; }\n"
        } else {
            ""
        };
        let map = format!(
            "archmap M using S {{\n  origin o0 observed via static_analysis @ \"src/seed.rs:1\";\n  snapshot v0 by o0 {{\n{ref_subj}    subject s1: Item {{ ok = true; {val} }}\n  }}\n}}\n"
        );
        write_standard_ws(&ws, &schema, law, &map)?;
        let ir = load_ir(&ws)?;
        let req = default_export_req("L", ws.root.join("out"), &[], &[]);
        assert_exit_err(
            try_export(&ir, None, &req),
            69,
            &format!("unsupported type {tag}"),
        )?;
    }

    // 2. 未対応式 (forall / in / tuple-arg call / sum) — v0.6.1 Group F1 で rem/match/let は対応サブセットへ拡張済み
    let expr_cases = [
        ("forall", "forall x in [0, 1]. x >= 0"),
        ("in", "a.bal in [0, 1]"),
        ("call", "helper((a.bal, 0)) >= 0"),
        ("sum", "sum([a.bal, 1]) >= 0"),
    ];
    for (tag, inv_body) in expr_cases {
        let ws = common::TempWs::new(&format!("neg69_expr_{tag}"))?;
        let helper = if tag == "call" {
            "  view helper(p: (Z, Z)): Z = p.0;\n"
        } else {
            ""
        };
        let law = format!(
            "law Rules using S {{\n{helper}  invariant required p(a: Acct) {{ {inv_body} }}\n  operation inc(a: Acct) {{ a.bal' = a.bal + 1; }}\n}}\n"
        );
        write_standard_ws(&ws, BASE_SCHEMA, &law, BASE_MAP)?;
        let ir = load_ir(&ws)?;
        let req = default_export_req("Rules", ws.root.join("out"), &[("bal", 0, 12)], &[]);
        assert_exit_err(
            try_export(&ir, None, &req),
            69,
            &format!("unsupported expr {tag}"),
        )?;
    }

    // 3. `tla-mapping` format / semantics が未知のとき、スキーマ検証より先に exit 69 を返すこと
    let ws_ver = common::TempWs::new("neg69_ver")?;
    write_standard_ws(&ws_ver, BASE_SCHEMA, BASE_LAW, BASE_MAP)?;
    let log_ok = ws_ver.write(
        "ok.log",
        "TLC2 Version 2.18\nModel checking completed. No error has been found.\n1 states generated, 1 distinct states found, 0 states left on queue.\nThe depth of the complete state graph search is 0.\nFinished in 00s at (2026-12-27 00:00:00)\n",
    )?;
    for (tag, json) in [
        (
            "bad_format",
            "{\"format\":\"archsig.tla-mapping/99\",\"semantics\":\"archsig.semantics/1\"}",
        ),
        (
            "bad_sem",
            "{\"format\":\"archsig.tla-mapping/1\",\"semantics\":\"archsig.semantics/99\"}",
        ),
    ] {
        let mp = ws_ver.write(&format!("{tag}.json"), json)?;
        let mut req = base_ingest_req(&ws_ver, &ws_ver.root, log_ok.clone(), Some(tag));
        req.mapping_path = mp;
        assert_exit_err(try_ingest(&req), 69, tag)?;
    }
    Ok(())
}
