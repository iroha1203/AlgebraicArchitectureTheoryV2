//! CLI `explain`・`-H` 人間可読出力・`--why-not`・`--out`・サイズ上限の回帰テスト。

use crate::common::{TRes, TempWs, cli, cli_ctrl, copy_dir_recursive, parse_env};
use archsig_common::control::Checkpoint;
use archsig_common::control::Control;
use archsig_common::control::Signal;
use archsig_ir::EvidenceDoc;
use archsig_ir::RESPONSE_FORMAT;
use archsig_ir::RESPONSE_SEMANTICS;
use archsig_ir::ResponseEnvelope;
use archsig_ir::Verdict;
use archsig_ir::WireJson;
use std::fs;

// --- merged from issue6918_explain_and_why_not ---

fn wire_field<'a>(w: &'a WireJson, key: &str) -> Option<&'a WireJson> {
    match w {
        WireJson::Obj(m) => m.get(key),
        _ => None,
    }
}

fn setup_basic_ws(tag: &str) -> TRes<TempWs> {
    let ws = TempWs::new(tag)?;
    let schema = r#"
schema Fin version 1 {
  data Mode "mode" { A "a"; B "b"; C "c"; D "d"; }
  entity Node "node" {
    mode: Mode "m";
    pinned: Bool "p";
    score: Z "s";
  }
}
"#;
    let law = r#"
law FinLaw using Fin {
  invariant required ok_mode(n: Node) { n.mode != Mode.C }
  invariant required min_score(n: Node) { n.score >= 10 }
  operation bump(n: Node) when n.score < 20 {
    n.score' = n.score + 1;
  }
  change fix_node(n: Node) {
    fix n.pinned;
    allow n.mode = Mode.A cost 2;
    allow n.mode = Mode.B cost 1;
    goal n.mode' == Mode.B;
  }
}
"#;
    let map = r#"
archmap FinMap using Fin {
  origin o1 observed via static_analysis @ "src/main.rs:1-2";
  snapshot s0 by o1 {
    subject n1: Node { mode = Mode.C; pinned = true; score = 10; }
  }
  snapshot s1 by o1 {
    subject n1: Node { mode = Mode.B; pinned = true; score = 10; }
  }
}
"#;
    ws.setup_ws(schema, law, map)?;
    let lk = cli(&ws, &["lock"]);
    assert_eq!(lk.exit_code, 0, "stderr: {}", lk.stderr);
    Ok(ws)
}

#[test]
fn explain_covers_verify_solve_triage_diff_tla_offline_and_drift() -> TRes {
    let ws = setup_basic_ws("explain_all")?;

    // 1. verify / solve / diff を実行してハンドルを取得
    let v_out = cli(&ws, &["verify", "--snapshot", "s0"]);
    assert_eq!(v_out.exit_code, 1);
    let v_env = parse_env(&v_out)?;
    let v_h = v_env.handle.clone().unwrap();

    // `EvidenceDoc` に `observed_facts` が構造化保存され、未実施の `scope_applicability` は合成されない（S-4）。
    let v_ev_bytes = fs::read(ws.root.join(v_env.evidence_ref.as_deref().unwrap()))?;
    let v_ev = EvidenceDoc::from_json_bytes(&v_ev_bytes)?;
    assert!(
        !v_ev
            .applicability_checks
            .iter()
            .any(|c| c.name == "scope_applicability"),
        "fabricated scope_applicability must not be synthesized"
    );
    assert!(matches!(
        wire_field(&v_ev.inputs, "observed_facts"),
        Some(WireJson::Arr(a)) if !a.is_empty()
    ));

    let s_out = cli(
        &ws,
        &["solve", "--change", "FinLaw.fix_node", "--snapshot", "s0"],
    );
    assert_eq!(s_out.exit_code, 0);
    let s_h = parse_env(&s_out)?.handle.unwrap();

    let d_out = cli(&ws, &["diff", "s0", "s1"]);
    assert_eq!(d_out.exit_code, 0);
    let d_h = parse_env(&d_out)?.handle.unwrap();

    // 各ハンドルに `archsig explain`（JSON & `-H`）が通り、ストアを変異させない。
    for h in [&v_h, &s_h, &d_h] {
        let ex = cli(&ws, &["explain", h]);
        assert_eq!(ex.exit_code, 0, "stderr: {}", ex.stderr);
        let env = parse_env(&ex)?;
        assert_eq!(env.command, "explain");
        assert_eq!(env.verdict, Verdict::Established);
        assert_eq!(env.handle.as_deref(), Some(h.as_str()));
        let codes: Vec<&str> = env.findings.iter().map(|f| f.code.as_str()).collect();
        assert_eq!(
            codes,
            vec![
                "explain_observed_facts",
                "explain_applicability",
                "explain_backend_and_evidence",
                "explain_reevaluation",
            ]
        );
        assert_eq!(
            wire_field(&env.findings[0].detail, "ir_sync"),
            Some(&WireJson::Str("matched".to_owned()))
        );

        let ex_h = cli(&ws, &["explain", h, "-H"]);
        assert_eq!(ex_h.exit_code, 0);
        assert!(ex_h.stdout.contains("1. Observed Facts & Sources"));
        assert!(ex_h.stdout.contains("2. Applicability Checks"));
        assert!(ex_h.stdout.contains("3. Backends & Evidence Summary"));
        assert!(ex_h.stdout.contains("4. Re-evaluation & Verification"));
    }

    // triage と tla export ハンドルも explain 可能。
    let tr_out = cli(&ws, &["triage", "--snapshot", "s0"]);
    let tr_h = parse_env(&tr_out)?.handle.unwrap();
    let tr_ex = cli(&ws, &["explain", &tr_h]);
    assert_eq!(tr_ex.exit_code, 0);

    let tla_out = ws.root.join("out_tla");
    let tla_ex_cmd = cli(
        &ws,
        &[
            "tla",
            "export",
            "--law-module",
            "FinLaw",
            "--snapshot",
            "s1",
            "--bound",
            "score=9..11",
            "--out",
            tla_out.to_str().unwrap(),
            "--create-parents",
            "--overwrite",
        ],
    );
    assert_eq!(tla_ex_cmd.exit_code, 0, "stderr: {}", tla_ex_cmd.stderr);
    let tla_h = parse_env(&tla_ex_cmd)?.handle.unwrap();
    let tla_explain = cli(&ws, &["explain", &tla_h]);
    assert_eq!(tla_explain.exit_code, 0);

    // `--no-root` でもワークスペース定義が存在すれば `"matched"`、ワークスペース不在時は `"offline"` として動作する。
    let ex_no_root = cli(&ws, &["explain", &v_h, "--no-root"]);
    assert_eq!(ex_no_root.exit_code, 0);
    let env_no_root = parse_env(&ex_no_root)?;
    assert_eq!(
        wire_field(&env_no_root.findings[0].detail, "ir_sync"),
        Some(&WireJson::Str("matched".to_owned()))
    );

    // 明示指定 `--workspace nonexistent.workspace` は `"offline"` へ偽装せず `"load_error"` + `ir_sync_error` を返す (P-2 / F-5)。
    let ex_missing_ws = cli(
        &ws,
        &["explain", &v_h, "--workspace", "nonexistent.workspace"],
    );
    assert_eq!(ex_missing_ws.exit_code, 0);
    let env_missing_ws = parse_env(&ex_missing_ws)?;
    assert_eq!(
        wire_field(&env_missing_ws.findings[0].detail, "ir_sync"),
        Some(&WireJson::Str("load_error".to_owned()))
    );
    assert!(matches!(
        wire_field(&env_missing_ws.findings[0].detail, "ir_sync_error"),
        Some(WireJson::Str(s)) if !s.is_empty()
    ));

    // 真のオフライン（ワークスペースファイルが存在せず `--workspace` も未指定のディレクトリに `.archsig/` のみある）は `"offline"`。
    let offline_dir = TempWs::new("explain_true_offline")?;
    copy_dir_recursive(
        &ws.root.join(".archsig"),
        &offline_dir.root.join(".archsig"),
        false,
    )?;
    let ex_offline = cli(&offline_dir, &["explain", &v_h]);
    assert_eq!(ex_offline.exit_code, 0);
    let env_offline = parse_env(&ex_offline)?;
    assert_eq!(
        wire_field(&env_offline.findings[0].detail, "ir_sync"),
        Some(&WireJson::Str("offline".to_owned()))
    );

    // workspace を変更すると `ir_sync == "drifted"` を報告しつつ exit `0` で解説を返す。
    ws.write(
        "maps/m.archmap",
        r#"archmap FinMap using Fin {
  origin o1 observed via static_analysis @ "src/main.rs:1-2";
  snapshot s0 by o1 {
    subject n1: Node { mode = Mode.C; pinned = true; score = 42; }
  }
  snapshot s1 by o1 {
    subject n1: Node { mode = Mode.B; pinned = true; score = 10; }
  }
}
"#,
    )?;
    let ex_drift = cli(&ws, &["explain", &v_h]);
    assert_eq!(ex_drift.exit_code, 0);
    let env_drift = parse_env(&ex_drift)?;
    assert_eq!(
        wire_field(&env_drift.findings[0].detail, "ir_sync"),
        Some(&WireJson::Str("drifted".to_owned()))
    );

    // 不存在ハンドルは exit `65` (`invalid`)、構文不正ハンドルは exit `64` (`usage`)。
    let missing = cli(&ws, &["explain", "h_ver_deadbeef0000"]);
    assert_eq!(missing.exit_code, 65);
    assert_eq!(parse_env(&missing)?.verdict, Verdict::Invalid);

    let missing_h = cli(&ws, &["explain", "h_ver_deadbeef0000", "-H"]);
    assert_eq!(missing_h.exit_code, 65);
    assert!(missing_h.stdout.contains("Issues ("));

    let bad = cli(&ws, &["explain", "not-a-handle"]);
    assert_eq!(bad.exit_code, 64);
    assert_eq!(parse_env(&bad)?.verdict, Verdict::Usage);
    Ok(())
}

#[test]
fn solve_why_not_cli_validation_and_human_output() -> TRes {
    let ws = setup_basic_ws("cli_whynot")?;

    // 構文エラー -> exit 64
    let bad_syn = cli(
        &ws,
        &[
            "solve",
            "--change",
            "FinLaw.fix_node",
            "--snapshot",
            "s0",
            "--why-not",
            "missing_eq",
        ],
    );
    assert_eq!(bad_syn.exit_code, 64);

    // 競合フラグ (`--diagnose` / `--max-candidates`) -> exit 64
    let conflict = cli(
        &ws,
        &[
            "solve",
            "--change",
            "FinLaw.fix_node",
            "--snapshot",
            "s0",
            "--diagnose",
            "--why-not",
            "n1.mode=Mode.B",
        ],
    );
    assert_eq!(conflict.exit_code, 64);

    let conflict_mc = cli(
        &ws,
        &[
            "solve",
            "--change",
            "FinLaw.fix_node",
            "--snapshot",
            "s0",
            "--max-candidates",
            "1",
            "--why-not",
            "n1.mode=Mode.B",
        ],
    );
    assert_eq!(conflict_mc.exit_code, 64);

    // 型不整合 (`score = true`) -> exit 65
    let bad_ty = cli(
        &ws,
        &[
            "solve",
            "--change",
            "FinLaw.fix_node",
            "--snapshot",
            "s0",
            "--why-not",
            "n1.score=true",
        ],
    );
    assert_eq!(bad_ty.exit_code, 65);

    // `fix` + `allow` 違反案 -> exit 1 (`refuted`) & `-H` 出力
    let ref_out = cli(
        &ws,
        &[
            "solve",
            "--change",
            "FinLaw.fix_node",
            "--snapshot",
            "s0",
            "--why-not",
            "n1.pinned=false,n1.mode=Mode.D",
        ],
    );
    assert_eq!(ref_out.exit_code, 1);
    let ref_env = parse_env(&ref_out)?;
    assert_eq!(ref_env.verdict, Verdict::Refuted);
    assert!(
        ref_env
            .findings
            .iter()
            .any(|f| f.code == "why_not_fix_violated")
    );
    assert!(
        ref_env
            .findings
            .iter()
            .any(|f| f.code == "why_not_allow_out_of_scope"),
        "findings={:?}",
        ref_env.findings
    );

    let ref_h = cli(
        &ws,
        &[
            "solve",
            "--change",
            "FinLaw.fix_node",
            "--snapshot",
            "s0",
            "--why-not",
            "n1.mode=Mode.B",
            "-H",
        ],
    );
    assert_eq!(ref_h.exit_code, 0);
    assert!(ref_h.stdout.contains("[ESTABLISHED] solve"));
    Ok(())
}

#[test]
fn explain_p1_p2_s4_dependency_facts_truncation_load_error_and_corrupt_origin() -> TRes {
    // 1. P-1: 依存フィルタ・欠測スロット含有・>256 件切り捨て明示
    let ws = TempWs::new("explain_p1_p2_s4")?;
    let schema = r#"
schema Big version 1 {
  entity Node "node" {
    active: Z "a";
    opt: Z "o";
    noise: Z "n";
  }
}
"#;
    let law = r#"
law BigLaw using Big {
  invariant required check_active(n: Node) { n.active >= 0 and n.opt >= 0 }
}
"#;
    let mut map = String::from(
        "archmap BigMap using Big {\n  origin o1 observed via static_analysis @ \"src/main.rs:1\";\n  snapshot s0 by o1 {\n",
    );
    for i in 0..140 {
        map.push_str(&format!(
            "    subject n{i}: Node {{ active = {i}; noise = {i}; }}\n"
        ));
    }
    map.push_str("  }\n}\n");
    ws.setup_ws(schema, law, &map)?;

    let v_out = cli(&ws, &["verify", "--snapshot", "s0", "--no-cache"]);
    assert_eq!(v_out.exit_code, 2, "stderr={}", v_out.stderr);
    let v_env = parse_env(&v_out)?;
    let v_h = v_env.handle.clone().unwrap();

    let ex_out = cli(&ws, &["explain", &v_h]);
    assert_eq!(ex_out.exit_code, 0, "stderr={}", ex_out.stderr);
    let ex_env = parse_env(&ex_out)?;
    let f0 = &ex_env.findings[0].detail;
    // 依存フィールド active + opt (missing) の計 280 件（noise 140 件は除外 -> dependency_scoped）が 256 件へ切り捨てられる。
    assert_eq!(
        wire_field(f0, "facts_scope"),
        Some(&WireJson::Str("dependency_scoped".to_owned()))
    );
    assert_eq!(wire_field(f0, "fact_count"), Some(&WireJson::Nat(256)));
    assert_eq!(
        wire_field(f0, "total_fact_count"),
        Some(&WireJson::Nat(280))
    );
    assert_eq!(wire_field(f0, "truncated"), Some(&WireJson::Bool(true)));
    assert_eq!(wire_field(f0, "omitted_count"), Some(&WireJson::Nat(24)));
    assert_eq!(
        wire_field(f0, "missing_fact_count"),
        Some(&WireJson::Nat(140))
    );
    let facts_arr = match wire_field(f0, "facts") {
        Some(WireJson::Arr(a)) => a,
        other => panic!("expected facts array, got {other:?}"),
    };
    assert!(
        facts_arr.iter().any(|item| {
            wire_field(item, "state") == Some(&WireJson::Str("missing".to_owned()))
                && wire_field(item, "field") == Some(&WireJson::Str("opt".to_owned()))
        }),
        "missing slot `opt` must be included in explain facts"
    );
    assert!(
        !facts_arr
            .iter()
            .any(|item| wire_field(item, "field") == Some(&WireJson::Str("noise".to_owned()))),
        "unrelated field `noise` must not displace dependency facts"
    );

    let ex_h = cli(&ws, &["explain", &v_h, "-H"]);
    assert_eq!(ex_h.exit_code, 0);
    assert!(
        ex_h.stdout
            .contains("truncated: showing 256/280, omitted=24"),
        "human output must report truncation: {}",
        ex_h.stdout
    );

    // 2. P-2 (F-5): 明示指定された `--workspace <存在しないパス>` は `"offline"` に偽装せず `"load_error"` + `ir_sync_error` を返す。
    let ex_missing_ws = cli(
        &ws,
        &["--workspace", "./nonexistent.workspace", "explain", &v_h],
    );
    assert_eq!(
        ex_missing_ws.exit_code, 0,
        "stderr={}",
        ex_missing_ws.stderr
    );
    let ex_missing_ws_env = parse_env(&ex_missing_ws)?;
    assert_eq!(
        wire_field(&ex_missing_ws_env.findings[0].detail, "ir_sync"),
        Some(&WireJson::Str("load_error".to_owned())),
        "explicit missing --workspace must not disguise load failure as offline"
    );
    assert!(
        matches!(
            wire_field(&ex_missing_ws_env.findings[0].detail, "ir_sync_error"),
            Some(WireJson::Str(s)) if !s.is_empty()
        ),
        "explicit missing --workspace must record ir_sync_error"
    );

    // 3. P-2: 壊れた Law があるワークスペースは `"offline"` に偽装せず `"load_error"` + `ir_sync_error` を返す。
    ws.write("laws/l.law", "law Broken { ??? syntax error")?;
    let ex_err = cli(&ws, &["explain", &v_h]);
    assert_eq!(ex_err.exit_code, 0, "stderr={}", ex_err.stderr);
    let ex_err_env = parse_env(&ex_err)?;
    assert_eq!(
        wire_field(&ex_err_env.findings[0].detail, "ir_sync"),
        Some(&WireJson::Str("load_error".to_owned()))
    );
    assert!(
        matches!(
            wire_field(&ex_err_env.findings[0].detail, "ir_sync_error"),
            Some(WireJson::Str(s)) if !s.is_empty()
        ),
        "load_error must record ir_sync_error"
    );

    // 4. P-2: 破損した由来文字列（`origin_mode: "bogus"`）を含む evidence.json は黙って observed へ変換せず exit 65。
    let ev_path = ws.root.join(v_env.evidence_ref.as_deref().unwrap());
    let ev_raw = fs::read_to_string(&ev_path)?;
    let corrupted = ev_raw.replacen(
        "\"origin_mode\": \"observed\"",
        "\"origin_mode\": \"bogus\"",
        1,
    );
    assert_ne!(ev_raw, corrupted, "must replace at least one origin_mode");
    fs::write(&ev_path, corrupted)?;
    let ex_corrupt = cli(&ws, &["explain", &v_h]);
    assert_eq!(
        ex_corrupt.exit_code, 65,
        "corrupt origin_mode must fail closed with exit 65, got {}: {}",
        ex_corrupt.exit_code, ex_corrupt.stdout
    );
    let corrupt_env = parse_env(&ex_corrupt)?;
    assert_eq!(corrupt_env.verdict, Verdict::Invalid);

    // 5. P-1 (F-1): 欠測スロット自体が MAX_EVIDENCE_FACTS (256) を超える（130 subject × 2 欠測フィールド = 260 件）場合も二重計上されないこと。
    let ws2 = TempWs::new("explain_p1_f1_missing_trunc")?;
    let schema2 = "schema S version 1 {\n  entity Item \"item\" {\n    opt1: Bool \"opt1\";\n    opt2: Bool \"opt2\";\n  }\n}\n";
    let law2 = "law L using S {\n  invariant required opt_ok(x: Item) { x.opt1 == true and x.opt2 == true }\n}\n";
    let mut map_src2 = String::from(
        "archmap M using S {\n  origin o1 observed via static_analysis @ \"src/a.rs:1\";\n  snapshot s0 by o1 {\n",
    );
    for i in 0..130 {
        map_src2.push_str(&format!("    subject e{i:03}: Item {{}}\n"));
    }
    map_src2.push_str("  }\n}\n");
    ws2.setup_ws(schema2, law2, &map_src2)?;

    let v2 = cli(&ws2, &["verify", "--snapshot", "s0", "--no-cache"]);
    assert_eq!(v2.exit_code, 2, "stderr={}", v2.stderr);
    let v2_env = parse_env(&v2)?;
    assert_eq!(
        v2_env.missing_slots.len(),
        260,
        "findings={:?}",
        v2_env.findings
    );
    let v2_h = v2_env.handle.clone().unwrap();

    let ex2 = cli(&ws2, &["explain", &v2_h]);
    assert_eq!(ex2.exit_code, 0, "stderr={}", ex2.stderr);
    let ex2_env = parse_env(&ex2)?;
    let f2 = &ex2_env.findings[0].detail;
    assert_eq!(
        wire_field(f2, "total_fact_count"),
        Some(&WireJson::Nat(260)),
        "truncated missing slots must not be double-counted: {f2:?}"
    );
    assert_eq!(
        wire_field(f2, "missing_fact_count"),
        Some(&WireJson::Nat(260)),
        "missing_fact_count must stay 260, not 264: {f2:?}"
    );
    assert_eq!(
        wire_field(f2, "omitted_count"),
        Some(&WireJson::Nat(4)),
        "omitted_count must stay 4, not 8: {f2:?}"
    );
    assert_eq!(wire_field(f2, "truncated"), Some(&WireJson::Bool(true)));
    Ok(())
}

// --- merged from issue7044_cli_regressions ---

const SCHEMA: &str = r#"schema S version 1 {
  entity E "e" { x: Z "x"; y: Z "y"; }
}"#;
const LAW: &str = r#"law L using S {
  invariant required ok(e: E) { e.x >= 0 }
  operation bump(e: E) when e.x < 10 { e.x' = e.x + 1; }
}"#;
const MAP_INLINE_FILE_ANCHOR: &str = r#"archmap M using S {
  origin o specification via human_adopted note "no-anchor";
  snapshot s0 by o {
    subject e1: E by o @ "src/main.rs" { x = -1; y = 2; }
  }
}"#;

#[test]
fn cli_interrupted_preserves_out_dir_and_confirmed_handle() -> TRes {
    let ws = TempWs::new("cli_7044_out_keep")?;
    ws.setup_ws(
        SCHEMA,
        LAW,
        r#"archmap M using S {
  origin o observed via static_analysis @ "src/main.rs:1-1";
  snapshot s0 by o { subject e1: E { x = 1; y = 2; } }
}"#,
    )?;
    assert_eq!(cli(&ws, &["lock"]).exit_code, 0);

    // 1. 正常完了し --out bundle と store/evidence を作成
    let out_dir = ws.root.join("out_bundle");
    let ok = cli(
        &ws,
        &[
            "verify",
            "--snapshot",
            "s0",
            "--out",
            out_dir.to_str().unwrap(),
            "--create-parents",
        ],
    );
    assert_eq!(ok.exit_code, 0, "stderr={}", ok.stderr);
    let ok_env = parse_env(&ok)?;
    let handle = ok_env.handle.unwrap();
    let store_p = ws
        .root
        .join(".archsig/store")
        .join(format!("{handle}.json"));
    let ev_p = ws
        .root
        .join(".archsig/evidence")
        .join(format!("{handle}.json"));
    let resp_bundle_p = out_dir.join("response.json");
    let before_store = fs::read_to_string(&store_p)?;
    let before_ev = fs::read_to_string(&ev_p)?;
    let before_bundle = fs::read_to_string(&resp_bundle_p)?;

    // 2. 同じコマンド・同じ --out --overwrite を --no-cache + 中断で実行 -> store / evidence / --out すべて保持される
    let ctrl = Control::new(|cp| (cp == Checkpoint::Work).then_some(Signal::Int));
    let int_out = cli_ctrl(
        &ws,
        &[
            "verify",
            "--snapshot",
            "s0",
            "--no-cache",
            "--out",
            out_dir.to_str().unwrap(),
            "--overwrite",
        ],
        ctrl,
    );
    assert_eq!(int_out.exit_code, 130);
    let int_env = parse_env(&int_out)?;
    assert_eq!(int_env.verdict, Verdict::Interrupted);
    assert_eq!(fs::read_to_string(&store_p)?, before_store);
    assert_eq!(fs::read_to_string(&ev_p)?, before_ev);
    assert_eq!(fs::read_to_string(&resp_bundle_p)?, before_bundle);

    // 3. TLA export 中断でも既存 store/evidence/--out を壊さない
    let tla_out = ws.root.join("tla_out");
    let tla_ok = cli(
        &ws,
        &[
            "tla",
            "export",
            "--law-module",
            "L",
            "--snapshot",
            "s0",
            "--bound",
            "x=0..2",
            "--bound",
            "y=0..2",
            "--out",
            tla_out.to_str().unwrap(),
            "--create-parents",
        ],
    );
    assert_eq!(tla_ok.exit_code, 0, "tla_ok={}", tla_ok.stdout);
    let tla_h = parse_env(&tla_ok)?.handle.unwrap();
    let tla_store = ws.root.join(".archsig/store").join(format!("{tla_h}.json"));
    let before_tla_store = fs::read_to_string(&tla_store)?;

    let tla_ctrl = Control::new(|cp| (cp == Checkpoint::Work).then_some(Signal::Timeout));
    let tla_int = cli_ctrl(
        &ws,
        &[
            "tla",
            "export",
            "--law-module",
            "L",
            "--snapshot",
            "s0",
            "--bound",
            "x=0..2",
            "--bound",
            "y=0..2",
            "--out",
            tla_out.to_str().unwrap(),
            "--overwrite",
        ],
        tla_ctrl,
    );
    assert_eq!(tla_int.exit_code, 124);
    assert_eq!(fs::read_to_string(&tla_store)?, before_tla_store);
    Ok(())
}

#[test]
fn cli_no_root_missing_root_does_not_poison_root_dot_locations_cache() -> TRes {
    let ws = TempWs::new("cli_7044_noroot_cache")?;
    ws.write(
        "archsig.workspace",
        "workspace W {\n  root \"missing_root\";\n  schemas [\"schemas/s.atoms\"];\n  laws [\"laws/l.law\"];\n  maps [\"maps/m.archmap\"];\n}\n",
    )?;
    ws.write("schemas/s.atoms", SCHEMA)?;
    ws.write("laws/l.law", LAW)?;
    ws.write("maps/m.archmap", MAP_INLINE_FILE_ANCHOR)?;
    ws.write("src/main.rs", "fn a() {}\nfn b() {}\nfn c() {}\n")?;

    // 1. `--no-root` (default root = missing_root のため src/main.rs 不在 -> locations: [])
    let r1 = cli(&ws, &["verify", "--snapshot", "s0", "--no-root"]);
    assert_eq!(r1.exit_code, 1);
    let e1 = parse_env(&r1)?;
    assert!(!e1.findings.is_empty());
    assert!(
        e1.findings.iter().all(|f| f.locations.is_empty()),
        "e1={e1:?}"
    );

    // 2. `--root .` で再実行 -> 同一キャッシュを誤再利用せず、解決済み locations を返す
    let r2 = cli(&ws, &["verify", "--snapshot", "s0", "--root", "."]);
    assert_eq!(r2.exit_code, 1);
    let e2 = parse_env(&r2)?;
    assert_ne!(e1.handle, e2.handle);
    let locs = &e2.findings[0].locations;
    assert_eq!(locs.len(), 1);
    assert_eq!(locs[0].path, "src/main.rs");
    assert_eq!(locs[0].line_start, 1);
    assert_eq!(locs[0].line_end, 3);
    Ok(())
}

#[test]
fn cli_record_batch_validation_rejects_unknown_keys_bad_alias_mixed_modes_and_bad_subject_type()
-> TRes {
    let ws = TempWs::new("cli_7044_batch_val")?;
    ws.setup_ws(
        SCHEMA,
        LAW,
        r#"archmap M using S {
  origin o0 observed via static_analysis @ "src/main.rs:1-1";
  snapshot s0 by o0 { subject e1: E { x = 1; y = 2; } }
}"#,
    )?;

    let cases = [
        (
            "unknown_item_key",
            r#"{"snapshot":"s1","extends":"s0","origin":"o0","sets":{"e1.x":"2"}}"#,
        ),
        (
            "unknown_wrapper_key",
            r#"{"items":[{"snapshot":"s1","origin":"o0"}],"extra":1}"#,
        ),
        (
            "alias_without_candidate",
            r#"{"snapshot":"s1","extends":"s0","origin":"o0","alias":"e1==e1"}"#,
        ),
        (
            "mixed_interp_and_snapshot",
            r#"{"interpretation":"i1","on":"s0","branch":"b1","snapshot":"s1","origin":"o0"}"#,
        ),
        (
            "candidate_bad_subject_type",
            r#"{"snapshot":"s1","extends":"s0","origin":"o0","candidate":true,"subject":"e1:Missing<Type","set":{"x":"2"}}"#,
        ),
        (
            "unknown_set_nested_key",
            r#"{"snapshot":"s1","extends":"s0","origin":"o0","set":{"e1.x":{"value":"2","unknown_k":"v"}}}"#,
        ),
    ];

    for (label, json) in cases {
        let p = ws.write(&format!("batch_{label}.json"), json)?;
        let out = cli(&ws, &["record", "--batch", p.to_str().unwrap()]);
        assert_ne!(
            out.exit_code, 0,
            "expected failure for {label}: stdout={}",
            out.stdout
        );
        let env = ResponseEnvelope::from_json_bytes(out.stdout.trim_end_matches('\n').as_bytes())?;
        assert_eq!(env.format, RESPONSE_FORMAT);
        assert_eq!(env.semantics, RESPONSE_SEMANTICS);
    }
    Ok(())
}

#[test]
fn cli_locked_consistency_out_of_range_0_cand_and_rehash_file_filter() -> TRes {
    let ws = TempWs::new("cli_7044_locked_exit")?;
    ws.setup_ws(
        SCHEMA,
        LAW,
        r#"archmap M using S {
  origin o_file observed via static_analysis @ "src/main.rs";
  snapshot s0 by o_file { subject e1: E { x = -1; y = 2; } }
}"#,
    )?;
    assert_eq!(cli(&ws, &["fmt"]).exit_code, 0);
    assert_eq!(cli(&ws, &["lock"]).exit_code, 0);

    // 1. fmt --locked (非 --check) -> exit 65、fmt --check --locked -> exit 0
    let fmt_locked = cli(&ws, &["fmt", "--locked"]);
    assert_eq!(fmt_locked.exit_code, 65, "stdout={}", fmt_locked.stdout);
    assert_eq!(parse_env(&fmt_locked)?.issues[0].code, "lock_stale");
    assert_eq!(cli(&ws, &["fmt", "--check", "--locked"]).exit_code, 0);

    // 2. tla ingest --locked -> exit 65
    let tla_locked = cli(
        &ws,
        &[
            "tla",
            "ingest",
            "--locked",
            "--mapping",
            "m.json",
            "--tlc-log",
            "t.log",
        ],
    );
    assert_eq!(tla_locked.exit_code, 65, "stdout={}", tla_locked.stdout);
    assert_eq!(parse_env(&tla_locked)?.issues[0].code, "lock_stale");

    // 3. 0 候補ハンドルへの --on <h> (末尾 #0 省略) が #0 指定時と同じく exit 65
    let v_out = cli(&ws, &["verify", "--snapshot", "s0"]);
    assert_eq!(v_out.exit_code, 1);
    let zero_cand_h = parse_env(&v_out)?.handle.unwrap();
    let ev_path = ws
        .root
        .join(".archsig/evidence")
        .join(format!("{zero_cand_h}.json"));
    let _ev = EvidenceDoc::from_json_bytes(&fs::read(ev_path)?)?;
    let on_bare = cli(&ws, &["diff", "s0", "--on", &zero_cand_h]);
    let on_idx0 = cli(&ws, &["diff", "s0", "--on", &format!("{zero_cand_h}#0")]);
    assert_eq!(on_bare.exit_code, 65, "on_bare={}", on_bare.stdout);
    assert_eq!(on_idx0.exit_code, 65, "on_idx0={}", on_idx0.stdout);

    // 4. `archsig lock --rehash --anchor src/main.rs:file` の CLI エンドツーエンド
    ws.write("src/main.rs", "fn updated_whole_file() {}\n")?;
    let rehash = cli(&ws, &["lock", "--rehash", "--anchor", "src/main.rs:file"]);
    assert_eq!(rehash.exit_code, 0, "rehash={}", rehash.stdout);
    assert_eq!(cli(&ws, &["lock", "--check"]).exit_code, 0);
    Ok(())
}

#[test]
fn cli_tla_ingest_no_root_enforces_max_file_bytes_on_workspace_and_sibling_files() -> TRes {
    let ws = TempWs::new("cli_7044_tla_limit")?;
    ws.setup_ws(
        SCHEMA,
        LAW,
        r#"archmap M using S {
  origin o specification via human_adopted note "s";
  snapshot s0 by o { subject e1: E { x = 1; y = 2; } }
}"#,
    )?;
    let tla_out = ws.root.join("tla_exp");
    let exp = cli(
        &ws,
        &[
            "tla",
            "export",
            "--law-module",
            "L",
            "--snapshot",
            "s0",
            "--bound",
            "x=0..2",
            "--bound",
            "y=0..2",
            "--out",
            tla_out.to_str().unwrap(),
            "--create-parents",
        ],
    );
    assert_eq!(exp.exit_code, 0, "exp={}", exp.stdout);

    let log_path = ws.write(
        "tlc.log",
        concat!(
            "TLC2 Version 2.18 of Day Month 20?? (rev: abcdef0)\n",
            "Parsing file L_s0.tla\n",
            "Model checking completed. No error has been found.\n",
            "10 states generated, 5 distinct states found, 0 states left on queue.\n",
            "The depth of the complete state graph search is 1.\n",
            "Finished in 00s at (2026-12-07 00:00:00)\n",
        ),
    )?;
    let mapping_len = fs::metadata(tla_out.join("tla-mapping.json"))?.len();
    let log_len = fs::metadata(&log_path)?.len();
    let map_len = fs::metadata(ws.root.join("maps/m.archmap"))?.len();
    let limit = mapping_len.max(log_len).max(map_len) + 64;

    // ワークスペース内の schemas/s.atoms のみ limit 超過に肥大化させ、`--no-root --max-file-bytes` で拒否させる
    let padded_schema = format!("{SCHEMA}\n// {}\n", "p".repeat(limit as usize + 200));
    ws.write("schemas/s.atoms", &padded_schema)?;

    let lim_s = limit.to_string();
    let map_p = tla_out.join("tla-mapping.json");
    let ingest = cli(
        &ws,
        &[
            "tla",
            "ingest",
            "--no-root",
            "--max-file-bytes",
            &lim_s,
            "--mapping",
            map_p.to_str().unwrap(),
            "--tlc-log",
            log_path.to_str().unwrap(),
            "--map",
            "maps/m.archmap",
        ],
    );
    assert_eq!(ingest.exit_code, 65, "ingest={}", ingest.stdout);
    assert_eq!(parse_env(&ingest)?.issues[0].code, "input_too_large");
    Ok(())
}

// --- merged from issue7046_human_and_explain_regressions ---

fn setup_multi_cand_ws(tag: &str) -> TRes<TempWs> {
    let ws = TempWs::new(tag)?;
    let schema = r#"
schema Fin version 1 {
  data Mode "mode" { A "a"; B "b"; C "c"; }
  entity Node "node" {
    mode: Mode "m";
    opt: Mode "opt";
    score: Z "s";
  }
}
"#;
    let law = r#"
law FinLaw using Fin {
  invariant required ok_mode(n: Node) { n.mode != Mode.C }
  invariant required opt_ok(n: Node) { n.opt != Mode.C }
  change fix_node(n: Node) {
    allow n.mode = Mode.A cost 2;
    allow n.mode = Mode.B cost 1;
    allow n.opt = Mode.A cost 3;
    goal n.mode' != Mode.C;
  }
}
"#;
    let map = r#"
archmap FinMap using Fin {
  origin o1 observed via static_analysis @ "src/main.rs:1-2";
  snapshot s0 by o1 {
    subject n1: Node { mode = Mode.C; score = 10; }
  }
}
"#;
    ws.setup_ws(schema, law, map)?;
    let lk = cli(&ws, &["lock"]);
    assert_eq!(lk.exit_code, 0, "stderr: {}", lk.stderr);
    Ok(ws)
}

#[test]
fn explain_candidate_counts_full_evidence_and_human_decoding() -> TRes {
    let ws = setup_multi_cand_ws("explain_cand")?;

    // 1. solve で複数候補を生成し、explain --candidate 0 の件数整合・-H 表示を確認する
    let law_multi = r#"
law FinLaw using Fin {
  invariant required ok_mode(n: Node) { n.mode != Mode.C }
  change fix_node(n: Node) {
    allow n.mode = Mode.A cost 2;
    allow n.mode = Mode.B cost 1;
    goal n.mode' != Mode.C;
  }
}
"#;
    ws.write("laws/l.law", law_multi)?;
    let lk = cli(&ws, &["lock"]);
    assert_eq!(lk.exit_code, 0, "stderr: {}", lk.stderr);

    let s_out = cli(
        &ws,
        &["solve", "--change", "FinLaw.fix_node", "--snapshot", "s0"],
    );
    assert_eq!(s_out.exit_code, 0, "stderr: {}", s_out.stderr);
    let s_env = parse_env(&s_out)?;
    assert!(s_env.candidates.len() >= 2);
    let s_h = s_env.handle.clone().unwrap();

    // JSON: --candidate 0 指定時は candidate_count=1, total_candidate_count=全候補数
    let ex_sel = cli(&ws, &["explain", &s_h, "--candidate", "0"]);
    assert_eq!(ex_sel.exit_code, 0, "stderr: {}", ex_sel.stderr);
    let ex_sel_env = parse_env(&ex_sel)?;
    let f3 = &ex_sel_env.findings[3].detail;
    assert_eq!(wire_field(f3, "candidate_count"), Some(&WireJson::Nat(1)));
    assert_eq!(
        wire_field(f3, "total_candidate_count"),
        Some(&WireJson::Nat(s_env.candidates.len() as u64))
    );

    // Human: 生 JSON オブジェクトや二重 (cost=X) (cost=X) を出さず、値と主要セクションを表示
    let ex_h = cli(&ws, &["explain", &s_h, "--full-evidence", "-H"]);
    assert_eq!(ex_h.exit_code, 0, "stderr: {}", ex_h.stderr);
    assert!(
        !ex_h.stdout.contains("{\"kind\":"),
        "human output must decode candidate values instead of raw JSON: {}",
        ex_h.stdout
    );
    assert!(
        !ex_h.stdout.contains("(cost=1) (cost=1)") && !ex_h.stdout.contains("(cost=2) (cost=2)"),
        "duplicate cost suffix must be suppressed: {}",
        ex_h.stdout
    );
    assert!(ex_h.stdout.contains("Candidates"), "{}", ex_h.stdout);
    assert!(ex_h.stdout.contains("Full Evidence"), "{}", ex_h.stdout);

    // 2. verify undetermined -> explain -H が Missing Slots と Next Actions を描画する
    let ws_miss = setup_multi_cand_ws("explain_miss")?;
    ws_miss.write(
        "maps/m.archmap",
        r#"
archmap FinMap using Fin {
  origin o1 observed via static_analysis @ "src/main.rs:1-2";
  snapshot s0 by o1 {
    subject n1: Node { mode = Mode.A; score = 10; }
  }
}
"#,
    )?;
    let lk2 = cli(&ws_miss, &["lock"]);
    assert_eq!(lk2.exit_code, 0, "stderr: {}", lk2.stderr);
    let v_out = cli(&ws_miss, &["verify", "--snapshot", "s0"]);
    assert_eq!(v_out.exit_code, 2, "stderr: {}", v_out.stderr);
    let v_env = parse_env(&v_out)?;
    assert_eq!(v_env.verdict, Verdict::Undetermined);
    let v_h = v_env.handle.unwrap();

    let v_ex_h = cli(&ws_miss, &["explain", &v_h, "-H"]);
    assert_eq!(v_ex_h.exit_code, 0, "stderr: {}", v_ex_h.stderr);
    assert!(v_ex_h.stdout.contains("Missing Slots"), "{}", v_ex_h.stdout);
    assert!(v_ex_h.stdout.contains("missing ("), "{}", v_ex_h.stdout);
    assert!(v_ex_h.stdout.contains("Next Actions"), "{}", v_ex_h.stdout);
    Ok(())
}

#[test]
fn help_status_human_and_no_debug_or_banned_vocab() -> TRes {
    let ws = setup_multi_cand_ws("help_status_h")?;

    let help_h = cli(&ws, &["help", "-H"]);
    assert_eq!(help_h.exit_code, 0, "stderr: {}", help_h.stderr);
    assert!(
        !help_h.stdout.trim_start().starts_with('{'),
        "help -H must render human text, got: {}",
        help_h.stdout
    );
    assert!(help_h.stdout.contains("global_flags:"), "{}", help_h.stdout);
    assert!(help_h.stdout.contains("- verify:"), "{}", help_h.stdout);

    let status_h = cli(&ws, &["status", "-H"]);
    assert_eq!(status_h.exit_code, 0, "stderr: {}", status_h.stderr);
    assert!(
        !status_h.stdout.trim_start().starts_with('{'),
        "status -H must render human text, got: {}",
        status_h.stdout
    );
    assert!(
        status_h.stdout.contains("freshness="),
        "{}",
        status_h.stdout
    );
    assert!(
        status_h.stdout.contains("snapshots:"),
        "{}",
        status_h.stdout
    );

    // アンカー更新による stale_content で Debug 名 `StaleContent {` が出ないこと
    fs::write(ws.root.join("src/main.rs"), "fn changed_anchor_line() {}\n")?;
    let st_stale = cli(&ws, &["status"]);
    let st_env = parse_env(&st_stale)?;
    assert_eq!(st_env.verdict, Verdict::Refuted);
    for f in &st_env.findings {
        assert!(!f.title.contains("StaleContent {"));
        assert!(!f.title.contains("MissingFile {"));
    }

    // diff --impact -> explain に禁止語 `無効化錐` や `IrDeclKind::` が混入しないこと
    let d_out = cli(&ws, &["diff", "--impact", "--changed", "src/main.rs"]);
    assert_eq!(d_out.exit_code, 0, "stderr: {}", d_out.stderr);
    let d_env = parse_env(&d_out)?;
    assert!(!d_out.stdout.contains("IrDeclKind::"));
    let d_h = d_env.handle.unwrap();
    let d_ex = cli(&ws, &["explain", &d_h, "-H"]);
    assert_eq!(d_ex.exit_code, 0, "stderr: {}", d_ex.stderr);
    assert!(!d_ex.stdout.contains("無効化錐"), "{}", d_ex.stdout);
    assert!(!d_ex.stdout.contains("IrDeclKind::"), "{}", d_ex.stdout);

    // 型チェックエラーに `ResolvedType::` を露出しないこと
    ws.write(
        "laws/l.law",
        r#"
law FinLaw using Fin {
  invariant required bad_ty(n: Node) { n.mode + 1 == 0 }
}
"#,
    )?;
    let bad_chk = cli(&ws, &["check"]);
    assert_ne!(bad_chk.exit_code, 0);
    let chk_env = parse_env(&bad_chk)?;
    assert!(
        !chk_env.summary.is_empty() || bad_chk.stdout.contains("type_mismatch"),
        "{}",
        bad_chk.stdout
    );
    assert!(
        !bad_chk.stdout.contains("ResolvedType::"),
        "{}",
        bad_chk.stdout
    );
    assert!(
        !bad_chk.stderr.contains("ResolvedType::"),
        "{}",
        bad_chk.stderr
    );
    Ok(())
}

#[test]
fn limit_override_preserves_ir_digest_handle_reusability_cache_isolation_and_explain_rerun() -> TRes
{
    let ws = TempWs::new("limit_ir_digest_stability")?;
    let schema = r#"
schema LimS version 1 {
  entity Svc "service" {
    db_ms: Z "db timeout";
    req_ms: Z "request timeout";
  }
}
"#;
    let law = r#"
law LimL using LimS {
  invariant required within_budget(s: Svc) { s.db_ms <= s.req_ms and s.db_ms >= 50 }
  change tune_db(s: Svc, d: Z) {
    fix s.req_ms;
    allow s.db_ms = s.db_ms + d cost 1;
    goal d >= -200 and d <= 0;
  }
}
"#;
    let map = r#"
archmap LimM using LimS {
  origin o1 observed via static_analysis @ "src/main.rs:1-2";
  snapshot s0 by o1 {
    subject api: Svc { db_ms = 300; req_ms = 250; }
  }
}
"#;
    ws.setup_ws(schema, law, map)?;
    assert_eq!(cli(&ws, &["lock"]).exit_code, 0);

    // 1. Run solve with non-default --limit max_enum_points=4096
    let solve_big = cli(
        &ws,
        &[
            "solve",
            "--limit",
            "max_enum_points=4096",
            "--change",
            "LimL.tune_db",
            "--snapshot",
            "s0",
        ],
    );
    assert_eq!(solve_big.exit_code, 0, "stdout={}", solve_big.stdout);
    let env_big = parse_env(&solve_big)?;
    let handle_big = env_big.handle.clone().expect("solve handle");

    // 2. verify --on <h>#0 WITHOUT --limit must succeed (no stale_handle exit 65)
    let ver_on = cli(
        &ws,
        &[
            "verify",
            "--snapshot",
            "s0",
            "--on",
            &format!("{handle_big}#0"),
        ],
    );
    assert_eq!(
        ver_on.exit_code, 0,
        "verify --on without --limit must not fail with stale_handle: {}",
        ver_on.stdout
    );

    // 3. explain <h> WITHOUT --limit must report ir_sync=matched (no false drifted warning)
    let exp_ok = cli(&ws, &["explain", &handle_big]);
    assert_eq!(exp_ok.exit_code, 0, "stdout={}", exp_ok.stdout);
    let env_exp_ok = parse_env(&exp_ok)?;
    assert_eq!(
        wire_field(&env_exp_ok.findings[0].detail, "ir_sync"),
        Some(&WireJson::Str("matched".to_owned())),
        "explain without --limit must match ir_digest: {:?}",
        env_exp_ok.findings
    );

    // 4. Cache isolation: smaller --limit max_enum_points=4 must NOT reuse cached solve_big result
    let solve_small = cli(
        &ws,
        &[
            "solve",
            "--limit",
            "max_enum_points=4",
            "--change",
            "LimL.tune_db",
            "--snapshot",
            "s0",
        ],
    );
    assert_eq!(
        solve_small.exit_code, 2,
        "smaller --limit must not hit larger-limit cache: {}",
        solve_small.stdout
    );
    let env_small = parse_env(&solve_small)?;
    assert_ne!(env_small.handle, env_big.handle);

    // 5. After real .archmap drift, verify --on returns stale_handle (65) and explain includes --limit in rerun command
    ws.write(
        "maps/m.archmap",
        r#"
archmap LimM using LimS {
  origin o1 observed via static_analysis @ "src/main.rs:1-2";
  snapshot s0 by o1 {
    subject api: Svc { db_ms = 320; req_ms = 250; }
  }
}
"#,
    )?;
    let ver_stale = cli(
        &ws,
        &[
            "verify",
            "--snapshot",
            "s0",
            "--on",
            &format!("{handle_big}#0"),
        ],
    );
    assert_eq!(ver_stale.exit_code, 65, "stdout={}", ver_stale.stdout);
    assert_eq!(parse_env(&ver_stale)?.issues[0].code, "stale_handle");

    let exp_drift = cli(&ws, &["explain", &handle_big]);
    assert_eq!(exp_drift.exit_code, 0, "stdout={}", exp_drift.stdout);
    let env_drift = parse_env(&exp_drift)?;
    assert_eq!(
        wire_field(&env_drift.findings[0].detail, "ir_sync"),
        Some(&WireJson::Str("drifted".to_owned()))
    );
    assert!(
        env_drift.next_actions.iter().any(|a| matches!(
            a,
            archsig_ir::NextAction::RunCommand { command, .. }
                if command.contains("--limit max_enum_points=4096")
        )),
        "drifted explain next_actions must preserve --limit override: {:?}",
        env_drift.next_actions
    );
    Ok(())
}
