//! Issue #6918 Pillar 2 & 3: `archsig explain <handle>`（JSON / `-H` / sync / offline）と `solve --why-not` CLI 契約テスト。

use crate::common;

use archsig_ir::{EvidenceDoc, Verdict, WireJson};
use common::{TRes, TempWs, cli, parse_env};
use std::fs;

fn wire_field<'a>(w: &'a WireJson, key: &str) -> Option<&'a WireJson> {
    match w {
        WireJson::Obj(m) => m.get(key),
        _ => None,
    }
}

fn copy_dir_recursive(src: &std::path::Path, dst: &std::path::Path) -> TRes<()> {
    fs::create_dir_all(dst)?;
    for entry in fs::read_dir(src)? {
        let entry = entry?;
        let ty = entry.file_type()?;
        let dst_path = dst.join(entry.file_name());
        if ty.is_dir() {
            copy_dir_recursive(&entry.path(), &dst_path)?;
        } else {
            fs::copy(entry.path(), dst_path)?;
        }
    }
    Ok(())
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
