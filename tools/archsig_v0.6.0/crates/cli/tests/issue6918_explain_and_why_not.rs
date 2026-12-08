//! Issue #6918 Pillar 2 & 3: `archsig explain <handle>`（JSON / `-H` / sync / offline）と `solve --why-not` CLI 契約テスト。

mod common;

use archsig_ir::{EvidenceDoc, Verdict, WireJson};
use common::{TRes, TempWs, cli, parse_env};
use std::fs;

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

    // `EvidenceDoc` に `observed_facts` と `applicability_checks` が構造化保存されている。
    let v_ev_bytes = fs::read(ws.root.join(v_env.evidence_ref.as_deref().unwrap()))?;
    let v_ev = EvidenceDoc::from_json_bytes(&v_ev_bytes)?;
    assert!(!v_ev.applicability_checks.is_empty());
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

    let ex_offline = cli(
        &ws,
        &["explain", &v_h, "--workspace", "nonexistent.workspace"],
    );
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
