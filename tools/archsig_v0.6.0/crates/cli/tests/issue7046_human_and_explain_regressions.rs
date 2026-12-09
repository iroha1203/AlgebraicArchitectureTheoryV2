//! Issue #7046 CLI 回帰テスト: `-H` デコード/重複抑止、`explain` candidate 件数、`status`/`help` 人間向け表示、禁止語彙・Debug 名排除。

use crate::common;

use archsig_ir::{Verdict, WireJson};
use common::{TRes, TempWs, cli, parse_env};
use std::fs;

fn wire_field<'a>(w: &'a WireJson, key: &str) -> Option<&'a WireJson> {
    match w {
        WireJson::Obj(m) => m.get(key),
        _ => None,
    }
}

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
