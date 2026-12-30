//! `archsig` 実バイナリ E2E 回帰テスト（batch stdin・`explain`・`--why-not`・`verify` 件数制限定フラグ）。

use crate::e2e_common::TRes;
use crate::e2e_common::TempWs;
use crate::e2e_common::arr_field;
use crate::e2e_common::field;
use crate::e2e_common::num_field;
use crate::e2e_common::parse_envelope;
use crate::e2e_common::run_bin_in;
use crate::e2e_common::str_field;
use archsig_common::json::JValue;
use std::fs;
use std::io::Write;
use std::process::Command;
use std::process::Stdio;

// --- merged from issue6913_batch_stdin ---

fn run_bin_with_stdin(
    ws: &TempWs,
    args: &[&str],
    stdin_data: &str,
) -> TRes<crate::e2e_common::BinOutput> {
    let mut child = Command::new(env!("CARGO_BIN_EXE_archsig"))
        .current_dir(&ws.root)
        .args(args)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()?;
    if let Some(mut sin) = child.stdin.take() {
        sin.write_all(stdin_data.as_bytes())?;
    }
    let out = child.wait_with_output()?;
    let exit_code = out
        .status
        .code()
        .ok_or("process terminated without exit code")?;
    Ok(crate::e2e_common::BinOutput {
        exit_code,
        stdout: String::from_utf8(out.stdout)?,
        stderr: String::from_utf8(out.stderr)?,
    })
}

#[test]
fn record_batch_stdin_reads_jsonl_and_rolls_back_on_error() -> TRes {
    let ws = TempWs::new("batch_stdin")?;
    ws.setup_ws(
        "schema S version 1 {\n  entity Invoice {\n    amount: Z \"amt\";\n    discount: Z \"disc\";\n  }\n}\n",
        "law L using S {\n  invariant required cap(i: Invoice) { i.discount <= i.amount }\n}\n",
        "archmap M using S {\n}\n",
    )?;
    ws.write(
        "src/main.rs",
        "fn line1() {}\nfn line2() {}\nfn line3() {}\n",
    )?;

    let stdin_ok = concat!(
        "{\"snapshot\":\"s1\",\"origin\":\"sa_stdin\",\"via\":\"static_analysis\",\"mode\":\"observed\",\"at\":\"src/main.rs:1-1\",\"subject\":\"inv1:Invoice\",\"set\":{\"amount\":\"100\"}}\n",
        "{\"snapshot\":\"s1\",\"origin\":\"sa_stdin\",\"via\":\"static_analysis\",\"mode\":\"observed\",\"at\":\"src/main.rs:2-2\",\"subject\":\"inv1:Invoice\",\"set\":{\"discount\":\"15\"}}\n"
    );
    let out = run_bin_with_stdin(&ws, &["record", "--batch", "-"], stdin_ok)?;
    assert_eq!(
        out.exit_code, 0,
        "stdin batch failed: stdout={} stderr={}",
        out.stdout, out.stderr
    );
    let env = parse_envelope(&out)?;
    assert_eq!(str_field(&env, "verdict")?, "established");

    let map = fs::read_to_string(ws.root.join("maps/m.archmap"))?;
    assert!(
        map.contains("subject inv1: Invoice by sa_stdin @ \"src/main.rs:1-1\""),
        "unexpected map:\n{map}"
    );
    assert!(map.contains("amount = 100;"), "unexpected map:\n{map}");
    assert!(
        map.contains("discount = 15 @ \"src/main.rs:2-2\";"),
        "unexpected map:\n{map}"
    );
    let lock = fs::read_to_string(ws.root.join("archsig.lock"))?;
    assert!(lock.contains("1-1"));
    assert!(lock.contains("2-2"));

    // 失敗バッチを stdin で与えた場合は exit 65 で原子的ロールバック
    let bad_stdin = concat!(
        "{\"snapshot\":\"s1\",\"origin\":\"sa_stdin\",\"via\":\"static_analysis\",\"mode\":\"observed\",\"at\":\"src/main.rs:3-3\",\"subject\":\"inv2:Invoice\",\"set\":{\"amount\":\"50\"}}\n",
        "{\"snapshot\":\"s1\",\"origin\":\"sa_stdin\",\"via\":\"static_analysis\",\"mode\":\"observed\",\"at\":\"src/main.rs:999-999\",\"subject\":\"inv2:Invoice\",\"set\":{\"discount\":\"5\"}}\n"
    );
    let fail = run_bin_with_stdin(&ws, &["record", "--batch", "-"], bad_stdin)?;
    assert_eq!(fail.exit_code, 65);
    let fail_env = parse_envelope(&fail)?;
    let issues = arr_field(&fail_env, "issues")?;
    assert!(!issues.is_empty());
    assert_eq!(fs::read_to_string(ws.root.join("maps/m.archmap"))?, map);
    assert_eq!(fs::read_to_string(ws.root.join("archsig.lock"))?, lock);
    Ok(())
}

// --- merged from issue6918_e2e ---

#[test]
fn real_binary_issue6918_explain_why_not_and_help_16_commands() -> TRes {
    let ws = TempWs::new("issue6918")?;
    let schema = r#"
schema Fin version 1 {
  data Mode "mode" { A "a"; B "b"; C "c"; }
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
}
"#;
    ws.setup_ws(schema, law, map)?;
    assert_eq!(run_bin_in(&ws.root, &["lock"])?.exit_code, 0);

    // 1. `help` は `explain` を含む全 16 コマンドを返し、`explain --help` も終了コード 0。
    let help = run_bin_in(&ws.root, &["help"])?;
    assert_eq!(help.exit_code, 0);
    let help_doc = parse_envelope(&help)?;
    let findings = arr_field(&help_doc, "findings")?;
    let detail = field(&findings[0], "detail")?;
    assert_eq!(arr_field(detail, "commands")?.len(), 16);
    assert_eq!(run_bin_in(&ws.root, &["explain", "--help"])?.exit_code, 0);

    // 2. `solve --change ... --why-not ...`（却下 case exit 1 + 受理 case exit 0）
    let ref_wn = run_bin_in(
        &ws.root,
        &[
            "solve",
            "--change",
            "FinLaw.fix_node",
            "--snapshot",
            "s0",
            "--why-not",
            "n1.pinned=false,n1.mode=Mode.C",
        ],
    )?;
    assert_eq!(ref_wn.exit_code, 1);
    let ref_doc = parse_envelope(&ref_wn)?;
    assert_eq!(str_field(&ref_doc, "verdict")?, "refuted");
    let handle = str_field(&ref_doc, "handle")?.to_owned();

    let ok_wn = run_bin_in(
        &ws.root,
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
    )?;
    assert_eq!(ok_wn.exit_code, 0);
    assert!(ok_wn.stdout.contains("[ESTABLISHED] solve"));

    // 3. `archsig explain <handle>`（JSON + `-H`）
    let ex_json = run_bin_in(&ws.root, &["explain", &handle])?;
    assert_eq!(ex_json.exit_code, 0, "stderr={}", ex_json.stderr);
    let ex_doc = parse_envelope(&ex_json)?;
    assert_eq!(str_field(&ex_doc, "command")?, "explain");
    assert_eq!(str_field(&ex_doc, "verdict")?, "established");
    assert_eq!(str_field(&ex_doc, "handle")?, handle.as_str());

    let ex_human = run_bin_in(&ws.root, &["explain", &handle, "-H"])?;
    assert_eq!(ex_human.exit_code, 0);
    assert!(ex_human.stdout.contains("1. Observed Facts & Sources"));
    assert!(ex_human.stdout.contains("4. Re-evaluation & Verification"));

    // 無効ハンドルは exit 65
    let bad = run_bin_in(&ws.root, &["explain", "h_ver_000000000000"])?;
    assert_eq!(bad.exit_code, 65);

    // 4. Issue #7005 Wave 2 実バイナリ E2E: S-1 自由パラメータ goal 連立（a1.x=2,4,6）と S-2 未指定固定競合帰属
    let ws_alg = TempWs::new("issue7005_wave2_e2e")?;
    ws_alg.setup_ws(
        r#"schema Alg version 1 { entity Pair "pair" { x: Z "x"; y: Z "y"; } }"#,
        r#"law L using Alg {
  invariant required any(a: Pair) { a.y == a.y }
  change c(a: Pair, p: Z, q: Z) { allow a.x = p + q; goal p == q; }
  change coupled(a: Pair, p: Z) { allow a.x = 2 * p; allow a.y = p + 1; }
}"#,
        r#"archmap M using Alg {
  origin o observed via static_analysis @ "src/main.rs:1";
  snapshot s0 by o { subject a1: Pair { x = 0; y = 1; } }
}"#,
    )?;
    for val in ["a1.x=2", "a1.x=4", "a1.x=6"] {
        let out = run_bin_in(
            &ws_alg.root,
            &[
                "solve",
                "--change",
                "L.c",
                "--snapshot",
                "s0",
                "--why-not",
                val,
                "--no-cache",
            ],
        )?;
        assert_eq!(
            out.exit_code, 0,
            "S-1 {val} must succeed (0), got {}: {}",
            out.exit_code, out.stdout
        );
    }
    let out_pinned = run_bin_in(
        &ws_alg.root,
        &[
            "solve",
            "--change",
            "L.coupled",
            "--snapshot",
            "s0",
            "--why-not",
            "a1.y=3",
            "--no-cache",
        ],
    )?;
    assert_eq!(out_pinned.exit_code, 1);
    assert!(
        out_pinned.stdout.contains("pinned_unspecified_slots")
            && out_pinned.stdout.contains("a1.x=0"),
        "S-2 conflict must attribute baseline-pinned a1.x=0: {}",
        out_pinned.stdout
    );
    Ok(())
}

// --- merged from issue7005_wave4_e2e ---

#[test]
fn real_binary_issue7005_wave4_verify_multi_violations_and_flags() -> TRes {
    let ws = TempWs::new("issue7005_wave4")?;
    let schema = "schema E2eV version 1 {\n  entity Item \"item\" {\n    v: Z \"v\";\n  }\n}\n";
    let law = "law E2eVLaw using E2eV {\n  invariant required pos(it: Item) { it.v > 0 }\n}\n";
    let mut map = String::from(
        "archmap E2eVMap using E2eV {\n  origin o1 observed via static_analysis @ \"src/main.rs:1-2\";\n  snapshot s0 by o1 {\n",
    );
    for i in 0..70 {
        map.push_str(&format!("    subject item_{i:02}: Item {{ v = -1; }}\n"));
    }
    map.push_str("  }\n}\n");
    ws.setup_ws(schema, law, &map)?;
    assert_eq!(run_bin_in(&ws.root, &["lock"])?.exit_code, 0);

    // 1. 既定: 50 件 + total_violations=70 + truncated=true
    let def = run_bin_in(&ws.root, &["verify", "--snapshot", "s0"])?;
    assert_eq!(def.exit_code, 1);
    let def_doc = parse_envelope(&def)?;
    assert_eq!(str_field(&def_doc, "verdict")?, "refuted");
    assert_eq!(arr_field(&def_doc, "findings")?.len(), 50);
    assert!(str_field(&def_doc, "summary")?.contains("50 of 70"));

    // 2. `--max-violations 3`
    let m3 = run_bin_in(
        &ws.root,
        &["verify", "--snapshot", "s0", "--max-violations", "3"],
    )?;
    assert_eq!(m3.exit_code, 1);
    let m3_doc = parse_envelope(&m3)?;
    assert_eq!(arr_field(&m3_doc, "findings")?.len(), 3);
    assert!(str_field(&m3_doc, "summary")?.contains("3 of 70"));

    // 3. `--all-violations --full-evidence`
    let all = run_bin_in(
        &ws.root,
        &[
            "verify",
            "--snapshot",
            "s0",
            "--all-violations",
            "--full-evidence",
        ],
    )?;
    assert_eq!(all.exit_code, 1);
    let all_doc = parse_envelope(&all)?;
    let findings = arr_field(&all_doc, "findings")?;
    assert_eq!(findings.len(), 70);
    let ev = field(&all_doc, "evidence")?;
    let certs = field(ev, "certificates")?;
    let vv = field(certs, "verify_violations")?;
    assert_eq!(num_field(vv, "total_violations")?, 70);
    assert_eq!(num_field(vv, "reported_violations")?, 70);
    assert_eq!(field(vv, "truncated")?.value, JValue::Bool(false));

    // 4. 競合フラグは exit 64
    let conflict = run_bin_in(
        &ws.root,
        &[
            "verify",
            "--snapshot",
            "s0",
            "--max-violations",
            "5",
            "--all-violations",
        ],
    )?;
    assert_eq!(conflict.exit_code, 64);

    Ok(())
}

#[test]
fn real_binary_group_g_diff_impact_changed_stdin_pipe() -> TRes {
    let ws = TempWs::new("group_g_diff_stdin")?;
    let schema = "schema Bank version 1 {\n  entity Account \"acc\" {\n    balance: Z \"balance\";\n    tier: Z \"tier\";\n  }\n}\n";
    let law = "law BankLaw using Bank {\n  invariant required balance_nonneg(a: Account) { a.balance >= 0 }\n  invariant required tier_valid(a: Account) { a.tier >= 1 }\n}\n";
    let map = r#"archmap BankMap using Bank {
  origin bal_src observed via static_analysis @ "src/balance.rs:1-1";
  origin tier_src observed via static_analysis @ "src/tier.rs:1-1";
  snapshot s0 by bal_src {
    subject acc1: Account by bal_src {
      balance = 10 by bal_src;
      tier = 2 by tier_src;
    }
  }
}
"#;
    ws.setup_ws(schema, law, map)?;
    ws.write("src/balance.rs", "pub const BALANCE: i64 = 10;\n")?;
    ws.write("src/tier.rs", "pub const TIER: i64 = 2;\n")?;
    ws.write("src/unmodeled.rs", "pub fn helper() -> i64 { 42 }\n")?;
    assert_eq!(run_bin_in(&ws.root, &["lock"])?.exit_code, 0);

    let direct = run_bin_in(
        &ws.root,
        &[
            "diff",
            "--impact",
            "--changed",
            "src/balance.rs",
            "--changed",
            "src/unmodeled.rs",
        ],
    )?;
    assert_eq!(direct.exit_code, 0);
    let direct_doc = parse_envelope(&direct)?;

    // 1. stdin 改行区切り（CRLF・空行・前後空白含む）が直接指定と完全一致する。
    let piped = run_bin_with_stdin(
        &ws,
        &["diff", "--impact", "--changed", "-"],
        "src/balance.rs\r\n\n  src/unmodeled.rs  \n",
    )?;
    assert_eq!(piped.exit_code, 0, "stderr: {}", piped.stderr);
    let piped_doc = parse_envelope(&piped)?;
    assert_eq!(
        str_field(&piped_doc, "handle")?,
        str_field(&direct_doc, "handle")?
    );
    assert_eq!(
        str_field(&piped_doc, "summary")?,
        str_field(&direct_doc, "summary")?
    );
    assert_eq!(
        arr_field(&piped_doc, "findings")?.len(),
        arr_field(&direct_doc, "findings")?.len()
    );

    // 2. 空 stdin は 0 件として扱い lock report へ暗黙フォールバックしない（stale アンカーが存在しても 0 件）。
    ws.write("src/balance.rs", "pub const BALANCE: i64 = 999;\n")?;
    let empty = run_bin_with_stdin(&ws, &["diff", "--impact", "--changed", "-"], "   \n\n")?;
    assert_eq!(empty.exit_code, 0);
    let empty_doc = parse_envelope(&empty)?;
    assert!(
        arr_field(&empty_doc, "findings")?.is_empty(),
        "empty stdin must not fall back to stale lock anchors"
    );
    ws.write("src/balance.rs", "pub const BALANCE: i64 = 10;\n")?;

    // 3. NUL バイト混入・`--max-file-bytes` 超過は fail-closed (exit 65)。
    let nul = run_bin_with_stdin(
        &ws,
        &["diff", "--impact", "--changed", "-"],
        "src/balance.rs\0bad\n",
    )?;
    assert_eq!(nul.exit_code, 65);

    let big = run_bin_with_stdin(
        &ws,
        &[
            "--max-file-bytes",
            "8",
            "diff",
            "--impact",
            "--changed",
            "-",
        ],
        "src/balance.rs\nsrc/tier.rs\n",
    )?;
    assert_eq!(big.exit_code, 65);

    // 4. 非 UTF-8 バイト列の stdin 入力は fail-closed (exit 65)。
    {
        use std::io::Write;
        use std::process::{Command, Stdio};
        let mut child = Command::new(env!("CARGO_BIN_EXE_archsig"))
            .current_dir(&ws.root)
            .args(["diff", "--impact", "--changed", "-"])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()?;
        if let Some(mut stdin) = child.stdin.take() {
            stdin.write_all(b"src/balance.rs\xff\n")?;
        }
        let out = child.wait_with_output()?;
        assert_eq!(
            out.status.code(),
            Some(65),
            "invalid UTF-8 stdin must fail-closed with exit 65: stdout={}",
            String::from_utf8_lossy(&out.stdout)
        );
    }

    // 5. `--changed -,src/tier.rs` の混在指定で stdin とリテラルパスが合流される。
    let combined = run_bin_with_stdin(
        &ws,
        &["diff", "--impact", "--changed", "-,src/tier.rs"],
        "src/balance.rs\n",
    )?;
    assert_eq!(combined.exit_code, 0, "stderr: {}", combined.stderr);
    let combined_doc = parse_envelope(&combined)?;
    assert_eq!(
        arr_field(&combined_doc, "findings")?.len(),
        2,
        "combined -,src/tier.rs should impact both BankLaw.balance_nonneg and BankLaw.tier_valid"
    );

    // 6. `#8589`: `--changed-diff -` が stdin パイプから Unified Diff を受理し影響宣言を正確に抽出する。
    let piped_diff = run_bin_with_stdin(
        &ws,
        &["diff", "--impact", "--changed-diff", "-"],
        "diff --git a/src/balance.rs b/src/balance.rs\n--- a/src/balance.rs\n+++ b/src/balance.rs\n@@ -1,1 +1,1 @@\n-pub const BALANCE: i64 = 10;\n+pub const BALANCE: i64 = 20;\n",
    )?;
    assert_eq!(piped_diff.exit_code, 0, "stderr: {}", piped_diff.stderr);
    let piped_diff_doc = parse_envelope(&piped_diff)?;
    let diff_cands = arr_field(&piped_diff_doc, "candidates")?;
    assert_eq!(
        diff_cands.len(),
        1,
        "stdin --changed-diff - must impact only BankLaw.balance_nonneg: {diff_cands:?}"
    );

    Ok(())
}
