//! Issue #6918 実バイナリ E2E テスト（`explain <handle>`・`solve --why-not`・`--help` 全 16 コマンド）。

use crate::e2e_common::{TempWs, arr_field, field, parse_envelope, run_bin_in, str_field};

type TRes<T = ()> = Result<T, Box<dyn std::error::Error>>;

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
    assert_eq!(
        run_bin_in(&ws.root, &["explain", "--help"])?.exit_code,
        0
    );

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
    Ok(())
}
