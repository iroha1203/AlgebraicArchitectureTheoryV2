//! Issue #7005 Wave 3 (S-3 CLI exit 65): 350 段の括弧入れ子 Law を CLI で実行しても
//! スタックオーバーフローせず位置付き `nesting_depth_exceeded`（exit 65 / Verdict::Invalid）を返す回帰テスト。

use crate::common;

use archsig_ir::Verdict;
use common::{TRes, TempWs, cli, parse_env};

#[test]
fn s3_cli_verify_rejects_350_nested_parens_law_with_exit_65() -> TRes<()> {
    let ws = TempWs::new("i7005_w3_s3_cli")?;
    let schema = "schema S version 1 {\n  entity E \"e\" {\n    x: Bool \"x\";\n  }\n}\n";
    let depth = 350usize;
    let law = format!(
        "law L using S {{\n  invariant required deep(e: E) {{ {}e.x{} }}\n}}\n",
        "(".repeat(depth),
        ")".repeat(depth),
    );
    let map = "archmap M using S {\n  origin o1 observed via static_analysis @ \"a.rs:1\";\n  snapshot s0 by o1 {\n    subject e1: E { x = true; }\n  }\n}\n";
    ws.setup_ws(schema, &law, map)?;

    let out = cli(&ws, &["verify", "--snapshot", "s0"]);
    assert_eq!(
        out.exit_code, 65,
        "350-nested Law must return exit 65 (Invalid), got {}: stderr={}",
        out.exit_code, out.stderr
    );
    let env = parse_env(&out)?;
    assert_eq!(env.verdict, Verdict::Invalid);
    assert!(
        env.issues
            .iter()
            .any(|i| i.code == "nesting_depth_exceeded"),
        "expected nesting_depth_exceeded issue, got {:?}",
        env.issues
    );
    Ok(())
}
