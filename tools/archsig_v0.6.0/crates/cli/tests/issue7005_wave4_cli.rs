//! Issue #7005 Wave 4 (P-14 CLI): `archsig verify` の既定 50 件上限・`--max-violations <N>`・
//! `--all-violations`・キャッシュ分離・`-H` 出力・競合/不正値（exit 64）回帰テスト。

use crate::common;

use archsig_ir::{Verdict, WireJson, WireJsonExt};
use common::{TRes, TempWs, cli, parse_env};

fn setup_70_violations_ws(name: &str) -> TRes<TempWs> {
    let ws = TempWs::new(name)?;
    let schema = "schema VSch version 1 {\n  entity Item \"item\" {\n    v: Z \"v\";\n  }\n}\n";
    let law = "law VLaw using VSch {\n  invariant required positive(it: Item) { it.v > 0 }\n}\n";
    let mut map = String::from(
        "archmap VMap using VSch {\n  origin o1 observed via static_analysis @ \"src/a.rs:1-2\";\n  snapshot s0 by o1 {\n",
    );
    for i in 0..70 {
        map.push_str(&format!("    subject item_{i:02}: Item {{ v = -1; }}\n"));
    }
    map.push_str("    subject item_ok: Item { v = 5; }\n  }\n}\n");
    ws.setup_ws(schema, law, &map)?;
    Ok(ws)
}

#[test]
fn p14_cli_verify_default_50_max_violations_all_violations_cache_and_errors() -> TRes<()> {
    let ws = setup_70_violations_ws("i7005_w4_p14_cli")?;

    // 1. 既定: 50 件表示・total_violations=70・truncated=true
    let out_def = cli(&ws, &["verify", "--snapshot", "s0"]);
    assert_eq!(out_def.exit_code, 1, "stderr={}", out_def.stderr);
    let env_def = parse_env(&out_def)?;
    assert_eq!(env_def.verdict, Verdict::Refuted);
    assert_eq!(env_def.findings.len(), 50);
    assert!(env_def.summary.contains("50 of 70"));
    assert!(env_def.summary.contains("truncated"));
    let first_detail = env_def.findings[0].detail.as_obj("d")?;
    assert_eq!(
        first_detail.get("total_violations"),
        Some(&WireJson::Nat(70))
    );
    assert_eq!(first_detail.get("truncated"), Some(&WireJson::Bool(true)));

    // 2. `--max-violations 5`（キャッシュ有効のままでも既定 50 と分離して 5 件返ること）
    let out_5 = cli(
        &ws,
        &["verify", "--snapshot", "s0", "--max-violations", "5"],
    );
    assert_eq!(out_5.exit_code, 1);
    let env_5 = parse_env(&out_5)?;
    assert_eq!(env_5.findings.len(), 5);
    assert!(env_5.summary.contains("5 of 70"));
    assert_ne!(env_def.handle, env_5.handle);

    // 3. `--all-violations`（70 件全件・truncated=false）
    let out_all = cli(&ws, &["verify", "--snapshot", "s0", "--all-violations"]);
    assert_eq!(out_all.exit_code, 1);
    let env_all = parse_env(&out_all)?;
    assert_eq!(env_all.findings.len(), 70);
    assert!(!env_all.summary.contains("truncated"));
    let all_detail = env_all.findings[69].detail.as_obj("d")?;
    assert_eq!(all_detail.get("violation_index"), Some(&WireJson::Nat(69)));
    assert_eq!(all_detail.get("total_violations"), Some(&WireJson::Nat(70)));
    assert_eq!(all_detail.get("truncated"), Some(&WireJson::Bool(false)));

    // 4. `-H` 人間向け出力に件数と打ち切り案内が出ること
    let out_h = cli(&ws, &["verify", "--snapshot", "s0", "-H"]);
    assert_eq!(out_h.exit_code, 1);
    assert!(out_h.stdout.contains("50 of 70"));
    assert!(out_h.stdout.contains("--all-violations"));

    // 5. `--max-violations 0` / 非整数 / `--max-violations`+`--all-violations` / `--all-violations`+`--all-words` は exit 64
    for bad_args in [
        vec!["verify", "--snapshot", "s0", "--max-violations", "0"],
        vec!["verify", "--snapshot", "s0", "--max-violations", "abc"],
        vec![
            "verify",
            "--snapshot",
            "s0",
            "--max-violations",
            "5",
            "--all-violations",
        ],
        vec![
            "verify",
            "--snapshot",
            "s0",
            "--all-violations",
            "--all-words",
        ],
    ] {
        let out = cli(&ws, &bad_args);
        assert_eq!(
            out.exit_code, 64,
            "expected exit 64 for {bad_args:?}, got {}: stdout={} stderr={}",
            out.exit_code, out.stdout, out.stderr
        );
    }
    Ok(())
}
