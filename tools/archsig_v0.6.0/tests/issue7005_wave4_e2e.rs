//! Issue #7005 Wave 4 実バイナリ E2E テスト（`verify` 既定 50 件・`--max-violations`・`--all-violations`・`--full-evidence`）。

use crate::e2e_common::{
    TempWs, arr_field, field, num_field, parse_envelope, run_bin_in, str_field,
};
use archsig_common::json::JValue;

type TRes<T = ()> = Result<T, Box<dyn std::error::Error>>;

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
