//! `archsig` 実バイナリ E2E: 代表規模（240+ subjects / 1,200+ atoms）実行・並列決定性検証。

use crate::e2e_common::{TRes, TempWs, arr_field, num_field, parse_envelope, run_bin, str_field};
use std::fmt::Write as _;

#[test]
fn real_binary_representative_scale_240_subjects_1200_atoms() -> TRes {
    let ws = TempWs::new("scale_240")?;
    let schema = r#"
schema LargeSvc version 1 {
  entity ServiceNode "service node" {
    tier: Q "layer";
    weight: Q "weight";
    limit_cap: Q "limit_cap";
    auth_enabled: Bool "auth";
    audit_enabled: Bool "audit";
  }
}
"#;
    let law = r#"
law ScalePolicy using LargeSvc {
  invariant required within_budget(n: ServiceNode) {
    n.weight <= n.limit_cap and n.tier >= 1
  }
  invariant required hardened(n: ServiceNode) when n.tier >= 2 {
    n.auth_enabled and n.audit_enabled
  }
}
"#;
    let mut map = String::from(
        "archmap LargeMap using LargeSvc {\n  origin scanner observed via static_analysis @ \"src/main.rs:1-4\";\n  snapshot v_large by scanner {\n",
    );
    // 240 subjects * 5 fields = 1,200 atoms (1 intentional refutation on svc_239)
    for i in 0..240usize {
        let tier = (i % 4) + 1;
        let audit = if i == 239 { "false" } else { "true" };
        let _ = writeln!(
            map,
            "    subject svc_{i:03}: ServiceNode {{ tier = {tier}; weight = {}; limit_cap = 100; auth_enabled = true; audit_enabled = {audit}; }}",
            (i % 50) + 1
        );
    }
    map.push_str("  }\n}\n");
    ws.setup_ws(schema, law, &map)?;

    let j1 = run_bin(
        &ws,
        &[
            "verify",
            "--snapshot",
            "v_large",
            "--target",
            "ScalePolicy.within_budget",
            "--target",
            "ScalePolicy.hardened",
            "--jobs",
            "1",
            "--no-cache",
        ],
    )?;
    let j4 = run_bin(
        &ws,
        &[
            "verify",
            "--snapshot",
            "v_large",
            "--target",
            "ScalePolicy.within_budget",
            "--target",
            "ScalePolicy.hardened",
            "--jobs",
            "4",
            "--no-cache",
        ],
    )?;
    assert_eq!(j1.exit_code, 1, "stdout={}", j1.stdout);
    assert_eq!(j1.stdout, j4.stdout);

    let env = parse_envelope(&j1)?;
    assert_eq!(str_field(&env, "verdict")?, "refuted");
    assert_eq!(num_field(&env, "exit_code")?, 1);
    let findings = arr_field(&env, "findings")?;
    assert_eq!(findings.len(), 1);
    assert!(j1.stdout.contains("svc_239"), "stdout={}", j1.stdout);

    let handle = str_field(&env, "handle")?;
    let tri_out = run_bin(&ws, &["triage", "--snapshot", "v_large"])?;
    let tri = parse_envelope(&tri_out)?;
    assert_eq!(num_field(&tri, "exit_code")?, 1, "tri={}", tri_out.stdout);
    assert_eq!(str_field(&tri, "verdict")?, "refuted");
    assert!(!arr_field(&tri, "findings")?.is_empty());

    let po = parse_envelope(&run_bin(&ws, &["plan-obs", "--from", handle])?)?;
    assert_eq!(num_field(&po, "exit_code")?, 0);
    assert!(arr_field(&po, "missing_slots")?.is_empty());
    Ok(())
}
