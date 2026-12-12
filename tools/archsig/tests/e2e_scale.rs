//! `archsig` 実バイナリ代表規模ベンチマーク（240+ subjects / 1,200+ atoms・Ariadne DAG キャッシュ）。

use crate::e2e_common::TRes;
use crate::e2e_common::TempWs;
use crate::e2e_common::arr_field;
use crate::e2e_common::num_field;
use crate::e2e_common::parse_envelope;
use crate::e2e_common::run_bin;
use crate::e2e_common::str_field;
use std::fmt::Write as _;

// --- merged from e2e_scale ---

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

// --- merged from issue6931_scale_bench ---

fn build_240_subject_20_patch_ws(patch7_x2_val: i64) -> (String, String, String) {
    let mut schema = String::from("schema ScaleCoupled version 1 {\n");
    for i in 0..20usize {
        let _ = writeln!(
            schema,
            "  entity P{i:02} \"p{i}\" {{ x0: Q \"x0\"; x1: Q \"x1\"; x2: Q \"x2\"; x3: Q \"x3\"; bnd: Q \"b\"; edge: Q \"e\"; }}"
        );
    }
    schema.push_str(
        "  entity LeafItem \"leaf\" { weight: Q \"w\"; cap: Q \"c\"; tier: Q \"t\"; ok: Bool \"ok\"; flag: Bool \"f\"; }\n}\n",
    );

    let mut law = String::from("law ScaleLaw20 using ScaleCoupled {\n");
    for i in 0..20usize {
        let _ = writeln!(
            law,
            "  expose exp_{i:02}(p: P{i:02}) {{ reads p.x0, p.x1, p.x2, p.x3, p.bnd, p.edge; }}"
        );
        if i == 0 || i == 10 {
            let _ = writeln!(
                law,
                "  invariant required loc_{i:02}(p: P{i:02}) {{ p.x0 - p.bnd == 0 and p.x1 - p.x0 - p.edge == 0 and p.x1 == 1 and p.x2 + p.x3 == 2 }}"
            );
        } else if i == 5 || i == 15 {
            let _ = writeln!(
                law,
                "  invariant required loc_{i:02}(p: P{i:02}) {{ p.x0 - p.bnd == 0 and p.x1 - p.x0 + p.edge == 0 and p.x1 == 0 and p.x2 + p.x3 == 2 }}"
            );
        } else {
            let _ = writeln!(
                law,
                "  invariant required loc_{i:02}(p: P{i:02}) {{ p.x0 - p.bnd == 0 and p.x1 - p.x0 == 1 and p.x2 + p.x3 == 2 }}"
            );
        }
        if i + 1 < 20 {
            let _ = writeln!(
                law,
                "  invariant required link_{i:02}(a: P{i:02}, b: P{next:02}) {{ a.bnd == b.bnd }}",
                next = i + 1
            );
        }
    }

    let mut target_args = Vec::new();
    for i in 0..20usize {
        target_args.push(format!("ScaleLaw20.loc_{i:02}"));
        if i + 1 < 20 {
            target_args.push(format!("ScaleLaw20.link_{i:02}"));
        }
    }

    law.push_str("  change repair_chain(\n");
    for i in 0..20usize {
        let _ = writeln!(
            law,
            "    p{i:02}: P{i:02}, x{i:02}_0: Q, x{i:02}_1: Q, x{i:02}_3: Q, b{i:02}: Q,"
        );
    }
    law.push_str("    e00: Q, e05: Q, e10: Q, e15: Q\n  ) {\n");
    for i in 0..20usize {
        let _ = writeln!(law, "    allow p{i:02}.x0 = x{i:02}_0 cost 0;");
        let _ = writeln!(law, "    allow p{i:02}.x1 = x{i:02}_1 cost 0;");
        let _ = writeln!(law, "    allow p{i:02}.x3 = x{i:02}_3 cost 0;");
        let _ = writeln!(law, "    allow p{i:02}.bnd = b{i:02} cost 0;");
    }
    law.push_str("    allow p00.edge = e00 cost 2;\n");
    law.push_str("    allow p05.edge = e05 cost 3;\n");
    law.push_str("    allow p10.edge = e10 cost 4;\n");
    law.push_str("    allow p15.edge = e15 cost 5;\n  }\n");
    law.push_str("  invariant required leaf_cap(l: LeafItem) { l.weight <= l.cap and l.tier >= 1 and l.ok and l.flag }\n}\n");

    let mut map = String::from(
        "archmap ScaleCoupledMap using ScaleCoupled {\n  origin o observed via static_analysis @ \"src/main.rs:1\";\n  snapshot v_coupled by o {\n",
    );
    // 20 パッチ × 6 atoms = 120 atoms, 220 LeafItem × 5 atoms = 1,100 atoms -> 合計 240 subjects / 1,220 atoms
    for i in 0..20usize {
        let x2_v = if i == 7 { patch7_x2_val } else { 0 };
        let _ = writeln!(
            map,
            "    subject n{i:02}: P{i:02} {{ x0 = 0; x1 = 0; x2 = {x2_v}; x3 = 0; bnd = 0; edge = 0; }}"
        );
    }
    for j in 0..220usize {
        let _ = writeln!(
            map,
            "    subject leaf_{j:03}: LeafItem {{ weight = {}; cap = 100; tier = 2; ok = true; flag = true; }}",
            (j % 40) + 1
        );
    }
    map.push_str("  }\n}\n");
    (schema, law, map)
}

#[test]
fn real_binary_coupled_240_subjects_1220_atoms_ariadne_dag_cache() -> TRes {
    let ws = TempWs::new("coupled_240")?;
    let (s, l, m1) = build_240_subject_20_patch_ws(0);
    ws.setup_ws(&s, &l, &m1)?;

    let mut targets_args: Vec<String> = Vec::new();
    for i in 0..20usize {
        targets_args.push("--target".to_owned());
        targets_args.push(format!("ScaleLaw20.loc_{i:02}"));
        if i + 1 < 20 {
            targets_args.push("--target".to_owned());
            targets_args.push(format!("ScaleLaw20.link_{i:02}"));
        }
    }

    let mut base_args = vec![
        "solve".to_owned(),
        "--change".to_owned(),
        "ScaleLaw20.repair_chain".to_owned(),
        "--snapshot".to_owned(),
        "v_coupled".to_owned(),
        "--optimize".to_owned(),
        "scope".to_owned(),
    ];
    base_args.extend(targets_args);

    let warm_ref: Vec<&str> = base_args.iter().map(String::as_str).collect();
    let warm = run_bin(&ws, &warm_ref)?;
    let env_warm = parse_envelope(&warm)?;
    assert_eq!(num_field(&env_warm, "exit_code")?, 0, "{}", warm.stdout);
    assert_eq!(str_field(&env_warm, "verdict")?, "established");
    assert!(ws.root.join(".archsig/cache/subgraph").exists());

    // 1 パッチのみ編集後の再計算: DAG キャッシュ vs --no-cache が 1 バイト一致
    let (_, _, m2) = build_240_subject_20_patch_ws(11);
    ws.write("maps/m.archmap", &m2)?;

    let mut cached_args = base_args.clone();
    cached_args.extend(["--out".to_owned(), "out_c".to_owned()]);
    let cached_ref: Vec<&str> = cached_args.iter().map(String::as_str).collect();
    let res_c = run_bin(&ws, &cached_ref)?;

    let mut nocache_args = base_args;
    nocache_args.extend([
        "--no-cache".to_owned(),
        "--out".to_owned(),
        "out_nc".to_owned(),
    ]);
    let nocache_ref: Vec<&str> = nocache_args.iter().map(String::as_str).collect();
    let res_nc = run_bin(&ws, &nocache_ref)?;

    assert_eq!(res_c.exit_code, 0);
    assert_eq!(res_c.stdout, res_nc.stdout);
    assert_eq!(
        std::fs::read(ws.root.join("out_c/evidence.json"))?,
        std::fs::read(ws.root.join("out_nc/evidence.json"))?
    );
    Ok(())
}
