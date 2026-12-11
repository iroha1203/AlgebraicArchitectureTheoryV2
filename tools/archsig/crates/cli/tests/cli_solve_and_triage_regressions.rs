//! CLI `solve`・`triage`・`compose --merge`・並列実行・ロック保護の回帰テスト。

use crate::common::TRes;
use crate::common::TempWs;
use crate::common::cli;
use crate::common::parse_env;
use archsig_ir::UndeterminedCode;
use archsig_ir::Verdict;
use std::fs;

// --- merged from issue6914_cli_regressions ---

#[test]
fn cli_jobs_determinism_and_no_fsync_on_large_verify_and_triage() -> TRes {
    let ws = TempWs::new("jobs_nofsync")?;
    let schema = r#"
schema S version 1 {
  entity Svc "svc" {
    v: Z "v";
    cap: Z "cap";
  }
}
"#;
    let law = r#"
law L using S {
  invariant required bound(s: Svc) { s.v <= s.cap }
  change fix_cap(s: Svc) {
    allow s.v = 1 cost 1;
    allow s.v = 2 cost 1;
  }
}
"#;
    let mut map = String::from(
        "archmap M using S {\n  origin o0 observed via static_analysis @ \"src/a.rs:1-1\";\n  snapshot v0 by o0 {\n",
    );
    let mut candidates = String::new();
    for i in 0..320usize {
        let v = if i == 275 { 10 } else { 1 };
        map.push_str(&format!(
            "    subject s_{i:03}: Svc {{ v = {v}; cap = 5; }}\n"
        ));
        if i == 275 {
            candidates.push_str("    candidate s_275.v = 2 by o0;\n");
        }
    }
    map.push_str(&candidates);
    map.push_str("  }\n}\n");

    ws.write("src/a.rs", "pub fn svc() {}\n")?;
    ws.setup_ws(schema, law, &map)?;
    assert_eq!(cli(&ws, &["--no-fsync", "lock"]).exit_code, 0);

    // 1. 単一不変条件 >= 256 tuples の verify で --jobs 1 vs --jobs 4 の stdout + evidence.json 完全一致
    let v1 = cli(
        &ws,
        &[
            "--locked",
            "--no-cache",
            "--no-fsync",
            "--limit",
            "max_enum_points=10000",
            "--jobs",
            "1",
            "verify",
        ],
    );
    let env1 = parse_env(&v1)?;
    let ev1_path = ws.root.join(env1.evidence_ref.as_deref().unwrap());
    let ev1_bytes = fs::read(&ev1_path)?;

    let v4 = cli(
        &ws,
        &[
            "--locked",
            "--no-cache",
            "--no-fsync",
            "--limit",
            "max_enum_points=10000",
            "--jobs",
            "4",
            "verify",
        ],
    );
    assert_eq!(v1.exit_code, 1);
    assert_eq!(v4.exit_code, v1.exit_code);
    assert_eq!(v4.stdout, v1.stdout);
    let env4 = parse_env(&v4)?;
    let ev4_bytes = fs::read(ws.root.join(env4.evidence_ref.as_deref().unwrap()))?;
    assert_eq!(ev4_bytes, ev1_bytes);

    // 2. `--jobs 1` vs `--jobs 4` で triage の stdout + evidence.json 完全一致
    let t1 = cli(
        &ws,
        &[
            "--no-cache",
            "--no-fsync",
            "--limit",
            "max_enum_points=10000",
            "--jobs",
            "1",
            "triage",
        ],
    );
    let t4 = cli(
        &ws,
        &[
            "--no-cache",
            "--no-fsync",
            "--limit",
            "max_enum_points=10000",
            "--jobs",
            "4",
            "triage",
        ],
    );
    assert_eq!(t1.exit_code, t4.exit_code);
    assert_eq!(t1.stdout, t4.stdout);
    let et1 = parse_env(&t1)?;
    let et4 = parse_env(&t4)?;
    assert_eq!(
        fs::read(ws.root.join(et1.evidence_ref.as_deref().unwrap()))?,
        fs::read(ws.root.join(et4.evidence_ref.as_deref().unwrap()))?
    );

    // 3. ソース改変後は --locked が exit 65 (`lock_stale`) を返す
    ws.write("src/a.rs", "pub fn modified() {}\n")?;
    let stale_v = cli(&ws, &["--locked", "verify"]);
    assert_eq!(stale_v.exit_code, 65);
    let stale_s = cli(&ws, &["status", "--freshness"]);
    assert_eq!(stale_s.exit_code, 1);

    // 4. 320 個体（2^320 > max_enum_points=400）の solve --change L.fix_cap が成分分解で established を返す
    let solve_out = cli(
        &ws,
        &[
            "--no-fsync",
            "--limit",
            "max_enum_points=400",
            "solve",
            "--change",
            "L.fix_cap",
        ],
    );
    assert_eq!(solve_out.exit_code, 0, "solve failed: {}", solve_out.stdout);
    let solve_env = parse_env(&solve_out)?;
    assert_eq!(solve_env.verdict, archsig_ir::Verdict::Established);
    assert!(!solve_env.candidates.is_empty());
    Ok(())
}

// --- merged from issue6930_cli_regressions ---

#[test]
fn e2e_issue6930_mixed_coalgebra_large_fp_and_hensel_newton_cli() -> TRes {
    let ws = TempWs::new("issue6930_cli")?;
    let schema = r#"
schema S version 1 {
  data Mode "モード" { Fast "高速"; Safe "安全"; }
  entity Cfg "設定" {
    mode: Mode "モード";
    limit: Q "上限";
  }
  entity ZNode "整数ノード" {
    val: Z "値";
  }
  entity QNode "有理ノード" {
    val: Q "値";
  }
  entity FpNode "有限体ノード" {
    val: Fp(1000003) "値";
  }
}
"#;
    let law = r#"
law R using S {
  change mixed_fix(c: Cfg, m: Mode, k: Q) {
    allow c.mode = m cost 1;
    allow c.limit = if m == Mode.Safe then k else k * 2 cost 1;
    goal c.limit' == 10;
  }

  change z_obst(n: ZNode, k: Z) {
    allow n.val = k cost 1;
    goal k^2 + 1 == 0;
  }

  change q_half(n: QNode, k: Q) {
    allow n.val = k cost 1;
    goal 4 * k^2 == 1;
  }

  change fp_quad(n: FpNode, k: Fp(1000003)) {
    allow n.val = k cost 1;
    goal k^2 == (9 mod 1000003);
    invertible k - (3 mod 1000003);
  }
}
"#;
    let map = r#"
archmap M using S {
  origin s observed via static_analysis @ "app.rs:1";
  snapshot v0 by s {
    subject c1: Cfg { mode = Mode.Fast; limit = 0; }
    subject z1: ZNode { val = 0; }
    subject q1: QNode { val = 0; }
    subject f1: FpNode { val = 0 mod 1000003; }
  }
}
"#;
    ws.setup_ws(schema, law, map)?;

    // 1. Mixed Mode + Q solve -> exit 0, no __idem_ leakage, verify --on passes
    let mix_out = cli(
        &ws,
        &["solve", "--change", "R.mixed_fix", "--snapshot", "v0"],
    );
    let mix_env = parse_env(&mix_out)?;
    assert_eq!(mix_env.verdict, Verdict::Established, "{}", mix_out.stdout);
    assert_eq!(mix_env.exit_code, 0);
    assert!(!mix_out.stdout.contains("__idem_"));
    let mh = mix_env.handle.as_deref().expect("mixed handle");
    let ev_mix = cli(&ws, &["show", mh, "--evidence"]);
    assert!(ev_mix.stdout.contains("coalgebra_encoding"));
    let ver_mix = cli(
        &ws,
        &["verify", "--snapshot", "v0", "--on", &format!("{mh}#0")],
    );
    assert_eq!(parse_env(&ver_mix)?.verdict, Verdict::Established);

    // 2. Z prime-power obstruction -> exit 1 (Refuted), hensel_local_obstruction finding
    let z_out = cli(&ws, &["solve", "--change", "R.z_obst", "--snapshot", "v0"]);
    let z_env = parse_env(&z_out)?;
    assert_eq!(z_env.verdict, Verdict::Refuted, "{}", z_out.stdout);
    assert_eq!(z_env.exit_code, 1);
    assert!(
        z_env
            .findings
            .iter()
            .any(|f| f.code == "hensel_local_obstruction")
    );

    // 3. Q 4*k^2 = 1 -> exit 0 (Established, ±1/2)
    let q_out = cli(&ws, &["solve", "--change", "R.q_half", "--snapshot", "v0"]);
    let q_env = parse_env(&q_out)?;
    assert_eq!(q_env.verdict, Verdict::Established, "{}", q_out.stdout);
    assert_eq!(q_env.exit_code, 0);
    let qh = q_env.handle.as_deref().expect("q handle");
    assert_eq!(
        parse_env(&cli(
            &ws,
            &["verify", "--snapshot", "v0", "--on", &format!("{qh}#0")]
        ))?
        .verdict,
        Verdict::Established
    );

    // 4. Fp(1000003) k^2 = 9, k != 3 -> exit 0 (unique 1000000 mod 1000003) + fp_groebner cert
    let fp_out = cli(&ws, &["solve", "--change", "R.fp_quad", "--snapshot", "v0"]);
    let fp_env = parse_env(&fp_out)?;
    assert_eq!(fp_env.verdict, Verdict::Established, "{}", fp_out.stdout);
    assert_eq!(fp_env.exit_code, 0);
    assert!(fp_out.stdout.contains("1000000"));
    let fph = fp_env.handle.as_deref().expect("fp handle");
    let ev_fp = cli(&ws, &["show", fph, "--evidence"]);
    assert!(ev_fp.stdout.contains("fp_groebner"));
    assert_eq!(
        parse_env(&cli(
            &ws,
            &["verify", "--snapshot", "v0", "--on", &format!("{fph}#0")]
        ))?
        .verdict,
        Verdict::Established
    );

    Ok(())
}

// --- merged from issue6932_cli_regressions ---

#[test]
fn issue6932_cli_triage_and_compose_symmetry_regressions() -> TRes {
    let ws = TempWs::new("issue6932_cli")?;
    let schema = r#"
schema Cli6932 version 1 {
  entity Ep "ep" {
    phase: Z "phase";
    obs: Text "obs";
  }
  entity Toggle "tog" {
    bit: Z "bit";
    obs: Text "obs";
  }
  entity Node "nd" {
    role: Text "role";
    bit: Z "bit";
  }
}
"#;
    let law = r#"
law R6932 using Cli6932 {
  expose ep_obs(e: Ep) { reads e.obs; }
  operation guarded_bump(e: Ep) when e.phase == 0 {
    e.phase' = 1;
  }

  expose tog_obs(t: Toggle) { reads t.obs; }
  operation toggle(t: Toggle) {
    t.bit' = 1 - t.bit;
  }

  operation fwd(n: Node) when n.role == "primary" {
    n.role' = "standby";
  }
  operation bwd_bad(n: Node) when n.role == "standby" {
    n.role' = "primary";
    n.bit' = 1 - n.bit;
  }
  operation bwd_ok(n: Node) when n.role == "standby" {
    n.role' = "primary";
  }

  correspondence fail_sym(a: Node -> b: Node) {
    map a.role -> b.role;
    map a.bit -> b.bit;
    symmetry swap {
      primary -> standby;
      standby -> primary;
      fwd -> bwd_bad;
      bwd_bad -> fwd;
    }
  }

  correspondence ok_sym(a: Node -> b: Node) {
    map a.role -> b.role;
    symmetry swap {
      primary -> standby;
      standby -> primary;
      fwd -> bwd_ok;
      bwd_ok -> fwd;
    }
  }
}
"#;
    let map = r#"
archmap F6932 using Cli6932 {
  origin o observed via static_analysis @ "cli.rs:1";
  origin p proposed via llm_candidate @ "cli.rs:2";

  snapshot v_conflict by o {
    subject s0: Ep { phase = 0; obs = "ok"; }
    subject s1: Ep { phase = 1; obs = "ok"; }
    candidate alias s0 == s1 by p;
  }

  snapshot v_ex9_9 by o {
    subject t0: Toggle { bit = 0; obs = "same"; }
    subject t1: Toggle { bit = 1; obs = "same"; }
    candidate alias t0 == t1 by p;
  }

  snapshot v_missing by o {
    subject m0: Ep { phase = missing; obs = "ok"; }
    subject m1: Ep { phase = 1; obs = "ok"; }
    candidate alias m0 == m1 by p;
  }

  snapshot v_failover by o {
    subject n0: Node { role = "primary"; bit = 0; }
    subject n1: Node { role = "primary"; bit = 1; }
  }

  snapshot v_failover_b by o {
    subject m0: Node { role = "primary"; bit = 0; }
    subject m1: Node { role = "primary"; bit = 1; }
  }

  snapshot v_failover_miss by o {
    subject n0: Node { role = "primary"; bit = missing; }
    subject n1: Node { role = "primary"; bit = 1; }
  }
}
"#;
    ws.setup_ws(schema, law, map)?;

    // 1. triage --aliases guarded_op_domain_conflict -> exit 1 + evidence.json(totalized_quotient)
    let t_ref = cli(
        &ws,
        &[
            "triage",
            "--aliases",
            "--expose",
            "R6932.ep_obs",
            "--snapshot",
            "v_conflict",
            "--out",
            "out_t_ref",
        ],
    );
    let env_ref = parse_env(&t_ref)?;
    assert_eq!(t_ref.exit_code, 1, "{}", t_ref.stdout);
    assert_eq!(env_ref.verdict, Verdict::Refuted);
    assert!(
        env_ref
            .findings
            .iter()
            .any(|f| f.code == "guarded_op_domain_conflict")
    );
    let ev_t_ref = std::fs::read_to_string(ws.root.join("out_t_ref/evidence.json"))?;
    assert!(ev_t_ref.contains("totalized_quotient"));

    // 2. triage --aliases Ex 9.9 -> exit 0 + normalization_section_missing + evidence.json(normalization_section)
    let t_9_9 = cli(
        &ws,
        &[
            "triage",
            "--aliases",
            "--expose",
            "R6932.tog_obs",
            "--snapshot",
            "v_ex9_9",
            "--out",
            "out_t_99",
        ],
    );
    let env_99 = parse_env(&t_9_9)?;
    assert_eq!(t_9_9.exit_code, 0, "{}", t_9_9.stdout);
    assert_eq!(env_99.verdict, Verdict::Established);
    assert!(
        env_99
            .findings
            .iter()
            .any(|f| f.code == "normalization_section_missing")
    );
    let ev_t_99 = std::fs::read_to_string(ws.root.join("out_t_99/evidence.json"))?;
    assert!(ev_t_99.contains("normalization_section"));

    // 3. triage --aliases missing `?` -> exit 2 + unobserved_dependency
    let t_miss = cli(
        &ws,
        &[
            "triage",
            "--aliases",
            "--expose",
            "R6932.ep_obs",
            "--snapshot",
            "v_missing",
        ],
    );
    let env_miss = parse_env(&t_miss)?;
    assert_eq!(t_miss.exit_code, 2, "{}", t_miss.stdout);
    assert_eq!(env_miss.verdict, Verdict::Undetermined);
    assert!(
        env_miss
            .findings
            .iter()
            .any(|f| f.code == UndeterminedCode::UnobservedDependency.as_str())
    );

    // 4. compose --merge symmetry unsplit -> exit 1 + symmetry_lift_h2_obstruction + evidence.json(holonomy_h2)
    let c_bad = cli(
        &ws,
        &[
            "compose",
            "--merge",
            "--correspondence",
            "R6932.fail_sym",
            "--snapshot",
            "v_failover",
            "--out",
            "out_c_bad",
        ],
    );
    let env_c_bad = parse_env(&c_bad)?;
    assert_eq!(c_bad.exit_code, 1, "{}", c_bad.stdout);
    assert_eq!(env_c_bad.verdict, Verdict::Refuted);
    assert!(
        env_c_bad
            .findings
            .iter()
            .any(|f| f.code == "symmetry_lift_h2_obstruction")
    );
    let ev_c_bad = std::fs::read_to_string(ws.root.join("out_c_bad/evidence.json"))?;
    assert!(ev_c_bad.contains("holonomy_h2"));

    // 5. compose --merge symmetry split -> exit 0 + symmetry_group_section
    let c_ok = cli(
        &ws,
        &[
            "compose",
            "--merge",
            "--correspondence",
            "R6932.ok_sym",
            "--snapshot",
            "v_failover",
            "--out",
            "out_c_ok",
        ],
    );
    let env_c_ok = parse_env(&c_ok)?;
    assert_eq!(c_ok.exit_code, 0, "{}", c_ok.stdout);
    assert_eq!(env_c_ok.verdict, Verdict::Established);
    assert!(
        env_c_ok
            .candidates
            .iter()
            .any(|c| c.kind == "symmetry_group_section")
    );
    let ev_c_ok = std::fs::read_to_string(ws.root.join("out_c_ok/evidence.json"))?;
    assert!(ev_c_ok.contains("holonomy_h2"));

    // 6. compose --assemble symmetry unsplit -> exit 1; missing -> exit 2 (no envelope crash)
    let c_asm_bad = cli(
        &ws,
        &[
            "compose",
            "--assemble",
            "--correspondence",
            "R6932.fail_sym",
            "--snapshots",
            "v_failover,v_failover_b",
        ],
    );
    let env_asm_bad = parse_env(&c_asm_bad)?;
    assert_eq!(c_asm_bad.exit_code, 1, "{}", c_asm_bad.stdout);
    assert_eq!(env_asm_bad.verdict, Verdict::Refuted);
    assert!(
        env_asm_bad
            .findings
            .iter()
            .any(|f| f.code == "symmetry_lift_h2_obstruction")
    );

    let c_asm_miss = cli(
        &ws,
        &[
            "compose",
            "--assemble",
            "--correspondence",
            "R6932.fail_sym",
            "--snapshots",
            "v_failover_b,v_failover_miss",
        ],
    );
    let env_asm_miss = parse_env(&c_asm_miss)?;
    assert_eq!(c_asm_miss.exit_code, 2, "{}", c_asm_miss.stdout);
    assert_eq!(env_asm_miss.verdict, Verdict::Undetermined);
    assert!(!env_asm_miss.missing_slots.is_empty());

    Ok(())
}
