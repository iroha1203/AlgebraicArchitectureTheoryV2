//! Issue #6930: 複製余代数混合 solve・Fp(1000003) solve・Hensel-Newton Z/Q solve 実 CLI E2E テスト。

use crate::common;

use archsig_ir::Verdict;
use common::{TRes, TempWs, cli, parse_env};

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
