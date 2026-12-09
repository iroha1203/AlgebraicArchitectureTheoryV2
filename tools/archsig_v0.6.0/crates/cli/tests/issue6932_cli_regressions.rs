//! Issue #6932: CLI 実バイナリ回帰テスト
//! - `triage --aliases`: exit `1` (`guarded_op_domain_conflict`), exit `0` + `normalization_section_missing` / `normalization_info_loss`, exit `2` (`unobserved_dependency`)
//! - `compose --merge`: 可逆プロトコル＋`symmetry` の exit `1` (`symmetry_lift_h2_obstruction`), exit `0` (`symmetry_group_section`), `evidence.json` 分離保存

use crate::common;

use archsig_ir::{UndeterminedCode, Verdict};
use common::{TRes, TempWs, cli, parse_env};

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
