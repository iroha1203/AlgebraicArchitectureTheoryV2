//! Issue #6933: CLI 実バイナリ回帰テスト
//! - `compose --compare-reading --coeff-target Fp(2)` vs `Q`: 例 14.14 定義域交差膨張リーク（exit `1` vs `0`）
//! - `solve --diagnose`: 例 12.10 退化交差警告 `derived_intersection_tor1_nonzero`（exit `0`）
//! - `compose --compare-reading`: 定理 16.32 フレーム不変スペクトル一致（exit `0` vs `1`）
//! - `plan-obs --interpretation`: 例 D.10 パラメータ付きモノドロミー障害 `spectral_monodromy_obstruction`

use crate::common;

use archsig_ir::Verdict;
use common::{TRes, TempWs, cli, parse_env};

#[test]
fn issue6933_cli_modular_tor1_spectral_monodromy_regressions() -> TRes {
    let ws = TempWs::new("issue6933_cli")?;
    let schema = r#"
schema Cli6933 version 1 {
  entity Pair "pair" {
    x: Z "x";
    y: Z "y";
  }
  entity Pt "pt" {
    t: Q "t";
  }
  entity Vec2 "vec2" {
    x: Q "x";
    y: Q "y";
    gain: Q "gain";
  }
}
"#;
    let law_mod = r#"
law CoarsePair using Cli6933 {
  operation op_u(s: Pair) when s.y == 0 {
    s.x' = s.x;
  }
}
law FinePair using Cli6933 {
  operation op_v(s: Pair) when 2 * s.x - s.y == 0 {
    s.x' = s.x;
  }
}
law ModA using Cli6933 {
  invariant required r_a(p: Pt) { p.t == 0/1 }
  change fix_deg(p: Pt, vt: Q) {
    allow p.t = vt cost 1;
  }
}
law ModB using Cli6933 {
  invariant required r_b(p: Pt) { p.t == 0/1 }
}
law PatchA using Cli6933 {
  operation step_a(v: Vec2) {
    v.x' = 2/1 * v.x + v.y;
    v.y' = 3/1 * v.x + 4/1 * v.y;
  }
}
law PatchConj using Cli6933 {
  operation step_conj(v: Vec2) {
    v.x' = -1/1 * v.x - 4/1 * v.y;
    v.y' = 3/1 * v.x + 7/1 * v.y;
  }
}
law PatchBad using Cli6933 {
  operation step_bad(v: Vec2) {
    v.x' = v.x;
    v.y' = v.y;
  }
}
law SwapSys using Cli6933 {
  operation evolve(v: Vec2) {
    v.x' = v.y;
    v.y' = v.gain * v.x;
  }
}
"#;
    let map = r#"
archmap CliMap6933 using Cli6933 {
  origin o1 observed via static_analysis @ "src/main.rs:1-40";
  snapshot v0 by o1 {
    subject p0: Pair { x = 0; y = 0; }
    subject pt0: Pt { t = 1/1; }
    subject s0: Vec2 { x = 1/1; y = 1/1; gain = 1/1; }
  }
  snapshot v_mono by o1 {
    subject s0: Vec2 { x = 1/1; y = 1/1; gain = 1/1; }
  }
  interpretation i_param on v_mono {
    branch br_t(t: Q) where t != 0/1 by o1 {
      s0.gain = t;
    }
  }
}
"#;
    ws.setup_ws(schema, law_mod, map)?;
    ws.write("src/main.rs", "// fixture\n".repeat(45).as_str())?;

    // 1. compose --compare-reading --coeff-target Fp(2) -> exit 1 + modular_domain_expansion_leak
    let r_fp2 = cli(
        &ws,
        &[
            "compose",
            "--compare-reading",
            "--coarse",
            "CoarsePair",
            "--fine",
            "FinePair",
            "--coeff-target",
            "Fp(2)",
            "--snapshot",
            "v0",
            "--out",
            "out_fp2",
        ],
    );
    assert_eq!(r_fp2.exit_code, 1, "{}", r_fp2.stdout);
    let env_fp2 = parse_env(&r_fp2)?;
    assert_eq!(env_fp2.verdict, Verdict::Refuted);
    assert!(
        env_fp2
            .findings
            .iter()
            .any(|f| f.code == "modular_domain_expansion_leak")
    );
    let ev_fp2 = std::fs::read_to_string(ws.root.join("out_fp2/evidence.json"))?;
    assert!(ev_fp2.contains("modular_domain_transport"));

    // 2. 平坦 Q -> exit 0
    let r_q = cli(
        &ws,
        &[
            "compose",
            "--compare-reading",
            "--coarse",
            "CoarsePair",
            "--fine",
            "FinePair",
            "--coeff-target",
            "Q",
            "--snapshot",
            "v0",
        ],
    );
    assert_eq!(r_q.exit_code, 0, "{}", r_q.stdout);

    // 3. solve --diagnose -> exit 0 + derived_intersection_tor1_nonzero + evidence derived_tor1
    let r_tor = cli(
        &ws,
        &[
            "solve",
            "--change",
            "ModA.fix_deg",
            "--snapshot",
            "v0",
            "--diagnose",
            "--out",
            "out_tor",
        ],
    );
    assert_eq!(r_tor.exit_code, 0, "{}", r_tor.stdout);
    let env_tor = parse_env(&r_tor)?;
    assert!(
        env_tor
            .findings
            .iter()
            .any(|f| f.code == "derived_intersection_tor1_nonzero")
    );
    let ev_tor = std::fs::read_to_string(ws.root.join("out_tor/evidence.json"))?;
    assert!(ev_tor.contains("derived_tor1"));

    // 4. compose --compare-reading (Thm 16.32 共役 vs 不一致)
    let r_sp_ok = cli(
        &ws,
        &[
            "compose",
            "--compare-reading",
            "--coarse",
            "PatchA",
            "--fine",
            "PatchConj",
            "--snapshot",
            "v0",
            "--out",
            "out_sp_ok",
        ],
    );
    assert_eq!(r_sp_ok.exit_code, 0, "{}", r_sp_ok.stdout);
    let ev_sp_ok = std::fs::read_to_string(ws.root.join("out_sp_ok/evidence.json"))?;
    assert!(ev_sp_ok.contains("spectral_comparison"));

    let r_sp_bad = cli(
        &ws,
        &[
            "compose",
            "--compare-reading",
            "--coarse",
            "PatchA",
            "--fine",
            "PatchBad",
            "--snapshot",
            "v0",
        ],
    );
    assert_eq!(r_sp_bad.exit_code, 1, "{}", r_sp_bad.stdout);
    let env_sp_bad = parse_env(&r_sp_bad)?;
    assert!(
        env_sp_bad
            .findings
            .iter()
            .any(|f| f.code == "spectral_mode_mismatch")
    );

    // 5. plan-obs --interpretation (Ex D.10 交換2根 -> spectral_monodromy_obstruction)
    let r_mono = cli(
        &ws,
        &[
            "plan-obs",
            "--interpretation",
            "i_param",
            "--snapshot",
            "v_mono",
            "--out",
            "out_mono",
        ],
    );
    assert_eq!(r_mono.exit_code, 0, "{}", r_mono.stdout);
    let env_mono = parse_env(&r_mono)?;
    assert!(
        env_mono
            .findings
            .iter()
            .any(|f| f.code == "spectral_monodromy_obstruction")
    );
    let ev_mono = std::fs::read_to_string(ws.root.join("out_mono/evidence.json"))?;
    assert!(ev_mono.contains("spectral_monodromy"));

    Ok(())
}
