//! 全 12 必須負例（N-1〜N-12）・全 15 コマンド/形式・全 6 非機能要件（`validation.md §2–§3`）。

use crate::common;

use archsig_common::control::Control;
use archsig_ir::{InterruptKind, NextAction, UndeterminedCode, Verdict};
use common::{TRes, TempWs, cli, cli_ctrl, parse_env};
use std::fs;
use std::path::Path;
use std::sync::{
    Arc,
    atomic::{AtomicI32, Ordering},
};

const STD_SCHEMA: &str = r#"
schema S version 1 {
  entity Acct "acct" {
    bal: Q "bal";
    zbal: Z "zbal";
    modv: Fp(3) "modv";
  }
}
"#;

const STD_LAW: &str = r#"
law Rules using S {
  invariant required bal_ok(a: Acct) { a.bal >= 0 }
  change fix_bal(a: Acct, d: Q) { allow a.bal = a.bal + d; }
  change nl_chg(a: Acct, d: Q) { allow a.bal = a.bal + d; goal a.bal' * a.bal' + 1 == 0; }
}
"#;

const STD_MAP: &str = r#"
archmap M using S {
  origin o0 observed via static_analysis @ "src/main.rs:1-1";
  snapshot v0 by o0 {
    subject a1: Acct { bal = 5; zbal = 1; modv = 1 mod 3; }
  }
}
"#;

#[test]
fn negatives_n1_to_n6_input_types_modes_and_missing() -> TRes {
    // N-1: JSON input rejected (exit 65), never JSON fallback
    let ws1 = TempWs::new("n1_json")?;
    ws1.write("bad.atoms.json", "{\"schema\": \"S\"}")?;
    ws1.write("l.law", STD_LAW)?;
    ws1.write("m.archmap", STD_MAP)?;
    ws1.write("src/main.rs", "fn a() {}\n")?;
    let out_n1 = cli(
        &ws1,
        &[
            "verify",
            "--schema",
            "bad.atoms.json",
            "--law",
            "l.law",
            "--map",
            "m.archmap",
        ],
    );
    assert_eq!(out_n1.exit_code, 65);
    assert_eq!(parse_env(&out_n1)?.verdict, Verdict::Invalid);

    // N-2: old `shigure ...` DSL syntax rejected (exit 65)
    let ws2 = TempWs::new("n2_shigure")?;
    ws2.setup_ws(
        STD_SCHEMA,
        "law L using S {\n  shigure task { foo }\n}\n",
        STD_MAP,
    )?;
    assert_eq!(cli(&ws2, &["verify"]).exit_code, 65);

    // N-3: conclusion_injection identifier + fix/allow conflict (exit 65)
    let ws3 = TempWs::new("n3_ci")?;
    ws3.setup_ws(
        "schema S version 1 {\n  entity E \"e\" { is_violation: Bool \"v\"; }\n}\n",
        STD_LAW,
        "archmap M using S {\n  origin o0 specification via human_adopted note \"s\";\n  snapshot v0 by o0 { subject x: E { is_violation = false; } }\n}\n",
    )?;
    let e_n3 = parse_env(&cli(&ws3, &["status"]))?;
    assert_eq!(e_n3.exit_code, 65);
    assert!(
        e_n3.summary.contains("conclusion_injection")
            || e_n3.issues[0].code == "conclusion_injection"
    );

    // N-4: invalid literals (1.5, -0, 1/0, 2 mod 4) rejected (exit 65)
    for bad_val in ["1.5", "-0", "1/0", "2 mod 4"] {
        let ws4 = TempWs::new("n4_lit")?;
        let bad_map = format!(
            "archmap M using S {{\n  origin o0 specification via human_adopted note \"s\";\n  snapshot v0 by o0 {{ subject a1: Acct {{ bal = {bad_val}; zbal = 1; modv = 1 mod 3; }} }}\n}}\n"
        );
        ws4.setup_ws(STD_SCHEMA, STD_LAW, &bad_map)?;
        assert_eq!(cli(&ws4, &["verify"]).exit_code, 65, "val={bad_val}");
    }

    // N-5: observed extends proposed refused (exit 65), while proposed extends observed allowed
    let ws5 = TempWs::new("n5_mode")?;
    let bad_mode_map = r#"
archmap M using S {
  origin o_obs observed via static_analysis @ "src/main.rs:1";
  origin o_prop proposed via llm_candidate note "p";
  snapshot v0 by o_prop { subject a1: Acct { bal = 5; zbal = 1; modv = 1 mod 3; } }
  snapshot v1 extends v0 by o_obs { update a1 { bal = 6; } }
}
"#;
    ws5.setup_ws(STD_SCHEMA, STD_LAW, bad_mode_map)?;
    assert_eq!(cli(&ws5, &["verify"]).exit_code, 65);

    // N-6: missing not coerced to 0 -> undetermined (exit 2) + missing_slots
    let ws6 = TempWs::new("n6_miss")?;
    let miss_map = r#"
archmap M using S {
  origin o0 observed via static_analysis @ "src/main.rs:1";
  snapshot v0 by o0 { subject a1: Acct { zbal = 1; modv = 1 mod 3; } }
}
"#;
    ws6.setup_ws(STD_SCHEMA, STD_LAW, miss_map)?;
    let e_n6 = parse_env(&cli(&ws6, &["verify"]))?;
    assert_eq!(e_n6.verdict, Verdict::Undetermined);
    assert_eq!(e_n6.exit_code, 2);
    assert!(!e_n6.missing_slots.is_empty());
    Ok(())
}

#[test]
fn negatives_n7_to_n12_locked_nonlinear_unbounded_limit_multisol_empty_fiber() -> TRes {
    // N-7: --locked rejects missing/drifted lock with exit 65 (never overwrites)
    let ws7 = TempWs::new("n7_locked")?;
    ws7.setup_ws(STD_SCHEMA, STD_LAW, STD_MAP)?;
    assert_eq!(cli(&ws7, &["verify", "--locked"]).exit_code, 65);
    assert_eq!(parse_env(&cli(&ws7, &["lock"]))?.exit_code, 0);
    ws7.write("src/main.rs", "fn modified() {}\n")?;
    let lock_before = fs::read_to_string(ws7.root.join("archsig.lock"))?;
    let out_n7 = cli(&ws7, &["verify", "--locked"]);
    assert_eq!(out_n7.exit_code, 65);
    assert_eq!(
        fs::read_to_string(ws7.root.join("archsig.lock"))?,
        lock_before
    );

    // N-8: nonlinear point existence (x^2 + 1 = 0) -> undetermined (exit 2)
    let ws8 = TempWs::new("n8_nl")?;
    let nl_schema = r#"
schema S version 1 {
  entity Pt "pt" {
    x: Q "x";
    y: Q "y";
  }
}
"#;
    let nl_law = r#"
law NlRules using S {
  invariant required eq_xy(p: Pt) { p.x == p.y }
  change nl_chg(p: Pt, dx: Q, dy: Q) {
    allow p.x = p.x + dx;
    allow p.y = p.y + dy;
    goal p.x' * p.x' + 1 == 0;
  }
}
"#;
    let nl_map = r#"
archmap M using S {
  origin o0 observed via static_analysis @ "src/main.rs:1-1";
  snapshot v0 by o0 {
    subject p1: Pt { x = 0; y = 0; }
  }
}
"#;
    ws8.setup_ws(nl_schema, nl_law, nl_map)?;
    let e_n8 = parse_env(&cli(
        &ws8,
        &["solve", "--change", "NlRules.nl_chg", "--snapshot", "v0"],
    ))?;
    assert_eq!(e_n8.verdict, Verdict::Undetermined);
    assert_eq!(e_n8.exit_code, 2);
    assert!(
        e_n8.findings
            .iter()
            .any(|f| { f.code == UndeterminedCode::NonlinearPointExistenceOutOfScope.as_str() }),
        "e_n8={e_n8:?}"
    );

    // N-9: unbounded migration without max_steps -> undetermined (exit 2)
    let ws9 = TempWs::new("n9_unb")?;
    let mig_law = r#"
law Rules using S {
  invariant required bal_ok(a: Acct) { a.bal >= 0 }
  migration m(a: Acct) {
    phase p0 resource 1;
    phase p1 resource 1;
    step s from p0 to p1 changes [a.bal] cost 1 width 1;
  }
}
"#;
    ws9.setup_ws(STD_SCHEMA, mig_law, STD_MAP)?;
    let e_n9 = parse_env(&cli(
        &ws9,
        &["compose", "--migrate", "Rules.m", "--snapshots", "v0"],
    ))?;
    assert_eq!(e_n9.verdict, Verdict::Undetermined, "e_n9={e_n9:?}");
    assert_eq!(e_n9.exit_code, 2);

    // N-10: resource_limit_exceeded via `--limit max_buchberger_pairs=1` -> undetermined (exit 2) + AdjustLimit
    let ws10 = TempWs::new("n10_limit")?;
    let lim_schema = r#"
schema LimS version 1 {
  entity Tri "tri" {
    x: Q "x";
    y: Q "y";
    w: Q "w";
  }
}
"#;
    let lim_law = r#"
law Lim using LimS {
  change c(t: Tri, dx: Q, dy: Q) {
    allow t.x = t.x + dx;
    allow t.y = t.y + dy;
    goal t.x' * t.y' == 0 and t.x' + t.y' == 1 and t.x' * t.x' + t.y' * t.y' == 0;
  }
}
"#;
    let lim_map = r#"
archmap LimM using LimS {
  origin o0 observed via static_analysis @ "src/main.rs:1-1";
  snapshot v0 by o0 {
    subject t1: Tri { x = 0; y = 0; w = 0; }
  }
}
"#;
    ws10.setup_ws(lim_schema, lim_law, lim_map)?;
    let e_n10 = parse_env(&cli(
        &ws10,
        &[
            "solve",
            "--limit",
            "max_buchberger_pairs=1",
            "--change",
            "Lim.c",
            "--snapshot",
            "v0",
        ],
    ))?;
    assert_eq!(e_n10.verdict, Verdict::Undetermined, "e_n10={e_n10:?}");
    assert_eq!(e_n10.exit_code, 2);
    assert!(
        e_n10
            .findings
            .iter()
            .any(|f| f.code == UndeterminedCode::ResourceLimitExceeded.as_str()),
        "e_n10={e_n10:?}"
    );
    assert!(
        e_n10
            .next_actions
            .iter()
            .any(|a| matches!(a, NextAction::AdjustLimit { .. })),
        "e_n10={e_n10:?}"
    );

    // N-11: multi-solution solve -> established (exit 0) + >=2 candidates (not refuted)
    let ws11 = TempWs::new("n11_multi")?;
    let multi_schema = r#"
schema S11 version 1 {
  entity Rect "rect" {
    x: Q "x";
    y: Q "y";
  }
}
"#;
    let multi_law = r#"
law R11 using S11 {
  invariant required min_sum(r: Rect) { r.x + r.y >= 10 }
  invariant required min_x(r: Rect) { r.x >= 2 }
  invariant required min_y(r: Rect) { r.y >= 2 }
  change add_xy(r: Rect, dx: Q, dy: Q) {
    allow r.x = r.x + dx;
    allow r.y = r.y + dy;
  }
}
"#;
    let multi_map = r#"
archmap M11 using S11 {
  origin o0 observed via static_analysis @ "src/main.rs:1-1";
  snapshot v0 by o0 {
    subject r1: Rect { x = 0; y = 0; }
  }
}
"#;
    ws11.setup_ws(multi_schema, multi_law, multi_map)?;
    let e_n11 = parse_env(&cli(
        &ws11,
        &["solve", "--change", "R11.add_xy", "--snapshot", "v0"],
    ))?;
    assert_eq!(e_n11.verdict, Verdict::Established);
    assert_eq!(e_n11.exit_code, 0);
    assert!(
        e_n11.candidates.len() >= 2,
        "expected >=2 candidates, got e_n11={e_n11:?}"
    );

    // N-12: empty interpretation fiber -> undetermined + vacuously_true_empty_fiber = true
    let ws12 = TempWs::new("n12_empty")?;
    let schema12 = r#"
schema S12 version 1 {
  entity Acct "acct" {
    bal: Q "bal";
  }
}
"#;
    let law12 = r#"
law R12 using S12 {
  invariant required bal_ok(a: Acct) { a.bal >= 0 }
}
"#;
    let map12 = r#"
archmap M using S12 {
  origin o_spec specification via human_adopted note "s";
  snapshot v0 by o_spec {
    subject a1: Acct { bal = 5; }
  }
  interpretation emp on v0 {
    branch b_mismatch by o_spec {
      a1.bal = 999;
    }
  }
}
"#;
    ws12.setup_ws(schema12, law12, map12)?;
    let e_n12 = parse_env(&cli(
        &ws12,
        &[
            "plan-obs",
            "--interpretation",
            "emp",
            "--target",
            "R12.bal_ok",
        ],
    ))?;
    assert_eq!(e_n12.verdict, Verdict::Undetermined, "e_n12={e_n12:?}");
    assert_eq!(e_n12.exit_code, 2);
    assert!(
        e_n12
            .proof_scope
            .as_ref()
            .is_some_and(|p| p.vacuously_true_empty_fiber),
        "e_n12={e_n12:?}"
    );
    Ok(())
}

#[test]
fn commands_formats_and_all_six_nfr_guarantees() -> TRes {
    // NFR 1: init, version, help, lock --rehash, unknown/invalid CLI flag checks & fmt 冪等性
    let ws_init = TempWs::new("init_cmd")?;
    let init_out = cli(&ws_init, &["init", "--name", "DemoWs", "--root", "."]);
    assert_eq!(parse_env(&init_out)?.exit_code, 0);
    assert!(ws_init.root.join("archsig.workspace").exists());
    assert!(ws_init.root.join("schemas").is_dir());
    assert!(
        parse_env(&cli(&ws_init, &["version"]))?
            .summary
            .contains("0.6.1")
    );
    assert_eq!(parse_env(&cli(&ws_init, &["help", "verify"]))?.exit_code, 0);
    assert_eq!(cli(&ws_init, &["--jobs", "0", "version"]).exit_code, 64);
    assert_eq!(cli(&ws_init, &["unknown-cmd"]).exit_code, 64);

    // NFR 1: fmt 冪等性 on docs/tool/archsig_v0_6_0_io/examples/ copies
    let ws_ex = TempWs::new("nfr1_examples")?;
    let ex_dir = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../../../docs/tool/archsig_v0_6_0_io/examples");
    for f in [
        "archsig.workspace",
        "billing.atoms",
        "billing.law",
        "billing.archmap",
    ] {
        ws_ex.write(f, &fs::read_to_string(ex_dir.join(f))?)?;
    }
    assert_eq!(parse_env(&cli(&ws_ex, &["fmt"]))?.exit_code, 0);
    let after1 = fs::read_to_string(ws_ex.root.join("billing.law"))?;
    assert_eq!(parse_env(&cli(&ws_ex, &["fmt"]))?.exit_code, 0);
    assert_eq!(fs::read_to_string(ws_ex.root.join("billing.law"))?, after1);
    assert_eq!(parse_env(&cli(&ws_ex, &["fmt", "--check"]))?.exit_code, 0);

    // NFR 2 & 3: `--jobs 1` vs `--jobs 4` AND cache vs `--no-cache` バイト完全一致
    let ws = TempWs::new("nfr23_det")?;
    let law_multi = r#"
law R using S {
  invariant required b0(a: Acct) { a.bal >= 0 }
  invariant required b1(a: Acct) { a.bal <= 100 }
  change fix_bal(a: Acct, d: Q) { allow a.bal = a.bal + d; }
}
"#;
    ws.setup_ws(STD_SCHEMA, law_multi, STD_MAP)?;
    let j1 = cli(
        &ws,
        &[
            "verify",
            "--jobs",
            "1",
            "--target",
            "R.b0",
            "--target",
            "R.b1",
            "--no-cache",
        ],
    );
    let j4 = cli(
        &ws,
        &[
            "verify",
            "--jobs",
            "4",
            "--target",
            "R.b0",
            "--target",
            "R.b1",
            "--no-cache",
        ],
    );
    assert_eq!(j1.exit_code, 0);
    assert_eq!(j1.stdout, j4.stdout);

    let cached_1 = cli(&ws, &["solve", "--change", "R.fix_bal", "--snapshot", "v0"]);
    let cached_2 = cli(&ws, &["solve", "--change", "R.fix_bal", "--snapshot", "v0"]);
    let uncached = cli(
        &ws,
        &[
            "solve",
            "--change",
            "R.fix_bal",
            "--snapshot",
            "v0",
            "--no-cache",
        ],
    );
    assert_eq!(cached_1.stdout, cached_2.stdout);
    assert_eq!(cached_1.stdout, uncached.stdout);

    // show <h>, show <h>#0, show <h> --evidence, --format pretty, --full-evidence, --out DIR, --verbose
    let h = parse_env(&cached_1)?.handle.ok_or("missing h")?;
    let s0 = parse_env(&cli(&ws, &["show", &format!("{h}#0")]))?;
    assert_eq!(s0.exit_code, 0);
    let p_out = cli(&ws, &["--format", "pretty", "show", &h]);
    assert_eq!(p_out.exit_code, 0);
    assert!(p_out.stdout.contains('\n'));
    assert_eq!(
        archsig_ir::ResponseEnvelope::from_json_bytes(p_out.stdout.as_bytes())?.exit_code,
        0
    );
    let s1 = parse_env(&cli(&ws, &["show", &h, "--evidence"]))?;
    assert_eq!(s1.exit_code, 0);
    let s2 = cli(
        &ws,
        &[
            "verify",
            "--full-evidence",
            "--out",
            "out_bundle",
            "--verbose",
        ],
    );
    assert_eq!(s2.exit_code, 0);
    assert!(s2.stdout.contains("\"evidence\""));
    assert!(s2.stderr.contains("[archsig]"));
    assert!(ws.root.join("out_bundle/response.json").exists());
    assert!(ws.root.join("out_bundle/evidence.json").exists());
    assert_eq!(cli(&ws, &["verify", "--out", "out_bundle"]).exit_code, 64);

    // NFR 4: 協調中断 (124 timeout / 130 SIGINT / 143 SIGTERM) + 破損ファイル 0 件
    // #8544: --timeout 0ms は usage エラー (exit 64) として即拒否される
    let t0_out = cli_ctrl(&ws, &["verify", "--timeout", "0ms"], Control::unlimited());
    assert_eq!(t0_out.exit_code, 64);
    let t_out = cli_ctrl(
        &ws,
        &["verify"],
        Control::unlimited().with_timeout(std::time::Duration::from_nanos(1)),
    );
    assert_eq!(t_out.exit_code, 124);
    assert_eq!(
        parse_env(&t_out)?.interrupt_kind,
        Some(InterruptKind::Timeout)
    );

    let sig_int = Arc::new(AtomicI32::new(1));
    let i_out = cli_ctrl(&ws, &["verify"], Control::from_signal_flag(sig_int, 1, 2));
    assert_eq!(i_out.exit_code, 130);
    assert_eq!(
        parse_env(&i_out)?.interrupt_kind,
        Some(InterruptKind::Sigint)
    );

    let sig_term = Arc::new(AtomicI32::new(2));
    let m_out = cli_ctrl(&ws, &["verify"], Control::from_signal_flag(sig_term, 1, 2));
    assert_eq!(m_out.exit_code, 143);
    assert_eq!(
        parse_env(&m_out)?.interrupt_kind,
        Some(InterruptKind::Sigterm)
    );

    // NFR 5: 表現不変性（別名・ファイル分割・コメント有無で結果不変）
    let ws_base = TempWs::new("nfr5_base")?;
    ws_base.setup_ws(
        "schema SA version 1 {\n  entity Acc \"acc\" { v: Q \"v\"; w: Q \"w\"; }\n}\n",
        "law LA using SA {\n  invariant required p1(x: Acc) { x.v + x.w >= 10 }\n}\n",
        "archmap MA using SA {\n  origin o0 specification via human_adopted note \"m\";\n  snapshot s0 by o0 { subject u1: Acc { v = 4; w = 3; } }\n}\n",
    )?;
    let e_base = parse_env(&cli(&ws_base, &["verify"]))?;
    assert_eq!(e_base.verdict, Verdict::Refuted);

    let ws_alt = TempWs::new("nfr5_alt")?;
    ws_alt.write("src/main.rs", "fn a() {}\n")?;
    ws_alt.write(
        "archsig.workspace",
        "workspace Alt {\n  root \".\";\n  schemas [\"schemas/s.atoms\"];\n  laws [\"laws/a.law\", \"laws/b.law\"];\n  maps [\"maps/m.archmap\"];\n}\n",
    )?;
    ws_alt.write(
        "schemas/s.atoms",
        "/// doc comment\nschema RenamedSch version 1 {\n  entity RenamedAcc \"acc\" { a_val: Q \"v\"; b_val: Q \"w\"; }\n}\n",
    )?;
    ws_alt.write(
        "laws/a.law",
        "/// split law A\nlaw ModA using RenamedSch { }\n",
    )?;
    ws_alt.write(
        "laws/b.law",
        "/// split law B\nlaw ModB using RenamedSch {\n  invariant required renamed_prop(y: RenamedAcc) { y.a_val + y.b_val >= 10 }\n}\n",
    )?;
    ws_alt.write(
        "maps/m.archmap",
        "/// split map\narchmap RenamedMap using RenamedSch {\n  origin renamed_o specification via human_adopted note \"renamed\";\n  snapshot renamed_s by renamed_o { subject renamed_subj: RenamedAcc { a_val = 4; b_val = 3; } }\n}\n",
    )?;
    let e_alt = parse_env(&cli(&ws_alt, &["verify"]))?;
    assert_eq!(e_alt.verdict, e_base.verdict);
    assert_eq!(e_alt.exit_code, e_base.exit_code);
    assert_eq!(e_alt.findings.len(), e_base.findings.len());

    // NFR 6: 自己モデル検証
    let ws_self = TempWs::new("nfr56_self")?;
    let self_schema = r#"
schema SelfArch version 1 {
  /// Type soundness & origin separation model
  entity Decl "decl" {
    has_missing: Bool "missing";
    has_drift: Bool "drift";
    bounded_only: Bool "bounded";
  }
}
"#;
    let self_law = r#"
law SelfRules using SelfArch {
  invariant required sound_claim(d: Decl) {
    not d.has_missing and not d.has_drift and not d.bounded_only
  }
}
"#;
    let self_map = r#"
archmap SelfMap using SelfArch {
  origin o_spec specification via human_adopted note "self";
  snapshot s_self by o_spec {
    subject d0: Decl { has_missing = false; has_drift = false; bounded_only = false; }
  }
}
"#;
    ws_self.setup_ws(self_schema, self_law, self_map)?;
    assert_eq!(
        parse_env(&cli(&ws_self, &["verify"]))?.verdict,
        Verdict::Established
    );
    let _ = Ordering::Relaxed;
    Ok(())
}

#[test]
fn multi_issue_reporting_for_conclusion_injection_and_invalid_source_anchors() -> TRes {
    // 1. Multiple conclusion_injection violations in schema reported together in issues[]
    let ws_schema = TempWs::new("multi_ci_schema")?;
    ws_schema.setup_ws(
        r#"schema S version 1 {
  entity E "e" {
    is_violation: Bool "v1";
    has_mismatch: Bool "v2";
  }
}
"#,
        "law L using S {\n  invariant required ok(e: E) { e.is_violation == false }\n}\n",
        "archmap M using S {\n  origin o0 specification via human_adopted note \"s\";\n  snapshot v0 by o0 { subject x: E { is_violation = false; has_mismatch = false; } }\n}\n",
    )?;
    let out_ci = cli(&ws_schema, &["status"]);
    assert_eq!(out_ci.exit_code, 65, "stdout={}", out_ci.stdout);
    let env_ci = parse_env(&out_ci)?;
    assert_eq!(
        env_ci
            .issues
            .iter()
            .filter(|i| i.code == "conclusion_injection")
            .count(),
        2,
        "#8634 expected all 2 schema conclusion_injection violations in issues[]: {:?}",
        env_ci.issues
    );

    // 2. Multiple conclusion_injection violations in archmap reported together in issues[]
    let ws_map = TempWs::new("multi_ci_map")?;
    ws_map.setup_ws(
        STD_SCHEMA,
        STD_LAW,
        r#"archmap M using S {
  origin o0 specification via human_adopted note "s";
  snapshot v_refuted by o0 {
    subject is_violation: Acct { bal = 5; zbal = 1; modv = 1 mod 3; }
  }
}
"#,
    )?;
    let out_ci_map = cli(&ws_map, &["status"]);
    assert_eq!(out_ci_map.exit_code, 65, "stdout={}", out_ci_map.stdout);
    let env_ci_map = parse_env(&out_ci_map)?;
    assert_eq!(
        env_ci_map
            .issues
            .iter()
            .filter(|i| i.code == "conclusion_injection")
            .count(),
        2,
        "#8634 expected all 2 archmap conclusion_injection violations in issues[]: {:?}",
        env_ci_map.issues
    );

    // 3. Multiple out-of-bounds invalid_source_anchor entries in `archsig lock` reported together in issues[]
    let ws_anc = TempWs::new("multi_invalid_anchors")?;
    ws_anc.write("src/a.rs", "fn a() {}\n")?;
    ws_anc.write("src/b.rs", "fn b() {}\n")?;
    ws_anc.setup_ws(
        STD_SCHEMA,
        STD_LAW,
        r#"archmap M using S {
  origin o1 observed via static_analysis @ "src/a.rs:1-50";
  origin o2 observed via static_analysis @ "src/b.rs:10-20";
  snapshot v0 by o1 {
    subject a1: Acct by o2 { bal = 5; zbal = 1; modv = 1 mod 3; }
  }
}
"#,
    )?;
    let out_lk = cli(&ws_anc, &["lock"]);
    assert_eq!(out_lk.exit_code, 65, "stdout={}", out_lk.stdout);
    let env_lk = parse_env(&out_lk)?;
    assert_eq!(
        env_lk
            .issues
            .iter()
            .filter(|i| i.code == "invalid_source_anchor")
            .count(),
        2,
        "#8634 expected all 2 invalid_source_anchor errors in issues[]: {:?}",
        env_lk.issues
    );
    Ok(())
}
