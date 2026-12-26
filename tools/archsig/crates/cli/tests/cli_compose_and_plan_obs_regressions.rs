//! CLI `compose`・`plan-obs`・フラグ検証・詳細出力・DAG キャッシュ一致の回帰テスト。

use crate::common::TRes;
use crate::common::TempWs;
use crate::common::cli;
use crate::common::parse_env;
use archsig_ir::UndeterminedCode;
use archsig_ir::Verdict;
use std::fmt::Write as _;
use std::fs;

// --- merged from issue6929_cli_regressions ---

#[test]
fn e2e_finite_control_all_words_established_counterexample_evidence_and_prop24_7() -> TRes {
    let ws = TempWs::new("issue6929_e2e")?;
    let schema = r#"
schema OrdSch version 1 {
  data Stage "段階" { Draft "下書"; Confirmed "確認"; Settled "精算"; }
  entity Order "注文" {
    stage: Stage "段階";
    due: Q "請求";
    paid: Q "支払";
    tag: Z "タグ";
  }
}
"#;
    let law = r#"
law OrdRules using OrdSch {
  invariant required safe_settled(o: Order) when o.stage == Stage.Settled {
    o.due == o.paid
  }

  operation bump_draft(o: Order, d: Q) when o.stage == Stage.Draft {
    o.due' = o.due + d;
  }

  operation pay_full(o: Order) when o.stage == Stage.Draft {
    o.stage' = Stage.Confirmed;
    o.paid' = o.due;
  }

  operation settle_safe(o: Order) when o.stage == Stage.Confirmed {
    o.stage' = Stage.Settled;
  }
}
"#;
    let map = r#"
archmap M using OrdSch {
  origin o observed via static_analysis @ "src/order.rs:5-20";
  snapshot v_ok by o {
    subject ord_ok: Order { stage = Stage.Draft; due = 10; paid = 0; tag = 0; }
  }
}
"#;
    ws.setup_ws(schema, law, map)?;
    fs::create_dir_all(ws.root.join("src"))?;
    fs::write(
        ws.root.join("src/order.rs"),
        "// line 1\n// line 2\n// line 3\n// line 4\nfn process_order() {}\n",
    )?;

    // 1. Finite-control safe system -> exit 0 (Established) with evidence closure_identities & control_location_ideals
    let ok_out = cli(
        &ws,
        &[
            "verify",
            "--snapshot",
            "v_ok",
            "--target",
            "OrdRules.safe_settled",
            "--all-words",
            "--entity",
            "OrdSch.Order",
        ],
    );
    let ok_env = parse_env(&ok_out)?;
    assert_eq!(
        ok_env.verdict,
        Verdict::Established,
        "ok_out={}",
        ok_out.stdout
    );
    assert_eq!(ok_env.exit_code, 0);
    assert!(ok_env.proof_scope.as_ref().unwrap().reevaluation_verified);
    let handle = ok_env.handle.as_deref().expect("verify handle");
    let show_ev = cli(&ws, &["show", handle, "--evidence"]);
    assert_eq!(show_ev.exit_code, 0, "stderr={}", show_ev.stderr);
    assert!(show_ev.stdout.contains("control_location_ideals"));
    assert!(show_ev.stdout.contains("closure_identities"));
    assert!(show_ev.stdout.contains("control_location_count"));

    // 2. Broken transition -> exit 1 (Refuted) with shortest multi-step counterexample & reevaluation_verified = true
    let law_broken = r#"
law OrdRules using OrdSch {
  invariant required safe_settled(o: Order) when o.stage == Stage.Settled {
    o.due == o.paid
  }
  operation confirm(o: Order) when o.stage == Stage.Draft {
    o.stage' = Stage.Confirmed;
    o.due' = o.due + 10;
  }
  operation settle(o: Order) when o.stage == Stage.Confirmed {
    o.stage' = Stage.Settled;
  }
}
"#;
    ws.write("laws/l.law", law_broken)?;
    let bad_out = cli(
        &ws,
        &[
            "verify",
            "--snapshot",
            "v_ok",
            "--target",
            "OrdRules.safe_settled",
            "--all-words",
            "--entity",
            "OrdSch.Order",
        ],
    );
    let bad_env = parse_env(&bad_out)?;
    assert_eq!(
        bad_env.verdict,
        Verdict::Refuted,
        "bad_out={}",
        bad_out.stdout
    );
    assert_eq!(bad_env.exit_code, 1);
    assert!(bad_env.proof_scope.as_ref().unwrap().reevaluation_verified);
    assert_eq!(bad_env.findings[0].code, "safe_scheme_counterexample_word");
    let det_str = format!("{:?}", bad_env.findings[0].detail);
    assert!(det_str.contains("confirm"));
    assert!(det_str.contains("settle"));

    // 3. Numeric guard (Prop 24.7) -> exit 2 (guarded_operation_requires_model_check + RunTla)
    let law_num_guard = r#"
law OrdRules using OrdSch {
  invariant required safe_settled(o: Order) when o.stage == Stage.Settled {
    o.due == o.paid
  }
  operation bump(o: Order) when o.tag > 0 {
    o.due' = o.due + 1;
  }
}
"#;
    ws.write("laws/l.law", law_num_guard)?;
    let num_out = cli(
        &ws,
        &[
            "verify",
            "--snapshot",
            "v_ok",
            "--target",
            "OrdRules.safe_settled",
            "--all-words",
            "--entity",
            "OrdSch.Order",
        ],
    );
    let num_env = parse_env(&num_out)?;
    assert_eq!(num_env.verdict, Verdict::Undetermined);
    assert_eq!(num_env.exit_code, 2);
    assert_eq!(
        num_env.findings[0].code,
        UndeterminedCode::GuardedOperationRequiresModelCheck.as_str()
    );
    assert!(num_out.stdout.contains("tla export"));
    Ok(())
}

// --- merged from issue6931_cli_regressions ---

fn coupled_ws_files(patch5_x2_val: i64) -> (String, String, String) {
    let mut schema = String::from("schema Cli12 version 1 {\n");
    for i in 0..12 {
        let _ = writeln!(
            schema,
            "  entity P{i:02} \"p{i}\" {{ x0: Q \"x0\"; x1: Q \"x1\"; x2: Q \"x2\"; x3: Q \"x3\"; bnd: Q \"b\"; edge: Q \"e\"; }}"
        );
    }
    schema.push_str("  entity Stage \"s\" { val: Z \"v\"; }\n}\n");

    let mut law = String::from("law R12 using Cli12 {\n");
    for i in 0..12 {
        let _ = writeln!(
            law,
            "  expose exp_{i:02}(p: P{i:02}) {{ reads p.x0, p.x1, p.x2, p.x3, p.bnd, p.edge; }}"
        );
        match i {
            0 => {
                let _ = writeln!(
                    law,
                    "  invariant required loc_{i:02}(p: P{i:02}) {{ p.x0 - p.bnd == 0 and p.x1 - p.x0 - p.edge == 0 and p.x1 == 1 and p.x2 + p.x3 == 2 }}"
                );
            }
            2 | 8 => {
                let _ = writeln!(
                    law,
                    "  invariant required loc_{i:02}(p: P{i:02}) {{ p.x0 - p.bnd == 0 and p.x1 - p.x0 + p.edge == 0 and p.x1 == 0 and p.x2 + p.x3 == 2 }}"
                );
            }
            5 => {
                let _ = writeln!(
                    law,
                    "  invariant required loc_{i:02}(p: P{i:02}) {{ p.x0 - p.bnd == 0 and p.x1 - p.x0 + p.edge == 0 and p.x1 == 1 and p.x2 + p.x3 == 2 }}"
                );
            }
            _ => {
                let _ = writeln!(
                    law,
                    "  invariant required loc_{i:02}(p: P{i:02}) {{ p.x0 - p.bnd == 0 and p.x1 - p.x0 == 1 and p.x2 + p.x3 == 2 }}"
                );
            }
        }
        if i + 1 < 12 {
            let _ = writeln!(
                law,
                "  invariant required couple_{i:02}(a: P{i:02}, b: P{next:02}) {{ a.bnd == b.bnd }}",
                next = i + 1
            );
        }
    }
    law.push_str("  change fix_all(\n");
    for i in 0..12 {
        let _ = writeln!(
            law,
            "    p{i:02}: P{i:02}, v{i:02}_0: Q, v{i:02}_1: Q, v{i:02}_3: Q, vb_{i:02}: Q,"
        );
    }
    law.push_str("    ve_00: Q, ve_02: Q, ve_05: Q, ve_08: Q\n  ) {\n");
    for i in 0..12 {
        let _ = writeln!(law, "    allow p{i:02}.x0 = v{i:02}_0 cost 0;");
        let _ = writeln!(law, "    allow p{i:02}.x1 = v{i:02}_1 cost 0;");
        let _ = writeln!(law, "    allow p{i:02}.x3 = v{i:02}_3 cost 0;");
        let _ = writeln!(law, "    allow p{i:02}.bnd = vb_{i:02} cost 0;");
    }
    law.push_str("    allow p00.edge = ve_00 cost 2;\n");
    law.push_str("    allow p02.edge = ve_02 cost 3;\n");
    law.push_str("    allow p05.edge = ve_05 cost 4;\n");
    law.push_str("    allow p08.edge = ve_08 cost 5;\n  }\n");
    law.push_str(
        r#"  correspondence step_even(prev: Stage -> next: Stage) {
    map prev.val -> 2 * next.val + 1;
  }
  correspondence step_odd(prev: Stage -> next: Stage) {
    map prev.val -> 2 * next.val;
  }
  migration rollout(s: Stage) {
    max_steps 4;
    phase p0 resource 1;
    phase p1 resource 1;
    step hop from p0 to p1 changes [s.val] cost 1 width 1;
  }
}
"#,
    );

    let mut map = String::from(
        "archmap M12 using Cli12 {\n  origin o observed via static_analysis @ \"src/main.rs:1\";\n  snapshot v0 by o {\n    subject st: Stage { val = 0; }\n",
    );
    for i in 0..12 {
        let x2_v = if i == 5 { patch5_x2_val } else { 0 };
        let _ = writeln!(
            map,
            "    subject n{i:02}: P{i:02} {{ x0 = 0; x1 = 0; x2 = {x2_v}; x3 = 0; bnd = 0; edge = 0; }}"
        );
    }
    map.push_str("  }\n}\n");
    (schema, law, map)
}

#[test]
fn e2e_issue6931_cli_dag_cache_byte_exact_and_migrate_lim1_refuted() -> TRes {
    let ws = TempWs::new("issue6931_cli")?;
    let (s, l, m1) = coupled_ws_files(0);
    ws.setup_ws(&s, &l, &m1)?;

    // 1. 初回 --optimize scope 実行で .archsig/cache/subgraph/ に第 2 段キャッシュを生成
    let warm = cli(
        &ws,
        &[
            "solve",
            "--change",
            "R12.fix_all",
            "--snapshot",
            "v0",
            "--optimize",
            "scope",
        ],
    );
    assert_eq!(
        parse_env(&warm)?.verdict,
        Verdict::Established,
        "{}",
        warm.stdout
    );
    let sub_dir = ws.root.join(".archsig/cache/subgraph");
    assert!(sub_dir.exists());
    assert!(std::fs::read_dir(&sub_dir)?.next().is_some());

    // 2. 1 パッチのみ編集してキャッシュ再実行 vs --no-cache で stdout と evidence.json が 1 バイト一致
    let (_, _, m2) = coupled_ws_files(9);
    ws.write("maps/m.archmap", &m2)?;
    let cached = cli(
        &ws,
        &[
            "solve",
            "--change",
            "R12.fix_all",
            "--snapshot",
            "v0",
            "--optimize",
            "scope",
            "--out",
            "out_cached",
        ],
    );
    let nocache = cli(
        &ws,
        &[
            "solve",
            "--change",
            "R12.fix_all",
            "--snapshot",
            "v0",
            "--optimize",
            "scope",
            "--no-cache",
            "--out",
            "out_nocache",
        ],
    );
    assert_eq!(cached.exit_code, 0);
    assert_eq!(cached.stdout, nocache.stdout);
    let ev_cached = std::fs::read(ws.root.join("out_cached/evidence.json"))?;
    let ev_nocache = std::fs::read(ws.root.join("out_nocache/evidence.json"))?;
    assert_eq!(ev_cached, ev_nocache);

    // 3. compose --migrate Prop 13.7 -> exit 1 + tower_lim1_obstruction
    let mig = cli(
        &ws,
        &[
            "compose",
            "--migrate",
            "R12.rollout",
            "--correspondence",
            "R12.step_even",
            "--correspondence",
            "R12.step_odd",
            "--max-steps",
            "4",
        ],
    );
    let mig_env = parse_env(&mig)?;
    assert_eq!(mig_env.exit_code, 1, "{}", mig.stdout);
    assert_eq!(mig_env.verdict, Verdict::Refuted);
    assert!(
        mig_env
            .findings
            .iter()
            .any(|f| f.code == "tower_lim1_obstruction")
    );
    Ok(())
}

// --- merged from issue6933_cli_regressions ---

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

// --- merged from issue7047_cli_flags_verbose_plan_obs_regressions ---

fn setup_plan_obs_ws(tag: &str) -> TRes<TempWs> {
    let ws = TempWs::new(tag)?;
    let schema = r#"
schema PoS version 1 {
  entity Node "nd" {
    x: Z "x";
    y: Z "y";
    aux: Z "aux";
  }
  entity Pair "pr" {
    x: Z "px";
    y: Z "py";
  }
}
"#;
    let law = r#"
law PoL using PoS {
  expose ex_x(n: Node) { reads n.x; }
  expose ex_xy(n: Node) { reads n.x, n.y; }
  expose ex_p_x(p: Pair) { reads p.x; }
  expose ex_p_xy(p: Pair) { reads p.x, p.y; }
  invariant required ok_x(n: Node) { n.x >= 0 }
  operation step_p(p: Pair) {
    p.x' = p.x + p.y;
    p.y' = p.x;
  }
  operation step_x(n: Node, dx: Z) {
    n.x' = n.x + dx;
    n.y' = n.y;
    n.aux' = n.aux;
  }
  change fix_n(n: Node, dx: Z) {
    allow n.x = n.x + dx cost 1;
    allow n.y = n.y + n.aux cost 1;
    goal n.x' >= 0;
  }
  change fix_quant(n: Node, dx: Z) {
    allow n.x = dx cost 1;
    goal n.x' >= 0;
  }
}
"#;
    let map = r#"
archmap PoM using PoS {
  origin o1 observed via static_analysis @ "src/main.rs:1-2";
  snapshot s0 by o1 {
    subject n1: Node { x = -1; y = 0; }
  }
  snapshot s_miss_x by o1 {
    subject n1: Node { y = 0; }
  }
  snapshot s_p by o1 {
    subject p1: Pair { x = 0; y = 1; }
  }
  trace t_p on Pair observing Z by o1 {
    [] => 0;
    [step_p] => 1;
    [step_p, step_p] => 1;
    [step_p, step_p, step_p] => 2;
  }
}
"#;
    ws.setup_ws(schema, law, map)?;
    let lk = cli(&ws, &["lock"]);
    assert_eq!(
        lk.exit_code, 0,
        "stdout: {}\nstderr: {}",
        lk.stdout, lk.stderr
    );
    Ok(ws)
}

#[test]
fn cli_flag_validation_exit_64_matrix() -> TRes {
    let ws = setup_plan_obs_ws("flags_exit64")?;

    // solve ハンドルを取得（show / explain テスト用）
    let s_out = cli(
        &ws,
        &[
            "solve",
            "--change",
            "PoL.fix_quant",
            "--snapshot",
            "s0",
            "--no-cache",
        ],
    );
    assert!(
        matches!(s_out.exit_code, 0 | 2),
        "unexpected exit_code={} stdout={} stderr={}",
        s_out.exit_code,
        s_out.stdout,
        s_out.stderr
    );
    let s_h = parse_env(&s_out)?.handle.unwrap();
    let h_hash_0 = format!("{s_h}#0");
    let h_hash_00 = format!("{s_h}#00");

    // 不正・競合・値なし・クランプ撤廃フラグはすべて exit 64 (Verdict::Usage)
    let cases: Vec<Vec<&str>> = vec![
        vec![
            "solve",
            "--change",
            "PoL.fix_quant",
            "--max-candidates",
            "0",
        ],
        vec![
            "solve",
            "--change",
            "PoL.fix_quant",
            "--optimize",
            "unknown",
        ],
        vec![
            "--workspace",
            "./does_not_exist.workspace",
            "solve",
            "--change",
            "PoL.fix_quant",
            "--optimize",
            "unknown",
        ],
        vec![
            "solve",
            "--change",
            "PoL.fix_quant",
            "--optimize",
            "scope,scope",
        ],
        vec!["solve", "--change", "PoL.fix_quant", "--optimize", ""],
        vec![
            "solve",
            "--change",
            "PoL.fix_quant",
            "--future-req",
            "PoL",
            "--diagnose",
        ],
        vec![
            "solve",
            "--change",
            "PoL.fix_quant",
            "--future-req",
            "PoL",
            "--rational-relax",
        ],
        vec![
            "solve",
            "--change",
            "PoL.fix_quant",
            "--future-req",
            "PoL",
            "--max-candidates",
            "2",
        ],
        vec![
            "solve",
            "--change",
            "PoL.fix_quant",
            "--optimize",
            "scope",
            "--rational-relax",
        ],
        vec!["show", &h_hash_0, "--candidate", "0"],
        vec!["explain", &h_hash_0, "--candidate", "0"],
        vec!["show", &h_hash_00],
        vec!["explain", &h_hash_00],
        vec!["compose", "--merge", "--snapshots", "s0,s_miss_x"],
        vec![
            "compose",
            "--visibility",
            "--expose",
            "PoL.ex_x",
            "--snapshots",
            "s0,s_miss_x",
        ],
        vec![
            "compose",
            "--internal-replace",
            "--expose",
            "PoL.ex_x",
            "--before-law",
            "PoL",
            "--after-law",
            "PoL",
            "--snapshots",
            "s0,s_miss_x",
        ],
        vec![
            "compose",
            "--internal-replace",
            "--expose",
            "PoL.ex_x",
            "--before-law",
            "PoL",
            "--after-law",
            "PoL",
            "--correspondence",
            "c1",
            "--correspondence",
            "c2",
        ],
        vec!["status", "--freshness", "--no-root"],
        vec!["--locked=false", "status"],
        vec!["--verbose=false", "status"],
        vec!["--progress=true", "status"],
        vec!["--human=false", "status"],
        vec!["fmt", "--check=false"],
        vec!["status", "--freshness=false"],
    ];

    for argv in cases {
        let res = cli(&ws, &argv);
        assert_eq!(
            res.exit_code, 64,
            "expected exit 64 for {:?}, got {} (stdout={}, stderr={})",
            argv, res.exit_code, res.stdout, res.stderr
        );
        let env = parse_env(&res)?;
        assert_eq!(env.verdict, Verdict::Usage, "argv={argv:?}");
        if argv
            .iter()
            .any(|a| a.ends_with("=false") || a.ends_with("=true"))
        {
            assert_eq!(env.issues[0].code, "unexpected_flag_value", "argv={argv:?}");
        }
    }
    Ok(())
}

#[test]
fn plan_obs_trace_expose_change_inheritance_verbose_status_and_help() -> TRes {
    let ws = setup_plan_obs_ws("po_verb_status")?;

    // 1. plan-obs --from-trace --compare --expose が実際に --expose 射影を実行し、省略時は失敗すること
    let po_tr = cli(
        &ws,
        &[
            "plan-obs",
            "--from-trace",
            "t_p",
            "--snapshot",
            "s_p",
            "--compare",
            "PoL",
            "--expose",
            "PoL.ex_p_x",
            "--max-state-dim",
            "Pair=2",
        ],
    );
    assert_eq!(
        po_tr.exit_code, 0,
        "--from-trace --compare --expose must establish 2D trace: stderr={}, stdout={}",
        po_tr.stderr, po_tr.stdout
    );
    assert_eq!(parse_env(&po_tr)?.verdict, Verdict::Established);

    let po_tr_no_exp = cli(
        &ws,
        &[
            "plan-obs",
            "--from-trace",
            "t_p",
            "--snapshot",
            "s_p",
            "--compare",
            "PoL",
            "--max-state-dim",
            "Pair=2",
        ],
    );
    assert_eq!(
        po_tr_no_exp.exit_code, 2,
        "without --expose output dimensions mismatch trace Z: stdout={}",
        po_tr_no_exp.stdout
    );

    // 2. plan-obs needed + --target + --change: change 参照スロット n1.aux を落とさないこと
    let po_need = cli(
        &ws,
        &[
            "plan-obs",
            "--snapshot",
            "s0",
            "--target",
            "PoL.ok_x",
            "--change",
            "PoL.fix_n",
        ],
    );
    assert_eq!(po_need.exit_code, 0, "stderr={}", po_need.stderr);
    let po_need_env = parse_env(&po_need)?;
    assert!(
        po_need_env.missing_slots.iter().any(|ms| ms.field == "aux"),
        "expected change-referenced slot `aux` to be retained, got {:?}",
        po_need_env.missing_slots
    );

    // 3. plan-obs --from <solve_handle> がハンドル元の change を継承すること
    let s_miss = cli(
        &ws,
        &["solve", "--change", "PoL.fix_n", "--snapshot", "s_miss_x"],
    );
    assert_eq!(s_miss.exit_code, 2, "stderr={}", s_miss.stderr);
    let s_miss_h = parse_env(&s_miss)?.handle.unwrap();
    let po_from = cli(
        &ws,
        &["plan-obs", "--from", &s_miss_h, "--snapshot", "s_miss_x"],
    );
    assert_eq!(
        po_from.exit_code, 0,
        "stdout={} stderr={}",
        po_from.stdout, po_from.stderr
    );
    let po_from_env = parse_env(&po_from)?;
    assert!(
        po_from_env.missing_slots.iter().any(|ms| ms.field == "aux"),
        "expected inherited `change` slot `aux` in missing_slots: {:?}",
        po_from_env.missing_slots
    );
    let ev_rel = po_from_env.evidence_ref.expect("evidence_ref");
    let ev_body = fs::read_to_string(ws.root.join(&ev_rel))?;
    assert!(
        ev_body.contains("\"change\": \"PoL.fix_n\""),
        "expected inherited `\"change\": \"PoL.fix_n\"` in evidence: {ev_body}"
    );

    // 4. --verbose / --progress が stderr に backends を出しつつ stdout JSON を汚さないこと
    for flag in ["--verbose", "--progress"] {
        let v_out = cli(&ws, &[flag, "verify", "--snapshot", "s0"]);
        assert_eq!(v_out.exit_code, 1, "stderr={}", v_out.stderr);
        let _ = parse_env(&v_out)?;
        assert!(
            v_out
                .stderr
                .contains("[archsig] verify verdict=refuted backends=["),
            "expected backend info in stderr for {flag}, got: {}",
            v_out.stderr
        );
    }

    // 5. status --freshness: stale_content 時の next_actions は裸の lock --rehash ではなく --anchor 付きを出すこと
    fs::write(ws.root.join("src/main.rs"), "fn modified_content() {}\n")?;
    let st_stale = cli(&ws, &["status", "--freshness"]);
    let st_stale_env = parse_env(&st_stale)?;
    assert_eq!(st_stale_env.verdict, Verdict::Refuted);
    assert!(
        !st_stale_env
            .next_actions
            .iter()
            .any(|a| matches!(a, archsig_ir::NextAction::RunCommand { command, .. } if command == "archsig lock --rehash")),
        "bare `archsig lock --rehash` must not appear in next_actions, got {:?}",
        st_stale_env.next_actions
    );
    assert!(
        st_stale_env
            .next_actions
            .iter()
            .any(|a| matches!(a, archsig_ir::NextAction::RunCommand { command, .. } if command.starts_with("archsig lock --rehash --anchor "))),
        "expected anchored `lock --rehash --anchor` in next_actions, got {:?}",
        st_stale_env.next_actions
    );

    // 6. archsig.lock 削除 + anchor 0 件で status --freshness -> lock_missing finding と archsig lock
    fs::remove_file(ws.root.join("archsig.lock"))?;
    ws.write(
        "maps/m.archmap",
        r#"
archmap PoM using PoS {
  origin o1 specification via human_adopted note "no anchor";
  snapshot s0 by o1 {
    subject n1: Node { x = 1; y = 0; }
  }
}
"#,
    )?;
    let st_no_lock = cli(&ws, &["status", "--freshness"]);
    let st_no_lock_env = parse_env(&st_no_lock)?;
    assert_eq!(st_no_lock_env.verdict, Verdict::Refuted);
    assert!(
        st_no_lock_env
            .findings
            .iter()
            .any(|f| f.code == "lock_missing"),
        "expected lock_missing finding, got {:?}",
        st_no_lock_env.findings
    );
    assert!(
        st_no_lock_env
            .next_actions
            .iter()
            .any(|a| matches!(a, archsig_ir::NextAction::RunCommand { command, .. } if command == "archsig lock")),
        "expected archsig lock next action, got {:?}",
        st_no_lock_env.next_actions
    );
    assert!(
        !st_no_lock_env
            .next_actions
            .iter()
            .any(|a| matches!(a, archsig_ir::NextAction::RunCommand { command, .. } if command == "archsig lock --relocate")),
        "must not emit lock --relocate when only lock is missing"
    );

    // 7. help と --timeout エラー例の確認
    let help_all = cli(&ws, &["help"]);
    assert_eq!(help_all.exit_code, 0);
    assert!(help_all.stdout.contains("archsig record [--map PATH]"));
    assert!(help_all.stdout.contains("--verbose/--progress"));

    let help_po = cli(&ws, &["help", "plan-obs"]);
    assert!(help_po.stdout.contains("archsig plan-obs [--from H"));
    assert!(help_po.stdout.contains("[--change DECL]"));
    assert!(help_po.stdout.contains("[--expose DECL]..."));

    let help_rec = cli(&ws, &["help", "record"]);
    assert!(help_rec.stdout.contains("[--mode MODE]"));

    let ok_to = cli(&ws, &["--timeout", "1h", "version"]);
    assert_eq!(ok_to.exit_code, 0);

    let bad_to = cli(&ws, &["--timeout", "10x", "version"]);
    assert_eq!(bad_to.exit_code, 64);
    assert!(bad_to.stdout.contains("1h"), "{}", bad_to.stdout);
    Ok(())
}

#[test]
fn issue7047_imported_operation_compose_assemble_e2e() -> TRes {
    let ws = TempWs::new("imp_op_compose")?;
    ws.write(
        "src/main.rs",
        "fn a() {}\nfn b() {}\nfn c() {}\nfn d() {}\n",
    )?;
    ws.write(
        "archsig.workspace",
        "workspace T {\n  root \".\";\n  schemas [\"schemas/s.atoms\"];\n  laws [\"laws/base_a.law\", \"laws/base_b.law\", \"laws/child.law\"];\n  maps [\"maps/m.archmap\"];\n}\n",
    )?;
    ws.write(
        "schemas/s.atoms",
        r#"
schema CS version 1 {
  entity A "a" { x: Z "x"; }
  entity B "b" { y: Z "y"; }
}
"#,
    )?;
    ws.write(
        "laws/base_a.law",
        r#"
law BaseA using CS {
  operation sync(a: A) { a.x' = a.x; }
}
"#,
    )?;
    ws.write(
        "laws/base_b.law",
        r#"
law BaseB using CS {
  operation sync(a: A) { a.x' = a.x + 99; }
}
"#,
    )?;
    ws.write(
        "laws/child.law",
        r#"
law Child using CS {
  use BaseA;
  invariant required sync(a: A) { a.x >= 0 }
  operation copy(b: B) { b.y' = b.y; }
  correspondence link(a: A -> b: B) {
    map a.x -> b.y;
    translate sync -> [copy];
  }
}
"#,
    )?;
    ws.write(
        "maps/m.archmap",
        r#"
archmap CM using CS {
  origin o0 observed via static_analysis @ "src/main.rs:1";
  snapshot s_a by o0 { subject a1: A { x = 5; } }
  snapshot s_b by o0 { subject b1: B { y = 5; } }
}
"#,
    )?;
    let asm = cli(
        &ws,
        &[
            "compose",
            "--assemble",
            "--correspondence",
            "Child.link",
            "--snapshots",
            "s_a,s_b",
            "--join",
            "a1.x==b1.y",
        ],
    );
    let env = parse_env(&asm)?;
    assert_eq!(
        env.verdict,
        Verdict::Established,
        "stdout={} stderr={}",
        asm.stdout,
        asm.stderr
    );

    // symmetry 名 (flip/rot) と同名 operation が自モジュール / use モジュールに共存しても
    // Transition が symmetry 優先のまま compose --merge で破綻しないこと
    let ws_ov = TempWs::new("sym_op_shadow_merge")?;
    ws_ov.write("src/main.rs", "fn a() {}\n")?;
    ws_ov.write(
        "archsig.workspace",
        "workspace T {\n  root \".\";\n  schemas [\"schemas/ov.atoms\"];\n  laws [\"laws/base_ov.law\", \"laws/ov.law\"];\n  maps [\"maps/ov.archmap\"];\n}\n",
    )?;
    ws_ov.write(
        "schemas/ov.atoms",
        r#"
schema OvSch version 1 {
  data Role "r" { A "a"; B "b"; C "c"; }
  entity Node "n" { r: Role "r"; }
}
"#,
    )?;
    ws_ov.write(
        "laws/base_ov.law",
        r#"
law BaseOv using OvSch {
  operation rot(n: Node) { n.r' = n.r; }
}
"#,
    )?;
    ws_ov.write(
        "laws/ov.law",
        r#"
law OvLaw using OvSch {
  use BaseOv;
  operation flip(n: Node) { n.r' = n.r; }
  expose p1(n: Node) { reads n.r; }
  expose p2(n: Node) { reads n.r; }
  expose p3(n: Node) { reads n.r; }
  correspondence link12(n1: Node -> n2: Node) {
    symmetry rot { A -> B; B -> C; C -> A; }
    transition rot;
  }
  correspondence link23(n1: Node -> n2: Node) {
    symmetry flip { A -> B; B -> A; }
    transition flip;
  }
  correspondence link13(n1: Node -> n2: Node) {
    symmetry flip { A -> B; B -> A; }
    transition flip;
  }
}
"#,
    )?;
    ws_ov.write(
        "maps/ov.archmap",
        r#"
archmap OvMap using OvSch {
  origin o observed via static_analysis @ "src/main.rs:1";
  snapshot s1 by o { subject n1: Node { r = Role.A; } }
}
"#,
    )?;
    let mrg = cli(
        &ws_ov,
        &[
            "compose",
            "--merge",
            "--expose",
            "OvLaw.p1",
            "--expose",
            "OvLaw.p2",
            "--expose",
            "OvLaw.p3",
            "--correspondence",
            "OvLaw.link12",
            "--correspondence",
            "OvLaw.link23",
            "--correspondence",
            "OvLaw.link13",
            "--snapshot",
            "s1",
        ],
    );
    let mrg_env = parse_env(&mrg)?;
    assert_eq!(
        mrg_env.verdict,
        Verdict::Established,
        "stdout={} stderr={}",
        mrg.stdout,
        mrg.stderr
    );
    Ok(())
}
