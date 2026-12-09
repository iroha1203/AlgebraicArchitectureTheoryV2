//! Issue #7047 CLI 回帰テスト: plan-obs `--from-trace --compare --expose` / `--change` 連携、フラグ検証 exit 64、`--verbose`/`--progress` stderr、`status --freshness`、`help` 同期。

use crate::common;

use archsig_ir::Verdict;
use common::{TRes, TempWs, cli, parse_env};
use std::fs;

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

    // 5. status --freshness: stale_content 時の next_actions は lock --rehash を出すこと
    fs::write(ws.root.join("src/main.rs"), "fn modified_content() {}\n")?;
    let st_stale = cli(&ws, &["status", "--freshness"]);
    let st_stale_env = parse_env(&st_stale)?;
    assert_eq!(st_stale_env.verdict, Verdict::Refuted);
    assert!(
        st_stale_env
            .next_actions
            .iter()
            .any(|a| matches!(a, archsig_ir::NextAction::RunCommand { command, .. } if command == "archsig lock --rehash")),
        "expected lock --rehash in next_actions, got {:?}",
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
