//! Round 8 QA Issues #8549–#8560 回帰テスト群。

use crate::common;

use archsig_ir::Verdict;
use common::{TRes, TempWs, cli, parse_env};
use std::fs;

#[test]
fn issues_8549_8550_8551_regressions() -> TRes {
    // #8549: verify --on <pareto_point> must fail-closed (exit 65, empty_candidate)
    {
        let ws = TempWs::new("iss8549_pareto_on")?;
        let schema = r#"
schema S49 version 1 {
  entity Cfg "cfg" {
    a: Q "a";
    b: Q "b";
  }
}
"#;
        let law = r#"
law L49 using S49 {
  invariant required sum_ok(c: Cfg) { c.a + c.b == 10 }
  change fix_ab(c: Cfg, da: Q, db: Q) {
    allow c.a = c.a + da cost 10;
    allow c.b = c.b + db cost 1;
  }
}
"#;
        let map = r#"
archmap M49 using S49 {
  origin o1 specification via human_adopted note "seed";
  snapshot v0 by o1 {
    subject c1: Cfg { a = 0; b = 0; }
  }
}
"#;
        ws.setup_ws(schema, law, map)?;
        let opt = parse_env(&cli(
            &ws,
            &["solve", "--change", "L49.fix_ab", "--optimize", "cost"],
        ))?;
        assert_eq!(opt.exit_code, 0, "opt={opt:?}");
        let pareto_h = opt.handle.expect("pareto handle");
        let ver_on = cli(&ws, &["verify", "--on", &format!("{pareto_h}#0")]);
        assert_eq!(
            ver_on.exit_code, 65,
            "#8549 verify --on pareto_point must exit 65: {}",
            ver_on.stdout
        );
        assert!(
            ver_on.stdout.contains("empty_candidate"),
            "stdout={}",
            ver_on.stdout
        );
    }

    // #8550: same-type multi-entity migration with renamed operation params via `via`
    // must fail-closed with exit 2 (Undetermined), never false REFUTED
    {
        let ws = TempWs::new("iss8550_multi_ent_via")?;
        let schema = r#"
schema S50 version 1 {
  entity Acc "acc" {
    bal: Q "bal";
  }
}
"#;
        let law = r#"
law L50 using S50 {
  operation xfer(src: Acc, dst: Acc) {
    src.bal' = src.bal - 1;
    dst.bal' = dst.bal + 1;
  }
  migration m50(a: Acc, b: Acc) {
    phase p0 when a.bal == 10 and b.bal == 0;
    phase p1 when a.bal == 9 and b.bal == 1;
    step s1 from p0 to p1 via xfer changes [a.bal, b.bal];
  }
}
"#;
        let map = r#"
archmap M50 using S50 {
  origin o1 specification via human_adopted note "seed";
  snapshot v0 by o1 {
    subject a1: Acc { bal = 10; }
    subject a2: Acc { bal = 0; }
  }
}
"#;
        ws.setup_ws(schema, law, map)?;
        let res = cli(
            &ws,
            &["compose", "--migrate", "L50.m50", "--max-steps", "2"],
        );
        assert_eq!(
            res.exit_code, 2,
            "#8550 ambiguous same-type multi-entity via must exit 2 (not false refuted): {}",
            res.stdout
        );
    }

    // #8551: plan-obs --from-trace rank < max-state-dim retry, --predict "op,op,op" single word, Z SNF obstruction details
    {
        let ws = TempWs::new("iss8551_hankel")?;
        let schema = r#"
schema S51 version 1 {
  entity Sys "sys" {
    x: Z "x";
  }
}
"#;
        let law = r#"
law L51 using S51 {
  operation tick(s: Sys) { s.x' = s.x + 1; }
}
"#;
        let map = r#"
archmap M51 using S51 {
  origin o1 specification via human_adopted note "trace";
  snapshot v0 by o1 { subject s0: Sys { x = 1; } }
  trace t_rank1 on Sys observing Z by o1 {
    [] => 1;
    [tick] => 2;
    [tick, tick] => 4;
    [tick, tick, tick] => 8;
  }
  trace t_z_snf on Sys observing Z by o1 {
    [] => 2;
    [tick] => 3;
    [tick, tick] => 5;
    [tick, tick, tick] => 8;
  }
}
"#;
        ws.setup_ws(schema, law, map)?;
        let r1 = cli(
            &ws,
            &[
                "plan-obs",
                "--from-trace",
                "t_rank1",
                "--max-state-dim",
                "2",
                "--predict",
                "tick,tick,tick,tick",
            ],
        );
        assert_eq!(
            r1.exit_code, 0,
            "#8551 rank-1 trace under --max-state-dim 2 must succeed: {}",
            r1.stdout
        );
        let env1 = parse_env(&r1)?;
        assert_eq!(env1.verdict, Verdict::Established);
        let h1 = env1.handle.expect("hankel handle");
        let ev1 = fs::read_to_string(ws.root.join(".archsig/evidence").join(format!("{h1}.json")))?;
        assert!(
            ev1.contains("16"),
            "#8551 single 4-step word tick,tick,tick,tick should predict 16: {ev1}"
        );

        let r2 = cli(
            &ws,
            &[
                "plan-obs",
                "--from-trace",
                "t_z_snf",
                "--max-state-dim",
                "1",
            ],
        );
        assert_eq!(
            r2.exit_code, 1,
            "#8551 Z SNF obstruction must be refuted: {}",
            r2.stdout
        );
        assert!(
            r2.stdout.contains("snf_diagonals") || r2.stdout.contains("condition_failures"),
            "#8551 Z SNF obstruction must surface details in findings: {}",
            r2.stdout
        );
    }

    Ok(())
}

#[test]
fn issues_8552_8553_8554_regressions() -> TRes {
    // #8552: verify --from-diff with 0 unaffected / ancestor --baseline / --snapshot S --locked
    {
        let ws = TempWs::new("iss8552_incremental_locked")?;
        ws.write("src/a.rs", "let a = 1;\n")?;
        ws.write("src/b.rs", "let b = 2;\n")?;
        let schema = r#"
schema S52 version 1 {
  entity A "a" { v: Z "v"; }
  entity B "b" { w: Z "w"; }
}
"#;
        let law = r#"
law L52 using S52 {
  invariant required a_pos(a: A) { a.v > 0 }
  invariant required b_pos(b: B) { b.w > 0 }
}
"#;
        let map = r#"
archmap M52 using S52 {
  origin oa1 observed via static_analysis @ "src/a.rs:1-1";
  origin ob1 observed via static_analysis @ "src/b.rs:1-1";
  snapshot v1 by oa1 {
    subject a1: A { v = 1; }
    subject b1: B { w = 2 by ob1; }
  }
}
"#;
        ws.setup_ws(schema, law, map)?;
        assert_eq!(cli(&ws, &["lock"]).exit_code, 0);
        let ver_v1 = parse_env(&cli(&ws, &["verify", "--snapshot", "v1"]))?;
        assert_eq!(ver_v1.exit_code, 0);
        let h_v1 = ver_v1.handle.expect("v1 verify handle");

        // Edit src/a.rs and record v2 extends v1 with new anchor on src/a.rs
        ws.write("src/a.rs", "let a = 10;\n")?;
        let map_v2 = r#"
archmap M52 using S52 {
  origin oa1 observed via static_analysis @ "src/a.rs:1-1";
  origin ob1 observed via static_analysis @ "src/b.rs:1-1";
  origin oa2 observed via static_analysis @ "src/a.rs:1-1";
  snapshot v1 by oa1 {
    subject a1: A { v = 1; }
    subject b1: B { w = 2 by ob1; }
  }
  snapshot v2 extends v1 by oa2 {
    update a1 { v = 10; }
  }
}
"#;
        ws.write("maps/m.archmap", map_v2)?;
        // Refresh lock so oa2 & ob1 are fresh, then verify --snapshot v2 --from-diff --baseline h_v1
        assert_eq!(cli(&ws, &["lock", "--rehash"]).exit_code, 0);
        let dif_a = parse_env(&cli(&ws, &["diff", "--impact", "--changed", "src/a.rs"]))?;
        let h_dif_a = dif_a.handle.expect("diff handle");
        let inc_anc = cli(
            &ws,
            &[
                "verify",
                "--snapshot",
                "v2",
                "--from-diff",
                &h_dif_a,
                "--baseline",
                &h_v1,
            ],
        );
        assert_eq!(
            inc_anc.exit_code, 0,
            "#8552 ancestor --baseline v1 must work for v2 extends v1: {}",
            inc_anc.stdout
        );

        // 0 unaffected invariants (both src/a.rs and src/b.rs changed) succeeds without prior v2 baseline
        let dif_ab = parse_env(&cli(
            &ws,
            &["diff", "--impact", "--changed", "src/a.rs,src/b.rs"],
        ))?;
        let h_dif_ab = dif_ab.handle.expect("diff ab handle");
        let inc_zero = cli(
            &ws,
            &["verify", "--snapshot", "v2", "--from-diff", &h_dif_ab],
        );
        assert_eq!(
            inc_zero.exit_code, 0,
            "#8552 0 unaffected invariants must succeed without baseline: {}",
            inc_zero.stdout
        );

        // --snapshot v2 --locked: v1 has an old anchor on src/old.rs that goes stale,
        // while v2 replaces it with src/new.rs (fresh) -> --snapshot v2 --locked must pass!
        ws.write("src/old.rs", "let old = 1;\n")?;
        ws.write("src/new.rs", "let new = 10;\n")?;
        let map_locked = r#"
archmap M52 using S52 {
  origin o_old observed via static_analysis @ "src/old.rs:1-1";
  origin o_new observed via static_analysis @ "src/new.rs:1-1";
  snapshot v1 by o_old {
    subject a1: A { v = 1; }
  }
  snapshot v2 extends v1 by o_new {
    update a1 { v = 10; }
  }
}
"#;
        ws.write("maps/m.archmap", map_locked)?;
        assert_eq!(cli(&ws, &["lock", "--rehash"]).exit_code, 0);
        // Make src/old.rs stale; v2's anchor is src/new.rs (fresh)
        ws.write("src/old.rs", "let old = 999;\n")?;
        let v2_locked_ok = cli(&ws, &["verify", "--snapshot", "v2", "--locked"]);
        assert_eq!(
            v2_locked_ok.exit_code, 0,
            "#8552 --snapshot v2 --locked should pass when v2 anchors are fresh: {}",
            v2_locked_ok.stdout
        );
        // Make src/new.rs stale -> --snapshot v2 --locked must fail-closed (exit 65)
        ws.write("src/new.rs", "let new = 999;\n")?;
        let v2_locked_fail = cli(&ws, &["verify", "--snapshot", "v2", "--locked"]);
        assert_eq!(
            v2_locked_fail.exit_code, 65,
            "#8552 --snapshot v2 --locked must reject stale v2 anchor: {}",
            v2_locked_fail.stdout
        );
    }

    // #8553: TLA+ lasso back-edge action, multi-entity deadlock --from-tla, --from-mapping --law-module re-scoping
    {
        let ws = TempWs::new("iss8553_tla")?;
        let schema = r#"
schema S53 version 1 {
  entity Worker "w" {
    st: Z "st";
  }
  entity Queue "q" {
    sz: Z "sz";
  }
}
"#;
        let law = r#"
law ModA using S53 {
  view done(w: Worker): Bool = w.st == 2;
  operation step_a(w: Worker) when w.st < 2 { w.st' = 1 - w.st; }
  operation pair_op(w: Worker, q: Queue) when w.st == 0 and q.sz == 0 {
    w.st' = 1;
    q.sz' = 1;
  }
}
law ModB using S53 {
  view done(w: Worker): Bool = w.st == 2;
  operation step_a(w: Worker) when w.st < 2 { w.st' = 1 - w.st; }
}
law ModDl using S53 {
  operation pair_op(w: Worker, q: Queue) when w.st == 0 and q.sz == 0 {
    w.st' = 1;
    q.sz' = 1;
  }
}
law ModNoView using S53 {
  operation step_a(w: Worker) when w.st < 2 { w.st' = 1 - w.st; }
}
"#;
        let map = r#"
archmap M53 using S53 {
  origin o1 specification via human_adopted note "seed";
  snapshot v0 by o1 {
    subject w1: Worker { st = 0; }
    subject q1: Queue { sz = 0; }
  }
}
"#;
        ws.setup_ws(schema, law, map)?;
        let exp = cli(
            &ws,
            &[
                "tla",
                "export",
                "--snapshot",
                "v0",
                "--law-module",
                "ModA",
                "--subject",
                "w1",
                "--op",
                "step_a",
                "--bound",
                "st=0..2",
                "--eventually",
                "done",
                "--out",
                "tla_a",
                "--create-parents",
            ],
        );
        assert_eq!(exp.exit_code, 0, "exp={}", exp.stdout);

        // --from-mapping --law-module ModB re-scopes view `done` to ModB.done
        let re_exp = cli(
            &ws,
            &[
                "tla",
                "export",
                "--from-mapping",
                "tla_a/tla-mapping.json",
                "--law-module",
                "ModB",
                "--out",
                "tla_b",
                "--create-parents",
            ],
        );
        assert_eq!(
            re_exp.exit_code, 0,
            "#8553 --from-mapping --law-module ModB must re-scope view: {}",
            re_exp.stdout
        );

        // --from-mapping --law-module ModNoView fails (exit 65) because `done` does not exist in ModNoView
        let re_fail = cli(
            &ws,
            &[
                "tla",
                "export",
                "--from-mapping",
                "tla_a/tla-mapping.json",
                "--law-module",
                "ModNoView",
                "--out",
                "tla_noview",
                "--create-parents",
            ],
        );
        assert_eq!(
            re_fail.exit_code, 65,
            "#8553 missing view in overridden --law-module must exit 65: {}",
            re_fail.stdout
        );

        // Lasso back-edge action preserved into plan-obs --test-cases --from-tla
        let lasso_log = "TLC2 Version 2026.12.27\nParsing file ModA_v0.tla\nError: Temporal property Prop_done was violated.\nError: The following behavior constitutes a counter-example:\nState 1: <Initial predicate>\n/\\ st = 0\nState 2: <Action_step_a line 10, col 1 to line 12, col 1 of module ModA_v0>\n/\\ st = 1\nBack to state 1: <Action_step_a line 10, col 1 to line 12, col 1 of module ModA_v0>\n4 states generated, 2 distinct states found, 0 states left on queue.\nFinished in 00s at (2026-12-27 11:26:13)\n";
        ws.write("tla_a/lasso.log", lasso_log)?;
        let ing = parse_env(&cli(
            &ws,
            &[
                "tla",
                "ingest",
                "--mapping",
                "tla_a/tla-mapping.json",
                "--tlc-log",
                "tla_a/lasso.log",
                "--map",
                "maps/m.archmap",
                "--snapshot",
                "v_lasso",
            ],
        ))?;
        assert_eq!(ing.exit_code, 1);
        let h_tla = ing.handle.expect("tla handle");
        let tc = cli(
            &ws,
            &["plan-obs", "--test-cases", "--from-tla", &h_tla, "-H"],
        );
        assert_eq!(tc.exit_code, 0, "tc={}", tc.stdout);
        assert!(
            tc.stdout.contains("Back to State 1") && tc.stdout.contains("step_a"),
            "#8553 lasso back-edge action must appear in TC-TLA-01: {}",
            tc.stdout
        );

        // Multi-entity deadlock --from-tla
        let exp_dl = cli(
            &ws,
            &[
                "tla",
                "export",
                "--snapshot",
                "v0",
                "--law-module",
                "ModDl",
                "--subject",
                "w1",
                "--subject",
                "q1",
                "--op",
                "pair_op",
                "--bound",
                "st=0..2",
                "--bound",
                "sz=0..2",
                "--out",
                "tla_dl",
                "--create-parents",
            ],
        );
        assert_eq!(exp_dl.exit_code, 0, "exp_dl={}", exp_dl.stdout);
        let dl_log = "TLC2 Version 2026.12.27\nParsing file ModDl_v0.tla\nError: Deadlock reached.\nError: The following behavior constitutes a counter-example:\nState 1: <Initial predicate>\n/\\ w1_st = 0\n/\\ q1_sz = 0\nState 2: <Action_pair_op_w1_q1 line 10, col 1 to line 14, col 1 of module ModDl_v0>\n/\\ w1_st = 1\n/\\ q1_sz = 1\n2 states generated, 2 distinct states found, 0 states left on queue.\nFinished in 00s at (2026-12-27 11:26:13)\n";
        ws.write("tla_dl/dl.log", dl_log)?;
        let ing_dl = parse_env(&cli(
            &ws,
            &[
                "tla",
                "ingest",
                "--mapping",
                "tla_dl/tla-mapping.json",
                "--tlc-log",
                "tla_dl/dl.log",
                "--map",
                "maps/m.archmap",
                "--snapshot",
                "v_dl",
            ],
        ))?;
        assert_eq!(ing_dl.exit_code, 1);
        let h_dl = ing_dl.handle.expect("dl handle");
        let tc_dl = cli(&ws, &["plan-obs", "--test-cases", "--from-tla", &h_dl]);
        assert_eq!(
            tc_dl.exit_code, 0,
            "#8553 multi-entity deadlock --from-tla must succeed: {}",
            tc_dl.stdout
        );
    }

    // #8554: 3-branch compose --merge on Z + linear inequalities -> ESTABLISHED + verify --on
    {
        let ws = TempWs::new("iss8554_merge3")?;
        let schema = r#"
schema S54 version 1 {
  entity Budget "b" {
    x: Z "x";
    y: Z "y";
    z: Z "z";
  }
}
"#;
        let law = r#"
law L54 using S54 {
  invariant required cap(b: Budget) { b.x + b.y + b.z <= 10 }
  change c1(b: Budget) { allow b.x = 3; goal b.x' == 3; }
  change c2(b: Budget) { allow b.y = 3; goal b.y' == 3; }
  change c3(b: Budget) { allow b.z = 3; goal b.z' == 3; }
  change c3_bad(b: Budget) { allow b.z = 8; goal b.z' == 8; }
}
"#;
        let map = r#"
archmap M54 using S54 {
  origin o1 specification via human_adopted note "seed";
  snapshot v0 by o1 { subject b1: Budget { x = 0; y = 0; z = 0; } }
}
"#;
        ws.setup_ws(schema, law, map)?;
        let h1 = parse_env(&cli(&ws, &["solve", "--change", "L54.c1"]))?
            .handle
            .unwrap();
        let h2 = parse_env(&cli(&ws, &["solve", "--change", "L54.c2"]))?
            .handle
            .unwrap();
        let h3 = parse_env(&cli(&ws, &["solve", "--change", "L54.c3"]))?
            .handle
            .unwrap();
        let h3_bad = parse_env(&cli(&ws, &["solve", "--change", "L54.c3_bad"]))?
            .handle
            .unwrap();

        let m_ok = parse_env(&cli(
            &ws,
            &[
                "compose",
                "--merge",
                &format!("{h1}#0"),
                &format!("{h2}#0"),
                &format!("{h3}#0"),
            ],
        ))?;
        assert_eq!(
            m_ok.exit_code, 0,
            "#8554 3-branch Z ineq merge ok: {m_ok:?}"
        );
        let hm = m_ok.handle.expect("merge handle");
        let ver_m = cli(&ws, &["verify", "--on", &format!("{hm}#0")]);
        assert_eq!(
            ver_m.exit_code, 0,
            "#8554 verify --on 3-branch merged handle must succeed: {}",
            ver_m.stdout
        );

        let m_bad = cli(
            &ws,
            &[
                "compose",
                "--merge",
                &format!("{h1}#0"),
                &format!("{h2}#0"),
                &format!("{h3_bad}#0"),
            ],
        );
        assert_eq!(
            m_bad.exit_code, 1,
            "#8554 violating 3-branch merge must be refuted: {}",
            m_bad.stdout
        );
    }

    Ok(())
}

#[test]
fn issues_8555_8556_8557_regressions() -> TRes {
    // #8555: next_actions, init --dir, triage --law-module & baseline violation, no spurious tla export
    {
        let ws = TempWs::new("iss8555_ux")?;
        let schema = r#"
schema S55 version 1 {
  entity Item "i" {
    v: Z "v";
  }
}
"#;
        let law = r#"
law Mod1 using S55 {
  invariant required eq10(i: Item) { i.v == 10 }
  change fix_v(i: Item, d: Z) { allow i.v = i.v + d; }
}
law ModIneq using S55 {
  invariant required pos(i: Item) { i.v > 0 }
  change fix_v(i: Item, d: Z) { allow i.v = i.v + d; }
}
law Mod2 using S55 {
  invariant required small(i: Item) { i.v < 100 }
}
"#;
        let map = r#"
archmap M55 using S55 {
  origin o1 observed via static_analysis @ "a.rs:1-1";
  origin o2 proposed via llm_candidate @ "a.rs:1-1";
  snapshot v0 by o1 {
    subject it: Item { v = -5; }
    candidate it.v = -1 by o2;
  }
}
"#;
        ws.write("a.rs", "let v = -5;\n")?;
        ws.setup_ws(schema, law, map)?;

        // Refuted verify emits next_actions with explain & solve
        let ver = cli(&ws, &["verify", "--law-module", "Mod1"]);
        assert_eq!(ver.exit_code, 1);
        assert!(
            ver.stdout.contains("archsig explain") && ver.stdout.contains("archsig solve"),
            "#8555 refuted verify must emit explain & solve next_actions: {}",
            ver.stdout
        );

        // Single concrete solve emits verify --on & record --on
        let sol = cli(
            &ws,
            &["solve", "--change", "Mod1.fix_v", "--law-module", "Mod1"],
        );
        assert_eq!(sol.exit_code, 0, "sol={}", sol.stdout);
        assert!(
            sol.stdout.contains("archsig verify --on")
                && sol.stdout.contains("archsig record --on"),
            "#8555 concrete solve must emit verify --on & record --on: {}",
            sol.stdout
        );

        // UNDETERMINED without operation must NOT recommend tla export
        let undet = cli(
            &ws,
            &[
                "solve",
                "--change",
                "ModIneq.fix_v",
                "--law-module",
                "ModIneq",
            ],
        );
        assert_eq!(undet.exit_code, 2, "undet={}", undet.stdout);
        assert!(
            !undet.stdout.contains("tla export"),
            "#8555 UNDETERMINED without operation must NOT recommend tla export: {}",
            undet.stdout
        );

        // init --dir includes --workspace
        let init_sub = ws.root.join("sub_init");
        let init_out = cli(&ws, &["init", "--dir", init_sub.to_str().unwrap()]);
        assert_eq!(init_out.exit_code, 0, "init={}", init_out.stdout);
        assert!(
            init_out.stdout.contains("--workspace"),
            "#8555 init --dir must include --workspace in next_actions: {}",
            init_out.stdout
        );

        // triage --law-module Mod2 does not report Mod1's baseline_violation; Mod1 detects baseline_violation; NonExistent exits 64/65
        let tr2 = cli(&ws, &["triage", "--law-module", "Mod2"]);
        assert!(
            !tr2.stdout.contains("baseline_violation"),
            "tr2={}",
            tr2.stdout
        );
        let tr1 = cli(&ws, &["triage", "--law-module", "Mod1"]);
        assert_eq!(tr1.exit_code, 1, "tr1={}", tr1.stdout);
        assert!(
            tr1.stdout.contains("baseline_violation"),
            "#8555 baseline violation must be explicitly reported: {}",
            tr1.stdout
        );
        let tr_bad = cli(&ws, &["triage", "--law-module", "NonExistent"]);
        assert!(
            tr_bad.exit_code == 64 || tr_bad.exit_code == 65,
            "#8555 unknown --law-module must exit 64/65: {}",
            tr_bad.stdout
        );
    }

    // #8556: solve --optimize Q inequalities, scope vs cost, --from pareto#0 -> verify --on, fixed nonlinear folding
    {
        let ws = TempWs::new("iss8556_opt")?;
        let schema = r#"
schema S56 version 1 {
  entity Plan "p" {
    a: Q "a";
    b: Q "b";
    c: Q "c";
    k: Q "k";
  }
}
"#;
        let law = r#"
law L56 using S56 {
  invariant required ge10(p: Plan) { p.a + p.b + p.c >= 10 }
  invariant required fixed_nl(p: Plan) { p.k * p.k == 4 }
  change tune(p: Plan, da: Q, db: Q, dc: Q) {
    fix p.k;
    allow p.a = p.a + da cost 10;
    allow p.b = p.b + db cost 1;
    allow p.c = p.c + dc cost 2;
  }
}
"#;
        let map = r#"
archmap M56 using S56 {
  origin o1 specification via human_adopted note "seed";
  snapshot v0 by o1 {
    subject p1: Plan { a = 0; b = 0; c = 0; k = 2; }
  }
}
"#;
        ws.setup_ws(schema, law, map)?;
        let opt_cost = parse_env(&cli(
            &ws,
            &["solve", "--change", "L56.tune", "--optimize", "cost"],
        ))?;
        assert_eq!(
            opt_cost.exit_code, 0,
            "#8556 Q ineq + fixed_nl opt_cost: {opt_cost:?}"
        );
        let pareto_h = opt_cost.handle.expect("pareto handle");

        // Synthesize concrete patch from Pareto handle #0 and verify --on
        let concrete = parse_env(&cli(&ws, &["solve", "--from", &format!("{pareto_h}#0")]))?;
        assert_eq!(
            concrete.exit_code, 0,
            "#8556 --from pareto#0 must synthesize concrete patch: {concrete:?}"
        );
        let ch_h = concrete.handle.expect("concrete handle");
        let ver_c = cli(&ws, &["verify", "--on", &format!("{ch_h}#0")]);
        assert_eq!(
            ver_c.exit_code, 0,
            "#8556 verify --on synthesized patch must pass: {}",
            ver_c.stdout
        );

        // Distinguish --optimize scope (|scope|=1, cost=10) vs --optimize cost (|scope|=2, cost=3)
        let ws2 = TempWs::new("iss8556_scope_vs_cost")?;
        let sch2 = r#"
schema S56b version 1 {
  entity E "e" {
    a: Q "a";
    b: Q "b";
    c: Q "c";
  }
}
"#;
        let law2 = r#"
law L56b using S56b {
  invariant required eq1(e: E) { e.a + e.b == 10 }
  invariant required eq2(e: E) { e.a + e.c == 10 }
  change ch(e: E, da: Q, db: Q, dc: Q) {
    allow e.a = e.a + da cost 10;
    allow e.b = e.b + db cost 1;
    allow e.c = e.c + dc cost 2;
  }
}
"#;
        let map2 = r#"
archmap M56b using S56b {
  origin o1 specification via human_adopted note "seed";
  snapshot v0 by o1 { subject e1: E { a = 0; b = 0; c = 0; } }
}
"#;
        ws2.setup_ws(sch2, law2, map2)?;
        let sc = cli(
            &ws2,
            &["solve", "--change", "L56b.ch", "--optimize", "scope"],
        );
        let co = cli(
            &ws2,
            &["solve", "--change", "L56b.ch", "--optimize", "cost"],
        );
        assert_eq!(sc.exit_code, 0, "sc={}", sc.stdout);
        assert_eq!(co.exit_code, 0, "co={}", co.stdout);
        assert!(
            sc.stdout.contains("\"scope_size\":1"),
            "#8556 --optimize scope must pick |scope|=1: {}",
            sc.stdout
        );
        assert!(
            co.stdout.contains("\"scope_cost\":\"3\""),
            "#8556 --optimize cost must pick cost=3: {}",
            co.stdout
        );
    }

    // #8557: solve --future-req Z --rational-relax, cross-module, repeated; compose --visibility real field names & blind-spot finding
    {
        let ws = TempWs::new("iss8557_fr_vis")?;
        let schema = r#"
schema S57 version 1 {
  entity Svc "s" {
    cap: Z "cap";
    used: Z "used";
    secret: Z "secret";
  }
}
"#;
        let law = r#"
law Core using S57 {
  invariant required bal(s: Svc) { s.cap - s.used == 0 }
  change tune(s: Svc, dc: Z, du: Z) {
    allow s.cap = s.cap + dc;
    allow s.used = s.used + du;
  }
  expose pub(s: Svc) {
    reads s.cap;
    optional_reads s.used cost 1;
    optional_reads s.secret cost 2;
  }
}
law Roadmap using S57 {
  invariant required grow1(s: Svc, r1: Z) { s.cap - r1 == 0 }
  invariant required grow2(s: Svc, r2: Z) { s.used - r2 == 0 }
}
"#;
        let map = r#"
archmap M57 using S57 {
  origin o1 specification via human_adopted note "seed";
  snapshot v0 by o1 { subject s1: Svc { cap = 5; used = 5; secret = 1; } }
}
"#;
        ws.setup_ws(schema, law, map)?;
        let fr = cli(
            &ws,
            &[
                "solve",
                "--law-module",
                "Core",
                "--change",
                "tune",
                "--future-req",
                "Roadmap.grow1",
                "--future-req",
                "Roadmap.grow2",
                "--rational-relax",
            ],
        );
        assert_eq!(
            fr.exit_code, 1,
            "#8557 Z --future-req --rational-relax + cross-module + repeated must evaluate (obstructed on coupled r1/r2): {}",
            fr.stdout
        );
        assert!(
            fr.stdout.contains("future_req_lift_obstructed")
                && fr.stdout.contains("explicit Z -> Q rational relaxation"),
            "#8557 expected lift obstruction and explicit --rational-relax caveat: {}",
            fr.stdout
        );

        let ws_vis = TempWs::new("iss8557_vis_only")?;
        let law_vis = r#"
law CoreVis using S57 {
  invariant required bal(s: Svc) { s.cap - s.used == 0 }
  change tune(s: Svc, dc: Z, du: Z) {
    allow s.cap = s.cap + dc;
    allow s.used = s.used + du;
  }
  expose pub(s: Svc) {
    reads s.cap;
    optional_reads s.used cost 1;
    optional_reads s.secret cost 2;
  }
}
"#;
        ws_vis.setup_ws(schema, law_vis, map)?;
        let vis = cli(
            &ws_vis,
            &[
                "compose",
                "--visibility",
                "--expose",
                "CoreVis.pub",
                "--change",
                "CoreVis.tune",
            ],
        );
        assert!(
            !vis.stdout.contains("::opt_"),
            "#8557 compose --visibility must print real DSL field names, not ::opt_: {}",
            vis.stdout
        );
        assert!(
            vis.stdout.contains("s.used"),
            "#8557 expected real field name s.used in visibility output: {}",
            vis.stdout
        );
        assert!(
            vis.stdout.contains("coverage_gap"),
            "#8557 expected coverage_gap blind-spot finding in visibility output: {}",
            vis.stdout
        );
    }

    Ok(())
}

#[test]
fn issues_8558_8559_8560_regressions() -> TRes {
    // #8558: unused Q field consistency, --goal repair Z linear fallback, --coverage ViewCall + 2-field pair
    {
        let ws = TempWs::new("iss8558_plan_obs")?;
        let schema = r#"
schema S58 version 1 {
  data Mode "m" { Fast "f"; Safe "s"; }
  entity Cfg "c" {
    a: Z "a";
    b: Z "b";
    unused_q: Q "uq";
    mode: Mode "mode";
  }
}
"#;
        let law = r#"
law L58 using S58 {
  view is_fast(c: Cfg): Bool = c.mode == Fast;
  invariant required eq_ab(c: Cfg) { c.a - c.b == 0 }
  invariant required mode_ok(c: Cfg) { is_fast(c) or c.mode == Safe }
  change fix_a(c: Cfg, d: Z) { allow c.a = c.a + d; }
  expose pub(c: Cfg) { reads c.mode; }
}
"#;
        let map = r#"
archmap M58 using S58 {
  origin o1 specification via human_adopted note "base";
  origin p1 proposed via llm_candidate note "hyp";
  snapshot v0 by o1 {
    subject c1: Cfg { a = 5; b = 5; unused_q = 1/2; mode = Fast; }
  }
  interpretation hyp on v0 {
    branch h1 by p1 { c1.a = 5; c1.b = 5; }
    branch h2 by p1 { c1.a = 3; c1.b = 5; }
  }
}
"#;
        ws.setup_ws(schema, law, map)?;
        let p_default = parse_env(&cli(
            &ws,
            &[
                "plan-obs",
                "--interpretation",
                "hyp",
                "--target",
                "L58.eq_ab",
            ],
        ))?;
        let p_decide = parse_env(&cli(
            &ws,
            &[
                "plan-obs",
                "--interpretation",
                "hyp",
                "--target",
                "L58.eq_ab",
                "--goal",
                "decide",
            ],
        ))?;
        assert_eq!(
            p_default.verdict, p_decide.verdict,
            "#8558 unused Q field must not cause --goal default vs decide mismatch"
        );

        let p_rep = cli(
            &ws,
            &[
                "plan-obs",
                "--interpretation",
                "hyp",
                "--target",
                "L58.eq_ab",
                "--goal",
                "repair",
                "--change",
                "L58.fix_a",
            ],
        );
        assert_eq!(
            p_rep.exit_code, 0,
            "#8558 --goal repair on 1-var Z linear allow must succeed: {}",
            p_rep.stdout
        );

        let cov = cli(
            &ws,
            &[
                "plan-obs",
                "--coverage",
                "--snapshot",
                "v0",
                "--expose",
                "L58.pub",
            ],
        );
        assert_eq!(
            cov.exit_code, 1,
            "#8558 --coverage with unexposed 2-var eq_ab must return exit 1 (refuted): {}",
            cov.stdout
        );
        assert!(
            cov.stdout.contains("coverage_recommendation"),
            "#8558 2-var coupled invariant must emit 2-field pair recommendation: {}",
            cov.stdout
        );
    }

    // #8559: branching DAG + after, 20-layer diamond DAG, Bool/enum phase when, multi-entity verify --all-words exit 2
    {
        let ws = TempWs::new("iss8559_migrate_allwords")?;
        let schema = r#"
schema S59 version 1 {
  data Stage "st" { Init "i"; Done "d"; }
  entity Node "n" {
    flag: Bool "flag";
    st: Stage "st";
    x: Z "x";
  }
  entity Peer "p" {
    y: Z "y";
  }
}
"#;
        let mut diamond = String::from(
            r#"
law L59 using S59 {
  invariant required multi_ok(n: Node, p: Peer) { n.x + p.y >= 0 }
  operation inc(n: Node) { n.x' = n.x + 1; }
  operation do_flip(n: Node) {
    n.flag' = true;
    n.st' = Done;
  }
  migration m_bool(n: Node) {
    phase p0 when n.flag == false and n.st == Init;
    phase p1 when n.flag == true and n.st == Done;
    step flip from p0 to p1 via do_flip changes [n.flag, n.st];
  }
  migration m_branch_after(n: Node) {
    phase p0;
    phase p1;
    phase p2;
    phase p3;
    step s1 from p0 to p1 changes [n.x] cost 1;
    step s2 from p0 to p2 changes [n.x] cost 2;
    step s3 from p1 to p3 changes [n.x] cost 1 after s1;
    step s4 from p2 to p3 changes [n.x] cost 1 after s2;
  }
  migration m_diamond20(n: Node) {
"#,
        );
        diamond.push_str("    phase l0;\n");
        for i in 1..=20 {
            diamond.push_str(&format!(
                "    phase a{i};\n    phase b{i};\n    phase l{i};\n"
            ));
        }
        for i in 1..=20 {
            let prev = format!("l{}", i - 1);
            diamond.push_str(&format!(
                "    step sa{i} from {prev} to a{i} changes [n.x] cost 1;\n    step sb{i} from {prev} to b{i} changes [n.x] cost 2;\n    step ja{i} from a{i} to l{i} changes [n.x] cost 1;\n    step jb{i} from b{i} to l{i} changes [n.x] cost 1;\n"
            ));
        }
        diamond.push_str("  }\n}\n");

        let map = r#"
archmap M59 using S59 {
  origin o1 specification via human_adopted note "seed";
  snapshot v0 by o1 {
    subject n1: Node { flag = false; st = Init; x = 1; }
    subject p1: Peer { y = 1; }
  }
}
"#;
        ws.setup_ws(schema, &diamond, map)?;
        let mb = cli(
            &ws,
            &["compose", "--migrate", "L59.m_bool", "--max-steps", "2"],
        );
        assert_eq!(mb.exit_code, 0, "#8559 Bool/enum migrate: {}", mb.stdout);

        let mba = cli(
            &ws,
            &[
                "compose",
                "--migrate",
                "L59.m_branch_after",
                "--max-steps",
                "3",
            ],
        );
        assert_eq!(
            mba.exit_code, 0,
            "#8559 branching DAG + after migrate: {}",
            mba.stdout
        );

        let md = cli(
            &ws,
            &[
                "compose",
                "--migrate",
                "L59.m_diamond20",
                "--from-phase",
                "l0",
                "--to-phase",
                "l20",
                "--max-steps",
                "40",
            ],
        );
        assert_eq!(
            md.exit_code, 0,
            "#8559 20-layer diamond DAG must succeed within bag budget: {}",
            md.stdout
        );

        let aw = cli(
            &ws,
            &[
                "verify",
                "--all-words",
                "--law-module",
                "L59",
                "--entity",
                "Node",
            ],
        );
        assert_eq!(
            aw.exit_code, 2,
            "#8559 multi-entity verify --all-words must exit 2 (not 64): {}",
            aw.stdout
        );
        assert!(
            aw.stdout.contains("tla export"),
            "#8559 multi-entity verify --all-words must recommend tla export: {}",
            aw.stdout
        );
    }

    // #8560: diff --on Fp isolation, Q discrete multi-allow, Set<FiniteEnum>, 2-hop Ref<E>, --assemble --join validation
    {
        let ws = TempWs::new("iss8560_misc")?;
        let schema = r#"
schema S60 version 1 {
  data Perm "p" { Read "r"; Write "w"; }
  entity Leaf "l" { lim: Q "lim"; }
  entity Mid "m" { leaf: Ref<Leaf> "leaf"; }
  entity Root "r" {
    mid: Ref<Mid> "mid";
    val: Q "val";
    perms: Set<Perm> "perms";
  }
  entity TagFp "tf" { tag: Fp(7) "tag"; }
}
"#;
        let law = r#"
law L60 using S60 {
  invariant required root_ok(r: Root) { r.val == r.mid.leaf.lim }
  invariant required has_read(r: Root) { Read in r.perms }
  change fix_val(r: Root, d: Q) { allow r.val = r.val + d; }
  change pick_val(r: Root) {
    allow r.val = 1 cost 1;
    allow r.val = 10 cost 2;
  }
  change fix_perms(r: Root, ps: Set<Perm>) { allow r.perms = ps; }
}
"#;
        let map = r#"
archmap M60 using S60 {
  origin o1 specification via human_adopted note "seed";
  snapshot v0 by o1 {
    subject l1: Leaf { lim = 10; }
    subject m1: Mid { leaf = @v0/l1; }
    subject r1: Root { mid = @v0/m1; val = 1; perms = { Write }; }
    subject tf1: TagFp { tag = 3 mod 7; }
  }
  snapshot v1 by o1 {
    subject l1: Leaf { lim = 10; }
  }
}
"#;
        ws.setup_ws(schema, law, map)?;

        // 2-hop Ref<E> in solve + diff --on ignoring unrelated Fp(7) entity
        let s2hop = parse_env(&cli(
            &ws,
            &[
                "solve",
                "--snapshot",
                "v0",
                "--change",
                "L60.fix_val",
                "--target",
                "L60.root_ok",
            ],
        ))?;
        assert_eq!(s2hop.exit_code, 0, "#8560 2-hop Ref<E> solve: {s2hop:?}");
        let h2hop = s2hop.handle.expect("2-hop handle");
        let df = cli(
            &ws,
            &[
                "diff",
                "v0",
                "--on",
                &format!("{h2hop}#0"),
                "--target",
                "L60.root_ok",
            ],
        );
        assert_eq!(
            df.exit_code, 0,
            "#8560 diff --on must ignore unrelated Fp(7) entity: {}",
            df.stdout
        );

        // Also exercise diff --on WITHOUT --target to cover diff/revision.rs Fp entity-type filter
        let df_all = cli(&ws, &["diff", "v0", "--on", &format!("{h2hop}#0")]);
        assert_eq!(
            df_all.exit_code, 1,
            "#8560 diff --on (no --target) must evaluate without unsupported_coeff_ring: {}",
            df_all.stdout
        );
        assert!(
            !df_all.stdout.contains("unsupported_coeff_ring")
                && df_all.stdout.contains("invariant_fixed"),
            "stdout={}",
            df_all.stdout
        );

        // Q discrete multi-allow solve --optimize
        let qopt = cli(
            &ws,
            &[
                "solve",
                "--snapshot",
                "v0",
                "--change",
                "L60.pick_val",
                "--target",
                "L60.root_ok",
                "--optimize",
                "cost",
            ],
        );
        assert_eq!(
            qopt.exit_code, 0,
            "#8560 Q discrete multi-allow --optimize must succeed: {}",
            qopt.stdout
        );

        // Set<FiniteEnum> finite_repair solve
        let sset = cli(
            &ws,
            &[
                "solve",
                "--snapshot",
                "v0",
                "--change",
                "L60.fix_perms",
                "--target",
                "L60.has_read",
            ],
        );
        assert_eq!(
            sset.exit_code, 0,
            "#8560 Set<FiniteEnum> solve must succeed: {}",
            sset.stdout
        );

        // compose --assemble --join rejects undefined entity/field with exit 65
        let bad_ent = cli(
            &ws,
            &[
                "compose",
                "--assemble",
                "--snapshots",
                "v0,v1",
                "--join",
                "NoSuchEnt.id==Leaf.lim",
            ],
        );
        assert_eq!(
            bad_ent.exit_code, 65,
            "#8560 unknown --join entity must exit 65: {}",
            bad_ent.stdout
        );
        let bad_fld = cli(
            &ws,
            &[
                "compose",
                "--assemble",
                "--snapshots",
                "v0,v1",
                "--join",
                "Leaf.no_such_field==Leaf.lim",
            ],
        );
        assert_eq!(
            bad_fld.exit_code, 65,
            "#8560 unknown --join field must exit 65: {}",
            bad_fld.stdout
        );
    }

    // R1 review counterexample regressions (Major 1, Major 2, Major 4)
    {
        // R1 Major 1: Q inequality --optimize scope,cost returns 2D non-dominated Pareto front
        let ws = TempWs::new("r1_m1_q_pareto_2d")?;
        let schema = r#"
schema R1S1 version 1 {
  entity P "p" { a: Q "a"; b: Q "b"; c: Q "c"; }
}
"#;
        let law = r#"
law R1L1 using R1S1 {
  invariant required ge1(p: P) { p.a + p.b >= 10 }
  invariant required ge2(p: P) { p.a + p.c >= 10 }
  change ch(p: P, da: Q, db: Q, dc: Q) {
    allow p.a = p.a + da cost 10;
    allow p.b = p.b + db cost 1;
    allow p.c = p.c + dc cost 2;
  }
}
"#;
        let map = r#"
archmap R1M1 using R1S1 {
  origin o1 specification via human_adopted note "seed";
  snapshot v0 by o1 { subject p1: P { a = 0; b = 0; c = 0; } }
}
"#;
        ws.setup_ws(schema, law, map)?;
        let pareto2d = cli(
            &ws,
            &["solve", "--change", "R1L1.ch", "--optimize", "scope,cost"],
        );
        assert_eq!(pareto2d.exit_code, 0, "pareto2d={}", pareto2d.stdout);
        assert!(
            pareto2d.stdout.contains("\"scope_size\":1")
                && pareto2d.stdout.contains("\"scope_cost\":\"3\""),
            "R1 Major 1: --optimize scope,cost must keep both (size=1,cost=10) and (size=2,cost=3): {}",
            pareto2d.stdout
        );

        // R1 Major 2: branching DAG with cross-branch `after` (p2->p3 after s1) must NOT accept [s2, s3]
        let ws2 = TempWs::new("r1_m2_cross_branch_after")?;
        let sch2 = "schema R1S2 version 1 {\n  entity N \"n\" { x: Z \"x\"; }\n}\n";
        let law2 = r#"
law R1L2 using R1S2 {
  migration m_cross(n: N) {
    phase p0;
    phase p1;
    phase p2;
    phase p3;
    step s1 from p0 to p1 changes [n.x] cost 1;
    step s2 from p0 to p2 changes [n.x] cost 1;
    step s3 from p2 to p3 changes [n.x] cost 1 after s1;
  }
}
"#;
        let map2 = "archmap R1M2 using R1S2 {\n  origin o1 specification via human_adopted note \"seed\";\n  snapshot v0 by o1 { subject n1: N { x = 0; } }\n}\n";
        ws2.setup_ws(sch2, law2, map2)?;
        let mig = cli(
            &ws2,
            &["compose", "--migrate", "R1L2.m_cross", "--max-steps", "2"],
        );
        assert_ne!(
            mig.exit_code, 0,
            "R1 Major 2: cross-branch after (s3 after s1 with only 2 steps) must NOT be Established: {}",
            mig.stdout
        );

        // R2 Major 1: 2-var Z equality (kernel_dim=1) across 2 interpretation branches under --goal repair must fail-closed (exit 2)
        let ws3 = TempWs::new("r2_m1_linear_freedom_goal_repair")?;
        let sch3 = "schema R2S1 version 1 {\n  entity Cfg \"c\" { a: Z \"a\"; b: Z \"b\"; }\n}\n";
        let law3 = r#"
law R2L1 using R2S1 {
  invariant required sum10(c: Cfg) { c.a + c.b == 10 }
  change fix_ab(c: Cfg, da: Z, db: Z) {
    allow c.a = c.a + da;
    allow c.b = c.b + db;
  }
}
"#;
        let map3 = r#"
archmap R2M1 using R2S1 {
  origin o1 specification via human_adopted note "seed";
  origin p1 proposed via llm_candidate note "hyp";
  snapshot v0 by o1 { subject c1: Cfg { a = 0; b = 0; } }
  interpretation hyp on v0 {
    branch b1 by p1 { c1.a = 1; c1.b = 0; }
    branch b2 by p1 { c1.a = 2; c1.b = 0; }
  }
}
"#;
        ws3.setup_ws(sch3, law3, map3)?;
        let gr_free = cli(
            &ws3,
            &[
                "plan-obs",
                "--interpretation",
                "hyp",
                "--goal",
                "repair",
                "--change",
                "R2L1.fix_ab",
            ],
        );
        assert_eq!(
            gr_free.exit_code, 2,
            "R2 Major 1: free-parameter multi-branch Z --goal repair must fail-closed (exit 2): {}",
            gr_free.stdout
        );

        // R2 Major 2: same-type 2 subjects (p1, p2) under Q inequality --optimize & --from pareto#0 must honor per-subject freeze_slots
        let ws4 = TempWs::new("r2_m2_same_type_two_subjects_freeze")?;
        let sch4 = "schema R2S2 version 1 {\n  entity Box \"b\" { x: Q \"x\"; }\n}\n";
        let law4 = r#"
law R2L2 using R2S2 {
  invariant required pos(b: Box) { b.x >= 5 }
  change fix_x(b: Box, dx: Q) {
    allow b.x = b.x + dx cost 1;
  }
}
"#;
        let map4 = r#"
archmap R2M2 using R2S2 {
  origin o1 specification via human_adopted note "seed";
  snapshot v0 by o1 {
    subject b1: Box { x = 0; }
    subject b2: Box { x = 10; }
  }
}
"#;
        ws4.setup_ws(sch4, law4, map4)?;
        let opt2 = parse_env(&cli(
            &ws4,
            &["solve", "--change", "R2L2.fix_x", "--optimize", "scope"],
        ))?;
        assert_eq!(opt2.exit_code, 0, "opt2={opt2:?}");
        let h_opt2 = opt2.handle.expect("opt2 handle");
        // Optimal scope must be ONLY b1.x (size=1), NOT touching b2.x
        let synth2 = cli(&ws4, &["solve", "--from", &format!("{h_opt2}#0")]);
        assert_eq!(synth2.exit_code, 0, "synth2={}", synth2.stdout);
        assert!(
            synth2.stdout.contains("\"subject\":\"b1\"")
                && !synth2.stdout.contains("\"subject\":\"b2\""),
            "R2 Major 2: --from pareto#0 must freeze b2.x and only mutate b1.x: {}",
            synth2.stdout
        );
    }

    Ok(())
}
