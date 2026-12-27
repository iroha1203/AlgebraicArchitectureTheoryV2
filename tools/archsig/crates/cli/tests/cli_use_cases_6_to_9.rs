//! `validation.md §1` ユースケース 6〜9 実 CLI ワークフロー E2E テスト。

use crate::common;

use archsig_ir::{NextAction, UndeterminedCode, Verdict};
use common::{TRes, TempWs, cli, parse_env};
use std::fs;

#[test]
fn uc6_compose_assemble_merge_visibility_and_migrate() -> TRes {
    let ws = TempWs::new("uc6")?;
    let schema = r#"
schema Org version 1 {
  entity Order "order" {
    id: Z "id";
    amt: Q "amt";
  }
  entity Inv "inv" {
    oid: Z "oid";
    total: Q "total";
    shadow: Q "shadow";
  }
}
"#;
    let law = r#"
law R using Org {
  expose pub_api(i: Inv) {
    reads i.total;
    optional_reads i.shadow cost 1;
  }
  invariant required pos_total(i: Inv) { i.total == 5 }
  change adj(i: Inv, dt: Q, ds: Q) {
    allow i.total = i.total + dt;
    allow i.shadow = i.shadow + ds;
  }
  correspondence link_map(o: Order -> i: Inv) {
    map o.id -> i.oid;
    map o.amt -> i.total;
  }
  migration rollout(i: Inv) {
    phase p0 resource 1;
    phase p1 resource 1;
    step bump from p0 to p1 changes [i.total] cost 1 width 1;
  }
}
"#;
    let map = r#"
archmap M using Org {
  origin o0 observed via static_analysis @ "src/main.rs:1";
  snapshot v_ord by o0 {
    subject o1: Order { id = 1; amt = 5; }
  }
  snapshot v_inv by o0 {
    subject i1: Inv { oid = 1; total = 5; shadow = 5; }
  }
}
"#;
    ws.setup_ws(schema, law, map)?;

    // 6a. compose --assemble
    let asm = cli(
        &ws,
        &[
            "compose",
            "--assemble",
            "--correspondence",
            "R.link_map",
            "--snapshots",
            "v_ord,v_inv",
            "--join",
            "o1.id==i1.oid",
        ],
    );
    let e_asm = parse_env(&asm)?;
    assert_eq!(e_asm.verdict, Verdict::Established, "asm={}", asm.stdout);

    // 6c. compose --visibility
    let vis = cli(
        &ws,
        &[
            "compose",
            "--visibility",
            "--expose",
            "R.pub_api",
            "--change",
            "R.adj",
            "--snapshots",
            "v_inv",
        ],
    );
    let e_vis = parse_env(&vis)?;
    assert_eq!(e_vis.verdict, Verdict::Established, "e_vis={e_vis:?}");

    // 6d. compose --migrate
    let mig = cli(
        &ws,
        &[
            "compose",
            "--migrate",
            "R.rollout",
            "--correspondence",
            "R.link_map",
            "--max-steps",
            "2",
            "--snapshots",
            "v_inv",
        ],
    );
    let e_mig = parse_env(&mig)?;
    assert_eq!(e_mig.verdict, Verdict::Established, "e_mig={e_mig:?}");

    // 6b. compose --merge
    let slv_schema = r#"
schema S version 1 {
  entity pair "p" {
    a: Q "a";
    b: Q "b";
  }
}
"#;
    let slv_law = r#"
law M using S {
  invariant required sum_ok(p: pair) { p.a + p.b >= 10 }
  change ca(p: pair, da: Q) { allow p.a = p.a + da; }
  change cb(p: pair, db: Q) { allow p.b = p.b + db; }
}
"#;
    let ws2 = TempWs::new("uc6_merge")?;
    let slv_schema_u = slv_schema.replace("entity pair", "entity Pair");
    let slv_law_u = slv_law.replace("p: pair", "p: Pair");
    let slv_map = r#"
archmap MM using S {
  origin o0 observed via static_analysis @ "src/main.rs:1";
  snapshot v0 by o0 {
    subject p1: Pair { a = 2; b = 2; }
  }
}
"#;
    ws2.setup_ws(&slv_schema_u, &slv_law_u, slv_map)?;
    let sa = parse_env(&cli(
        &ws2,
        &["solve", "--change", "M.ca", "--snapshot", "v0"],
    ))?;
    let sb = parse_env(&cli(
        &ws2,
        &["solve", "--change", "M.cb", "--snapshot", "v0"],
    ))?;
    let ha = format!("{}#0", sa.handle.as_deref().ok_or("missing ha")?);
    let hb = format!("{}#0", sb.handle.as_deref().ok_or("missing hb")?);
    let mrg = parse_env(&cli(&ws2, &["compose", "--merge", &ha, &hb]))?;
    assert_eq!(mrg.verdict, Verdict::Established);
    Ok(())
}

#[test]
fn uc7_multilang_invariance_and_triage_aliases() -> TRes {
    let schema = r#"
schema S version 1 {
  entity Svc "svc" {
    token_ok: Bool "tok";
    role_ok: Bool "role";
  }
  entity UserRef "uref" {
    uid: Z "uid";
  }
  entity BillingRef "bref" {
    uid: Z "uid";
  }
}
"#;
    let law = r#"
law SvcRules using S {
  expose pub(s: Svc) { reads s.token_ok, s.role_ok; }
  invariant required authed(s: Svc) { s.token_ok and s.role_ok }
  correspondence cross_map(u: UserRef -> b: BillingRef) {
    map u.uid -> b.uid;
  }
}
"#;

    let run_with_anchor = |tag: &str, src_rel: &str| -> TRes<archsig_ir::Verdict> {
        let ws = TempWs::new(tag)?;
        ws.write(src_rel, "package p\n")?;
        let map = format!(
            r#"
archmap M using S {{
  origin o0 observed via static_analysis @ "{src_rel}:1";
  origin o_llm proposed via llm_candidate note "alias";
  snapshot v1 by o0 {{
    subject s1: Svc {{ token_ok = true; role_ok = true; }}
    subject u1: UserRef {{ uid = 1; }}
    subject b1: BillingRef {{ uid = 2; }}
    candidate alias u1 == b1 by o_llm;
  }}
}}
"#
        );
        ws.setup_ws(schema, law, &map)?;
        let v = parse_env(&cli(&ws, &["verify", "--snapshot", "v1"]))?;
        let tr = parse_env(&cli(
            &ws,
            &[
                "triage",
                "--aliases",
                "--correspondence",
                "SvcRules.cross_map",
                "--expose",
                "SvcRules.pub",
                "--snapshot",
                "v1",
            ],
        ))?;
        assert_eq!(tr.verdict, Verdict::Refuted, "tr={tr:?}");
        Ok(v.verdict)
    };

    let v_go = run_with_anchor("uc7_go", "svc/auth.go")?;
    let v_ts = run_with_anchor("uc7_ts", "svc/auth.ts")?;
    let v_rs = run_with_anchor("uc7_rs", "svc/auth.rs")?;
    assert_eq!(v_go, Verdict::Established);
    assert_eq!(v_go, v_ts);
    assert_eq!(v_ts, v_rs);
    Ok(())
}

#[test]
fn uc8_tla_export_ingest_and_bounded_proof_scope() -> TRes {
    let ws = TempWs::new("uc8_cli")?;
    let schema = r#"
schema S version 1 {
  entity Acct "acct" {
    bal: Z "balance";
    open: Bool "open";
  }
  entity TlcCheckRecord "tlc rec" {
    states_generated: Z "sg";
    distinct_states: Z "ds";
    depth: Z "d";
    counterexample_length: Z "cl";
    deadlock_found: Bool "df";
    type_ok_violated: Bool "tov";
    bounded_variable_count: Z "bvc";
  }
}
"#;
    let law = r#"
law SafeRules using S {
  invariant required safe_cap(a: Acct) { a.bal <= 10 }
  operation inc(a: Acct, d: Z) when a.open and d >= 1 {
    a.bal' = a.bal + d;
  }
}
law Meta using S {
  invariant required candidate_survives_bounded_check(r: TlcCheckRecord) {
    r.counterexample_length == 0 and not r.deadlock_found and not r.type_ok_violated
  }
  invariant required unbounded_domain_exhausted(r: TlcCheckRecord) {
    not r.type_ok_violated and r.bounded_variable_count == 0
  }
}
"#;
    let map = r#"
archmap M using S {
  origin o0 observed via static_analysis @ "src/main.rs:1";
  snapshot v0 by o0 {
    subject s_a: Acct { bal = 5; open = true; }
  }
}
"#;
    ws.setup_ws(schema, law, map)?;

    // 8a. guarded op verify --all-words -> guarded_operation_requires_model_check + run_tla
    let e_ver = parse_env(&cli(
        &ws,
        &[
            "verify",
            "--snapshot",
            "v0",
            "--target",
            "SafeRules.safe_cap",
            "--all-words",
            "--entity",
            "S.Acct",
        ],
    ))?;
    assert_eq!(e_ver.verdict, Verdict::Undetermined);
    assert_eq!(e_ver.exit_code, 2);
    assert!(
        e_ver
            .findings
            .iter()
            .any(|f| { f.code == UndeterminedCode::GuardedOperationRequiresModelCheck.as_str() })
    );
    assert!(
        e_ver
            .next_actions
            .iter()
            .any(|a| matches!(a, NextAction::RunTla { .. }))
    );

    // 8b. tla export -> tla ingest (counterexample + 7 primitive metrics) -> verify refuted
    let e_exp = parse_env(&cli(
        &ws,
        &[
            "tla",
            "export",
            "--law-module",
            "SafeRules",
            "--snapshot",
            "v0",
            "--bound",
            "bal=0..12",
            "--param",
            "inc.d=1..4",
            "--out",
            "tla_out",
            "--overwrite",
        ],
    ))?;
    assert_eq!(e_exp.verdict, Verdict::Established);
    assert!(ws.root.join("tla_out/tla-mapping.json").exists());

    let ce_log = r#"TLC2 Version 2.18 of Day Month 20??
Parsing file /tmp/SafeRules_v0.tla
Error: Invariant Inv_safe_cap is violated.
Error: The behavior up to this point is:
State 1: <Initial predicate>
/\ bal = 5
/\ open = TRUE

State 2: <Action_inc line 20, col 1 to line 23, col 30 of module SafeRules_v0>
/\ bal = 11
/\ open = TRUE

18 states generated, 10 distinct states found, 0 states left on queue.
The depth of the complete state graph search is 2.
Finished in 00s at (2026-12-27 00:00:00)
"#;
    ws.write("tla_out/tlc_ce.log", ce_log)?;
    let e_ing = parse_env(&cli(
        &ws,
        &[
            "tla",
            "ingest",
            "--mapping",
            "tla_out/tla-mapping.json",
            "--tlc-log",
            "tla_out/tlc_ce.log",
            "--map",
            "maps/m.archmap",
            "--snapshot",
            "tla_ce",
            "--record-entity",
            "S.TlcCheckRecord",
        ],
    ))?;
    assert_eq!(e_ing.verdict, Verdict::Refuted);
    let e_re = parse_env(&cli(
        &ws,
        &[
            "verify",
            "--snapshot",
            "tla_ce",
            "--target",
            "SafeRules.safe_cap",
        ],
    ))?;
    assert_eq!(e_re.verdict, Verdict::Refuted);
    assert_eq!(e_re.exit_code, 1);

    // 8c. bounded pass -> proof_scope.bounded = true
    let pass_log = "TLC2 Version 2.18\nParsing file /tmp/SafeRules_v0.tla\nModel checking completed. No error has been found.\n12 states generated, 8 distinct states found, 0 states left on queue.\nThe depth of the complete state graph search is 2.\nFinished in 00s at (2026-12-27 00:00:00)\n";
    ws.write("tla_out/tlc_pass.log", pass_log)?;
    let e_pass = parse_env(&cli(
        &ws,
        &[
            "tla",
            "ingest",
            "--mapping",
            "tla_out/tla-mapping.json",
            "--tlc-log",
            "tla_out/tlc_pass.log",
            "--map",
            "maps/m.archmap",
            "--snapshot",
            "tla_pass",
        ],
    ))?;
    assert_eq!(e_pass.verdict, Verdict::Established);
    assert!(e_pass.proof_scope.as_ref().is_some_and(|p| p.bounded));
    Ok(())
}

#[test]
fn uc9_plan_obs_interpretation_trace_and_z_integer_obstruction() -> TRes {
    let ws = TempWs::new("uc9")?;
    // 9a. plan-obs --interpretation --adaptive (Z 型有界解釈 + 最小追加観測計画)
    let ws_int = TempWs::new("uc9_int")?;
    let int_schema = r#"
schema IntS version 1 {
  entity Cfg "cfg" {
    base_rate: Z "base_rate";
    secret_tax: Z "secret_tax";
    mode_flag: Z "mode_flag";
  }
}
"#;
    let int_law = r#"
law IntR using IntS {
  view inspect_tax(c: Cfg): Z observe_cost 2 = c.secret_tax;
  view inspect_mode(c: Cfg): Z observe_cost 5 = c.mode_flag;
  invariant required tax_bounded(c: Cfg) {
    c.base_rate + c.secret_tax <= 15
  }
}
"#;
    let int_map = r#"
archmap IntM using IntS {
  origin o0 observed via static_analysis @ "src/main.rs:1";
  origin p0 proposed via llm_candidate note "cand";
  snapshot s1 by o0 {
    subject c1: Cfg { base_rate = 10; }
  }
  interpretation legacy_interp on s1 {
    branch b_low by p0 {
      c1.base_rate = 10;
      c1.secret_tax = 3;
      c1.mode_flag = 1;
    }
    branch b_high by p0 {
      c1.base_rate = 10;
      c1.secret_tax = 9;
      c1.mode_flag = 2;
    }
  }
}
"#;
    ws_int.setup_ws(int_schema, int_law, int_map)?;
    let e_int = parse_env(&cli(
        &ws_int,
        &[
            "plan-obs",
            "--interpretation",
            "legacy_interp",
            "--target",
            "IntR.tax_bounded",
            "--adaptive",
        ],
    ))?;
    assert_eq!(e_int.verdict, Verdict::Refuted, "e_int={e_int:?}");
    assert!(
        e_int
            .candidates
            .iter()
            .any(|c| c.kind == "minimal_observation_set"),
        "e_int={e_int:?}"
    );

    let schema = r#"
schema S version 1 {
  entity State "state" {
    a: Q "a";
    b: Q "b";
  }
}
"#;
    let law = r#"
law R using S {
  invariant required safe(s: State) { s.a + s.b == 2 }
  change fix_s(s: State, da: Q) { allow s.a = s.a + da; }
  operation step_a(s: State) { s.a' = s.a + 1; }
}
"#;
    let map = r#"
archmap M using S {
  origin o0 observed via static_analysis @ "src/main.rs:1";
  origin o_spec specification via human_adopted note "legacy";
  snapshot v0 by o0 {
    subject s1: State { a = 0; b = 2; }
  }
  trace legacy_fsm on State observing Q by o_spec {
    [] => 0;
    [step_a] => 1;
    [step_a, step_a] => 2;
    [step_a, step_a, step_a] => 3;
  }
}
"#;
    ws.setup_ws(schema, law, map)?;

    // 9b. plan-obs --from-trace --max-state-dim 2 --check-minimality
    let e_tr = parse_env(&cli(
        &ws,
        &[
            "plan-obs",
            "--from-trace",
            "legacy_fsm",
            "--max-state-dim",
            "2",
            "--check-minimality",
        ],
    ))?;
    assert_eq!(e_tr.verdict, Verdict::Established, "e_tr={e_tr:?}");

    // 9c. Z 型 solve で有理可解・整数不可解 (`2*z == 1`) -> refuted + 素数冪障害
    let ws_z = TempWs::new("uc9_z")?;
    let schema_z = "schema ZS version 1 {\n  entity Cell \"cell\" { z: Z \"z\"; }\n}\n";
    let law_z = "law ZR using ZS {\n  invariant required odd_z(c: Cell) { 2 * c.z == 1 }\n  change fix_z(c: Cell, dz: Z) { allow c.z = c.z + dz; }\n}\n";
    let map_z = "archmap ZM using ZS {\n  origin o0 observed via static_analysis @ \"src/main.rs:1\";\n  snapshot v0 by o0 { subject c1: Cell { z = 0; } }\n}\n";
    ws_z.setup_ws(schema_z, law_z, map_z)?;
    let e_z = parse_env(&cli(
        &ws_z,
        &[
            "solve",
            "--change",
            "ZR.fix_z",
            "--target",
            "ZR.odd_z",
            "--snapshot",
            "v0",
        ],
    ))?;
    assert_eq!(e_z.verdict, Verdict::Refuted, "e_z={e_z:?}");
    assert_eq!(e_z.exit_code, 1);
    let _ = fs::metadata(ws.root.join("archsig.workspace"))?;
    Ok(())
}
