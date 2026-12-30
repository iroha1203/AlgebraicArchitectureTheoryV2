//! `compose`（`--merge`・`--assemble`・`--internal-replace`・`--visibility`）および型・スコープ隔離領域 E2E テスト。

use crate::common::evidence::extract_str_set;
use crate::common::{TRes, TempWs, cli, parse_env};
use archsig_ir::{
    NextAction, ProofScopeKind, Severity, Verdict, WireJson, WireJsonExt, parse_wire_json,
};
use std::collections::BTreeSet;
use std::fs;

/// AC1(1): Issue #7119 (`Q` 型フィールドにおける `0` vs `0/1`・`1` vs `1/1` 正規化、および異環暗黙変換禁止)。
#[test]
fn ac1_1_issue7119_q_literal_zero_and_one_equivalence() -> TRes {
    let ws = TempWs::new("ac1_7119")?;
    let schema = r#"
schema Slots version 1 {
  entity Pair "pair" { a: Q "first"; b: Q "second"; x: Q "internal"; y: Q "internal"; }
}
"#;
    let law = r#"
law Charge using Slots {
  expose left(s: Pair) { reads s.a, s.x; }
  expose right(s: Pair) { reads s.b, s.y; }
  invariant required adjust(s: Pair) {
    s.x == s.a and s.x == 1 and s.y == s.b and s.y == 0
  }
  change repair(s: Pair, a: Q, b: Q, x: Q, y: Q) {
    allow s.a = a cost 1;
    allow s.b = b cost 1;
    allow s.x = x cost 0;
    allow s.y = y cost 0;
  }
}
"#;
    ws.write("q.atoms", schema)?;
    ws.write("q.law", law)?;

    // 1. b = 0 vs b = 0/1: 両方とも changed_scope == {pair.a, pair.x}, cost/scope_cost/total_cost == 1
    let mut results_zero = Vec::new();
    for (tag, b_lit) in [("int0", "0"), ("rat0", "0/1")] {
        let map_name = format!("{tag}.archmap");
        ws.write(
            &map_name,
            &format!(
                r#"
archmap Start using Slots {{
  origin spec specification via static_analysis note "fixture";
  snapshot init by spec {{
    subject pair: Pair {{ a = 0/1; b = {b_lit}; x = 0/1; y = 0/1; }}
  }}
}}
"#
            ),
        )?;
        let out = cli(
            &ws,
            &[
                "solve",
                "--schema",
                "q.atoms",
                "--law",
                "q.law",
                "--map",
                &map_name,
                "--snapshot",
                "init",
                "--change",
                "repair",
                "--optimize",
                "scope",
                "--no-cache",
                "--full-evidence",
            ],
        );
        assert_eq!(out.exit_code, 0, "tag={tag} stderr={}", out.stderr);
        let env = parse_env(&out)?;
        assert_eq!(env.verdict, Verdict::Established);
        assert!(env.proof_scope.as_ref().unwrap().reevaluation_verified);
        assert_eq!(env.candidates.len(), 1, "candidates={:?}", env.candidates);
        let cand = &env.candidates[0];
        assert_eq!(cand.cost.as_deref(), Some("1"), "tag={tag} cand={cand:?}");
        let p = cand.payload.as_obj("cand.payload")?;
        assert_eq!(
            extract_str_set(&p["changed_scope"]),
            BTreeSet::from(["pair.a".to_owned(), "pair.x".to_owned()]),
            "tag={tag} payload={p:?}"
        );
        assert_eq!(p["scope_cost"], WireJson::Str("1".to_owned()));
        assert_eq!(p["total_cost"], WireJson::Str("1".to_owned()));
        assert_eq!(
            extract_str_set(&p["edges"]),
            BTreeSet::from(["pair.a".to_owned()])
        );
        let ev_rel = env.evidence_ref.as_deref().expect("evidence_ref");
        let ev_json = parse_wire_json(&fs::read(ws.root.join(ev_rel))?)?;
        let certs = ev_json.as_obj("ev")?["certificates"].as_obj("certs")?;
        let ariadne = certs["ariadne"].as_obj("ariadne")?;
        assert_eq!(
            ariadne["minimal_scopes"],
            WireJson::Arr(vec![WireJson::Arr(vec![WireJson::Str(
                "pair.a".to_owned()
            )])])
        );
        results_zero.push(p["param_assignments"].clone());
    }
    assert_eq!(results_zero[0], results_zero[1]);

    // 2. b = 1 vs b = 1/1: どちらも pair.b を変更集合に含み費用 2 で一致
    for (tag, b_lit) in [("int1", "1"), ("rat1", "1/1")] {
        let map_name = format!("{tag}.archmap");
        ws.write(
            &map_name,
            &format!(
                r#"
archmap Start using Slots {{
  origin spec specification via static_analysis note "fixture";
  snapshot init by spec {{
    subject pair: Pair {{ a = 0/1; b = {b_lit}; x = 0/1; y = 0/1; }}
  }}
}}
"#
            ),
        )?;
        let out = cli(
            &ws,
            &[
                "solve",
                "--schema",
                "q.atoms",
                "--law",
                "q.law",
                "--map",
                &map_name,
                "--snapshot",
                "init",
                "--change",
                "repair",
                "--optimize",
                "scope",
                "--no-cache",
            ],
        );
        assert_eq!(out.exit_code, 0, "tag={tag} stderr={}", out.stderr);
        let env = parse_env(&out)?;
        assert_eq!(env.verdict, Verdict::Established);
        let cand = &env.candidates[0];
        assert_eq!(cand.cost.as_deref(), Some("2"), "tag={tag} cand={cand:?}");
        let p = cand.payload.as_obj("cand.payload")?;
        assert!(
            extract_str_set(&p["changed_scope"]).contains("pair.b"),
            "tag={tag} changed_scope={:?}",
            p["changed_scope"]
        );
        assert_eq!(p["scope_cost"], WireJson::Str("2".to_owned()));
        assert_eq!(p["total_cost"], WireJson::Str("2".to_owned()));
    }

    // 3. 異係数環変数間の暗黙変換は引き続き禁止（Z 変数 + Q 変数の型エラー）
    let ws_bad = TempWs::new("ac1_cross_ring")?;
    ws_bad.write(
        "s.atoms",
        r#"
schema Cross version 1 {
  entity Mix "m" { zi: Z "z"; qi: Q "q"; }
}
"#,
    )?;
    ws_bad.write(
        "l.law",
        r#"
law Bad using Cross {
  invariant required bad_add(m: Mix) { m.zi == m.qi }
}
"#,
    )?;
    ws_bad.write(
        "m.archmap",
        r#"
archmap M using Cross {
  origin o specification via static_analysis note "fixture";
  snapshot s0 by o { subject x: Mix { zi = 1; qi = 1; } }
}
"#,
    )?;
    let bad_out = cli(
        &ws_bad,
        &[
            "verify",
            "--schema",
            "s.atoms",
            "--law",
            "l.law",
            "--map",
            "m.archmap",
        ],
    );
    assert_eq!(
        bad_out.exit_code, 65,
        "cross-ring comparison must fail typecheck"
    );
    Ok(())
}

/// AC1(2): 初期化済み enum フィールドが未観測誤報告されず、有限 enum `solve --optimize scope,cost` が最適解を返すこと。
#[test]
fn ac1_2_enum_optimize_scope_cost_and_no_false_unobserved() -> TRes {
    let ws = TempWs::new("ac1_enum_opt")?;
    let schema = r#"
schema Svc version 1 {
  data Mode "mode" {
    Off "off";
    Safe "safe";
    Strict "strict";
  }
  entity Gate "gate" {
    primary: Mode "primary";
    backup: Mode "backup";
  }
}
"#;
    let law = r#"
law Policy using Svc {
  invariant required at_least_safe(g: Gate) {
    g.primary == Mode.Strict or (g.primary == Mode.Safe and g.backup == Mode.Safe)
  }
  change tune(g: Gate) {
    allow g.primary = Mode.Safe cost 1;
    allow g.primary = Mode.Strict cost 5;
    allow g.backup = Mode.Safe cost 1;
  }
}
"#;
    let map = r#"
archmap M using Svc {
  origin o specification via static_analysis note "fixture";
  snapshot s0 by o {
    subject g1: Gate { primary = Mode.Off; backup = Mode.Off; }
  }
}
"#;
    ws.setup_ws(schema, law, map)?;

    // Pareto: (scope=1, cost=5) [primary=Strict] と (scope=2, cost=2) [primary=Safe, backup=Safe]
    let out = cli(
        &ws,
        &[
            "solve",
            "--snapshot",
            "s0",
            "--change",
            "Policy.tune",
            "--optimize",
            "scope,cost",
            "--no-cache",
        ],
    );
    assert_eq!(
        out.exit_code, 0,
        "stderr={} stdout={}",
        out.stderr, out.stdout
    );
    let env = parse_env(&out)?;
    assert_eq!(env.verdict, Verdict::Established);
    assert!(env.proof_scope.as_ref().unwrap().reevaluation_verified);
    assert!(
        !env.findings
            .iter()
            .any(|f| f.code == "unobserved_dependency"),
        "initialized enum must not be reported as unobserved: {:?}",
        env.findings
    );
    assert_eq!(
        env.candidates.len(),
        2,
        "expected 2 Pareto candidates: {:?}",
        env.candidates
    );
    let pairs: BTreeSet<(usize, String)> = env
        .candidates
        .iter()
        .map(|c| {
            let p = c.payload.as_obj("p").unwrap();
            let scope_len = match &p["changed_scope"] {
                WireJson::Arr(a) => a.len(),
                other => panic!("expected array, got {other:?}"),
            };
            (scope_len, p["total_cost"].as_str("tc").unwrap().to_owned())
        })
        .collect();
    assert_eq!(
        pairs,
        BTreeSet::from([(1, "5".to_owned()), (2, "2".to_owned())])
    );

    // scope 単独最適化は極小範囲 {g1.primary} (1 スロット, cost=5) を返す
    let out_scope = cli(
        &ws,
        &[
            "solve",
            "--snapshot",
            "s0",
            "--change",
            "Policy.tune",
            "--optimize",
            "scope",
            "--no-cache",
        ],
    );
    let env_scope = parse_env(&out_scope)?;
    assert_eq!(env_scope.verdict, Verdict::Established);
    assert_eq!(env_scope.candidates.len(), 1);
    assert_eq!(
        extract_str_set(&env_scope.candidates[0].payload.as_obj("p")?["changed_scope"]),
        BTreeSet::from(["g1.primary".to_owned()])
    );
    Ok(())
}

/// AC1(3): スコープ汚染 3 件（compose --visibility / solve & interp 異環隔離 / interp --change 分岐後未観測検査）。
#[test]
fn ac1_3_scope_isolation_visibility_solve_and_interp_change() -> TRes {
    // (a) compose --visibility: スコープ外 Bool/enum フィールドが数値専用判定を汚染しない
    let ws = TempWs::new("ac1_scope")?;
    let schema = r#"
schema MixedWs version 1 {
  data FlagKind "fk" { On "on"; Off "off"; }
  entity QBox "qb" {
    x: Q "x";
    y: Q "y";
    unrelated_bool: Bool "ub";
    unrelated_enum: FlagKind "ue";
  }
  entity ZOther "zo" {
    cnt: Z "cnt";
  }
}
"#;
    let law = r#"
law ScopeLaw using MixedWs {
  expose pub_xy(b: QBox) { reads b.x, b.y; }
  invariant required q_sum(b: QBox) { b.x + b.y == 10 }
  invariant required z_pos(z: ZOther) { z.cnt == 1 }
  change fix_q(b: QBox, dx: Q) {
    allow b.x = b.x + dx cost 1;
  }
}
"#;
    let map = r#"
archmap ScopeMap using MixedWs {
  origin o specification via static_analysis note "fixture";
  origin p proposed via llm_candidate note "branch";
  snapshot s0 by o {
    subject b1: QBox { x = 2; y = 3; unrelated_bool = true; unrelated_enum = FlagKind.On; }
    subject z1: ZOther { cnt = 1; }
  }
  snapshot s_miss by o {
    subject b1: QBox { x = 2; unrelated_bool = true; unrelated_enum = FlagKind.On; }
    subject z1: ZOther { cnt = 1; }
  }
  interpretation y_branches on s_miss {
    branch br_low by p { b1.y = 3; }
    branch br_high by p { b1.y = 4; }
  }
}
"#;
    ws.setup_ws(schema, law, map)?;

    // (a) compose --visibility on pub_xy (only x, y in scope; unrelated_bool/unrelated_enum and unrelated ZOther out of scope)
    let vis_out = cli(
        &ws,
        &[
            "compose",
            "--visibility",
            "--expose",
            "ScopeLaw.pub_xy",
            "--change",
            "ScopeLaw.fix_q",
            "--snapshot",
            "s0",
            "--no-cache",
        ],
    );
    let vis_env = parse_env(&vis_out)?;
    assert!(
        matches!(vis_env.verdict, Verdict::Established | Verdict::Refuted),
        "out-of-scope Bool/enum/ZOther must not cause Invalid or Undetermined in compose --visibility: {vis_env:?}"
    );
    assert!(vis_out.exit_code == 0 || vis_out.exit_code == 1);

    // (b) solve on fix_q (QBox) without explicit --target must NOT fail with Z/Q UnsupportedCoeffRing from ZOther
    let solve_out = cli(
        &ws,
        &[
            "solve",
            "--snapshot",
            "s0",
            "--change",
            "ScopeLaw.fix_q",
            "--no-cache",
        ],
    );
    assert_eq!(solve_out.exit_code, 0, "stdout={}", solve_out.stdout);
    let solve_env = parse_env(&solve_out)?;
    assert_eq!(solve_env.verdict, Verdict::Established);

    // (c) plan-obs --interpretation y_branches --change fix_q:
    //     base snapshot s_miss omits b1.y, but BOTH branches assign b1.y, AND unrelated ZOther has cnt: Z!
    let interp_out = cli(
        &ws,
        &[
            "plan-obs",
            "--interpretation",
            "y_branches",
            "--change",
            "ScopeLaw.fix_q",
            "--no-cache",
        ],
    );
    let interp_env = parse_env(&interp_out)?;
    assert!(
        !interp_env
            .findings
            .iter()
            .any(|f| f.code == "unsupported_coeff_ring" || f.code == "unobserved_dependency"),
        "expected neither Z/Q pollution nor pre-branch unobserved_dependency, got: {interp_env:?}"
    );
    assert!(
        matches!(interp_env.verdict, Verdict::Established | Verdict::Refuted),
        "interp_env={interp_env:?}"
    );
    Ok(())
}

/// AC2(1)-(5): `compose --merge` (3 方向衝突) / `compose --assemble --join` / `compose --internal-replace` 反証 / `diff` 継承 `Ref<T>` / `status` 全宣言一覧。
#[test]
fn ac2_compose_diff_status_fixes() -> TRes {
    // (1) 3-way conflicting compose --merge H1 H2 H3 -> REFUTED (exit 1) with actual handle names
    let ws1 = TempWs::new("ac2_merge3")?;
    ws1.setup_ws(
        r#"
schema M3 version 1 {
  entity Cfg "cfg" { a: Q "a"; b: Q "b"; }
}
"#,
        r#"
law M3Law using M3 {
  invariant required ok(c: Cfg) { c.a - c.a == 0 }
  change p1(c: Cfg, d: Q) { allow c.a = c.a + d cost 1; goal c.a' == 1; }
  change p2(c: Cfg, d: Q) { allow c.a = c.a + d cost 1; goal c.a' == 2; }
  change p3(c: Cfg, d: Q) { allow c.b = c.b + d cost 1; goal c.b' == 3; }
}
"#,
        r#"
archmap M3Map using M3 {
  origin o specification via static_analysis note "fixture";
  snapshot s0 by o { subject c1: Cfg { a = 0; b = 0; } }
}
"#,
    )?;
    let h1 = parse_env(&cli(
        &ws1,
        &["solve", "--snapshot", "s0", "--change", "M3Law.p1"],
    ))?
    .handle
    .expect("h1");
    let h2 = parse_env(&cli(
        &ws1,
        &["solve", "--snapshot", "s0", "--change", "M3Law.p2"],
    ))?
    .handle
    .expect("h2");
    let h3 = parse_env(&cli(
        &ws1,
        &["solve", "--snapshot", "s0", "--change", "M3Law.p3"],
    ))?
    .handle
    .expect("h3");
    let m_out = cli(
        &ws1,
        &[
            "compose",
            "--merge",
            &h1,
            &h2,
            &h3,
            "--snapshot",
            "s0",
            "--no-cache",
        ],
    );
    assert_eq!(
        m_out.exit_code, 1,
        "conflicting 3-way merge must exit 1: {}",
        m_out.stdout
    );
    let m_env = parse_env(&m_out)?;
    assert_eq!(m_env.verdict, Verdict::Refuted);
    let conflict_f = m_env
        .findings
        .iter()
        .find(|f| f.code == "merge_slot_conflict")
        .expect("expected merge_slot_conflict finding");
    assert!(
        conflict_f.title.contains(&h1) && conflict_f.title.contains(&h2),
        "conflict finding should name conflicting handles: {}",
        conflict_f.title
    );

    // (2) compose --assemble --join EntityA.field==EntityB.field (short & qualified)
    let ws2 = TempWs::new("ac2_join")?;
    ws2.setup_ws(
        r#"
schema JoinSch version 1 {
  entity Order "o" { oid: Z "oid"; total: Z "total"; }
  entity Invoice "i" { oid: Z "oid"; billed: Z "billed"; }
}
"#,
        r#"
law JoinLaw using JoinSch {
  invariant required nonneg(o: Order) { o.total >= 0 }
}
"#,
        r#"
archmap JoinMap using JoinSch {
  origin o specification via static_analysis note "fixture";
  snapshot s_ord by o { subject o1: Order { oid = 42; total = 100; } }
  snapshot s_inv by o { subject i1: Invoice { oid = 42; billed = 100; } }
}
"#,
    )?;
    for join_spec in [
        "Order.oid==Invoice.oid",
        "JoinSch.Order.oid==JoinSch.Invoice.oid",
    ] {
        let j_out = cli(
            &ws2,
            &[
                "compose",
                "--assemble",
                "--snapshot",
                "s_ord",
                "--snapshot",
                "s_inv",
                "--join",
                join_spec,
                "--no-cache",
            ],
        );
        assert_eq!(j_out.exit_code, 0, "join={join_spec} out={}", j_out.stdout);
        let j_env = parse_env(&j_out)?;
        assert_eq!(j_env.verdict, Verdict::Established, "join={join_spec}");
    }

    // (3) compose --internal-replace REFUTED emits concrete blocking findings
    let ws3 = TempWs::new("ac2_intrep")?;
    ws3.write(
        "schemas/s.atoms",
        r#"
schema RepSch version 1 {
  entity Sys "sys" { x: Q "x"; y: Q "y"; h: Q "h"; }
}
"#,
    )?;
    ws3.write(
        "laws/before.law",
        r#"
law BeforeLaw using RepSch {
  expose iface(s: Sys) { reads s.x, s.y; }
  invariant required rel(s: Sys) { s.x + s.h == 0 and s.y - s.h == 0 }
}
"#,
    )?;
    ws3.write(
        "laws/after.law",
        r#"
law AfterLaw using RepSch {
  expose iface(s: Sys) { reads s.x, s.y; }
  invariant required rel(s: Sys) { s.x == 1 and s.y == 1 }
}
"#,
    )?;
    ws3.write(
        "maps/m.archmap",
        r#"
archmap RepMap using RepSch {
  origin o specification via static_analysis note "fixture";
  snapshot s0 by o { subject s1: Sys { x = 0; y = 0; h = 0; } }
}
"#,
    )?;
    ws3.write(
        "archsig.workspace",
        "workspace Ac2Intrep {\n  root \".\";\n  schemas [\"schemas/s.atoms\"];\n  laws [\"laws/before.law\", \"laws/after.law\"];\n  maps [\"maps/m.archmap\"];\n}\n",
    )?;
    let ir_out = cli(
        &ws3,
        &[
            "compose",
            "--internal-replace",
            "--before-law",
            "BeforeLaw",
            "--after-law",
            "AfterLaw",
            "--expose",
            "BeforeLaw.iface",
            "--snapshot",
            "s0",
            "--no-cache",
        ],
    );
    assert_eq!(ir_out.exit_code, 1, "stdout={}", ir_out.stdout);
    let ir_env = parse_env(&ir_out)?;
    assert_eq!(ir_env.verdict, Verdict::Refuted);
    assert!(
        ir_env
            .findings
            .iter()
            .any(|f| f.code == "internal_replace_refuted" && f.severity == Severity::Blocking),
        "expected concrete internal_replace_refuted finding, got: {:?}",
        ir_env.findings
    );

    // (4) diff v1 v2: inherited unchanged Ref<T> not reported as slot_changed; changed Ref<T> IS reported
    let ws4 = TempWs::new("ac2_diff_ref")?;
    ws4.setup_ws(
        r#"
schema RefSch version 1 {
  entity Target "t" { k: Z "k"; }
  entity Node "n" { kept_ref: Ref<Target> "kept"; moved_ref: Ref<Target> "moved"; }
}
"#,
        r#"
law RefLaw using RefSch {
  invariant required pos(t: Target) { t.k >= 0 }
}
"#,
        r#"
archmap RefMap using RefSch {
  origin o specification via static_analysis note "fixture";
  snapshot v1 by o {
    subject t1: Target { k = 1; }
    subject t2: Target { k = 2; }
    subject n1: Node { kept_ref = t1; moved_ref = t1; }
  }
  snapshot v2 extends v1 by o {
    update n1 { moved_ref = t2; }
  }
}
"#,
    )?;
    let diff_out = cli(&ws4, &["diff", "v1", "v2", "--no-cache"]);
    assert_eq!(diff_out.exit_code, 0, "diff stdout={}", diff_out.stdout);
    let diff_env = parse_env(&diff_out)?;
    let changed_fields: BTreeSet<String> = diff_env
        .findings
        .iter()
        .filter(|f| f.code == "slot_changed")
        .filter_map(|f| f.detail.as_obj("d").ok()?.get("field")?.as_str("f").ok())
        .map(str::to_owned)
        .collect();
    assert!(
        !changed_fields.contains("kept_ref"),
        "inherited unchanged Ref<T> must not be reported as slot_changed: {:?}",
        diff_env.findings
    );
    assert!(
        changed_fields.contains("moved_ref"),
        "genuinely changed Ref<T> must be reported as slot_changed: {:?}",
        diff_env.findings
    );

    // (5) status lists ALL declarations including unreferenced view/operation/change/correspondence/migration
    let ws5 = TempWs::new("ac2_status")?;
    ws5.setup_ws(
        r#"
schema StatSch version 1 {
  entity A "a" { x: Z "x"; }
  entity B "b" { y: Z "y"; }
}
"#,
        r#"
law StatLaw using StatSch {
  view lonely_view(a: A): Z = a.x + 1;
  expose lonely_exp(a: A) { reads a.x; }
  invariant required lonely_inv(a: A) { a.x >= 0 }
  operation lonely_op(a: A) { a.x' = a.x + 1; }
  change lonely_ch(a: A) { allow a.x = 1 cost 1; }
  correspondence lonely_corr(a: A -> b: B) { map a.x -> b.y; }
  migration lonely_mig(a: A) {
    max_concurrent_changes 1;
    phase p0 resource 1;
    phase p1 resource 1;
    step s01 from p0 to p1 changes [a.x] cost 1 width 1;
  }
}
"#,
        r#"
archmap StatMap using StatSch {
  origin o specification via static_analysis note "fixture";
  snapshot s0 by o { subject a1: A { x = 0; } subject b1: B { y = 0; } }
}
"#,
    )?;
    let st_out = cli(&ws5, &["status"]);
    assert_eq!(st_out.exit_code, 0, "stdout={}", st_out.stdout);
    let st_env = parse_env(&st_out)?;
    let decls = st_env.findings[0].detail.as_obj("st")?["declarations"].clone();
    let WireJson::Arr(ref decl_items) = decls else {
        panic!("expected declarations array");
    };
    let qnames: BTreeSet<String> = decl_items
        .iter()
        .filter_map(|d| d.as_obj("d").ok()?.get("qname")?.as_str("q").ok())
        .map(str::to_owned)
        .collect();
    for expected in [
        "StatLaw.lonely_view",
        "StatLaw.lonely_exp",
        "StatLaw.lonely_inv",
        "StatLaw.lonely_op",
        "StatLaw.lonely_ch",
        "StatLaw.lonely_corr",
        "StatLaw.lonely_mig",
    ] {
        assert!(
            qnames.contains(expected),
            "status missing unreferenced declaration `{expected}`; got {qnames:?}"
        );
    }
    Ok(())
}

/// AC3(1)-(5): `next_actions[]` 罠修正・`--workspace`/`--root` 伝播・`check-fibers` 証明スコープ・`--adaptive` 決定木描画。
#[test]
fn ac3_next_actions_and_plan_obs_reliability() -> TRes {
    // (1) lock --check with line_shifted-only suggests `archsig lock --relocate`
    let ws1 = TempWs::new("ac3_reloc")?;
    ws1.write("src/code.rs", "fn target() { let x = 1; }\n")?;
    ws1.setup_ws(
        "schema S version 1 { entity E \"e\" { x: Z \"x\"; } }\n",
        "law L using S { invariant required ok(e: E) { e.x >= 0 } }\n",
        "archmap M using S {\n  origin o observed via static_analysis @ \"src/code.rs:1-1\";\n  snapshot s0 by o { subject e1: E { x = 1; } }\n}\n",
    )?;
    assert_eq!(cli(&ws1, &["lock"]).exit_code, 0);
    // Insert leading comment lines so line shifts without content change
    ws1.write(
        "src/code.rs",
        "// shifted 1\n// shifted 2\nfn target() { let x = 1; }\n",
    )?;
    let lc_out = cli(&ws1, &["lock", "--check"]);
    assert_eq!(lc_out.exit_code, 1);
    let lc_env = parse_env(&lc_out)?;
    assert!(
        lc_env.next_actions.iter().any(|a| matches!(
            a,
            NextAction::RunCommand { command, .. } if command == "archsig lock --relocate"
        )),
        "expected `archsig lock --relocate` for line_shifted-only, got: {:?}",
        lc_env.next_actions
    );

    // (2) tla export RunTla executes `tla ingest` even when TLC exits non-zero
    let ws2 = TempWs::new("ac3_tla")?;
    ws2.setup_ws(
        "schema TlaS version 1 { entity Cnt \"c\" { x: Z \"x\"; } }\n",
        r#"
law TlaL using TlaS {
  invariant required cap(c: Cnt) { c.x <= 5 }
  operation inc(c: Cnt) when (c.x < 10) { c.x' = c.x + 1; }
}
"#,
        r#"
archmap TlaM using TlaS {
  origin o specification via static_analysis note "fixture";
  snapshot s0 by o { subject c1: Cnt { x = 0; } }
}
"#,
    )?;
    let te_out = cli(
        &ws2,
        &[
            "tla",
            "export",
            "--law-module",
            "TlaL",
            "--bound",
            "x=0..10",
            "--out",
            ".archsig/tla/run_ac3",
            "--create-parents",
        ],
    );
    assert_eq!(
        te_out.exit_code, 0,
        "stderr={} stdout={}",
        te_out.stderr, te_out.stdout
    );
    let te_env = parse_env(&te_out)?;
    let run_tla_cmd = te_env
        .next_actions
        .iter()
        .find_map(|a| match a {
            NextAction::RunTla { command, .. } => Some(command.as_str()),
            _ => None,
        })
        .expect("expected RunTla next action");
    assert!(
        run_tla_cmd.contains("|| true") && run_tla_cmd.contains("archsig tla ingest"),
        "RunTla must guard non-zero TLC exit before ingest: {run_tla_cmd}"
    );

    // (3) solve / verify tla export suggestion substitutes concrete law module (no `<MOD>`) AND propagates --workspace
    let ws_sub = TempWs::new("ac3_ws_prop")?;
    ws_sub.write(
        "sub/schemas/s.atoms",
        "schema S version 1 { entity Cnt \"c\" { x: Z \"x\"; } }\n",
    )?;
    ws_sub.write(
        "sub/laws/l.law",
        r#"
law ConcreteMod using S {
  invariant required cap(c: Cnt) { c.x <= 5 }
  operation inc(c: Cnt) when (c.x < 10) { c.x' = c.x + 1; }
}
"#,
    )?;
    ws_sub.write(
        "sub/maps/m.archmap",
        r#"
archmap M using S {
  origin o specification via static_analysis note "fixture";
  snapshot s0 by o { subject c1: Cnt { x = 0; } }
}
"#,
    )?;
    ws_sub.write(
        "sub/archsig.workspace",
        "workspace SubWs {\n  root \".\";\n  schemas [\"schemas/s.atoms\"];\n  laws [\"laws/l.law\"];\n  maps [\"maps/m.archmap\"];\n}\n",
    )?;
    let aw_out = cli(
        &ws_sub,
        &[
            "--workspace",
            "sub/archsig.workspace",
            "verify",
            "--all-words",
            "--no-cache",
        ],
    );
    let aw_env = parse_env(&aw_out)?;
    assert_eq!(aw_env.verdict, Verdict::Undetermined);
    let tla_suggest = aw_env
        .next_actions
        .iter()
        .find_map(|a| match a {
            NextAction::RunTla { command, .. } => Some(command.as_str()),
            _ => None,
        })
        .expect("expected RunTla suggestion for guarded op");
    assert!(
        !tla_suggest.contains("<MOD>") && tla_suggest.contains("--law-module ConcreteMod"),
        "expected concrete law module name in tla suggestion: {tla_suggest}"
    );
    assert!(
        tla_suggest.contains("--workspace sub/archsig.workspace"),
        "expected explicit --workspace propagated to next_actions: {tla_suggest}"
    );

    // (4) plan-obs --check-fibers: bounded=true / BoundedModelCheck + warnings on <2 subjects & unexposed fields
    let ws4 = TempWs::new("ac3_fibers")?;
    ws4.setup_ws(
        "schema FbS version 1 { entity Item \"i\" { pub_v: Z \"p\"; hid_v: Z \"h\"; } }\n",
        r#"
law FbL using FbS {
  expose only_pub(i: Item) { reads i.pub_v; }
  invariant required check_hidden(i: Item) { i.hid_v == 1 }
}
"#,
        r#"
archmap FbM using FbS {
  origin o specification via static_analysis note "fixture";
  snapshot s_one by o { subject i1: Item { pub_v = 1; hid_v = 1; } }
}
"#,
    )?;
    let cf_out = cli(
        &ws4,
        &[
            "plan-obs",
            "--check-fibers",
            "--expose",
            "FbL.only_pub",
            "--target",
            "FbL.check_hidden",
            "--snapshot",
            "s_one",
            "--no-cache",
        ],
    );
    let cf_env = parse_env(&cf_out)?;
    assert_eq!(cf_env.verdict, Verdict::Established);
    let ps = cf_env.proof_scope.as_ref().expect("proof_scope");
    assert_eq!(ps.scope_kind, ProofScopeKind::BoundedModelCheck);
    assert!(ps.bounded, "check-fibers must report bounded=true");
    let warn_kinds: BTreeSet<String> = cf_env
        .findings
        .iter()
        .filter(|f| f.code == "fiber_check_scope_warning" && f.severity == Severity::Warning)
        .filter_map(|f| {
            f.detail
                .as_obj("d")
                .ok()?
                .get("warning_kind")?
                .as_str("w")
                .ok()
        })
        .map(str::to_owned)
        .collect();
    assert!(
        warn_kinds.contains("insufficient_sample_subjects"),
        "expected <2 subjects warning, got: {:?}",
        cf_env.findings
    );
    assert!(
        warn_kinds.contains("target_reads_unexposed_fields"),
        "expected unexposed-field warning, got: {:?}",
        cf_env.findings
    );

    // (5) plan-obs --interpretation ... --adaptive: separation + tree with user branch names + optimal 1st query at index 0
    let ws5 = TempWs::new("ac3_adaptive")?;
    ws5.setup_ws(
        "schema AdS version 1 { entity Box \"b\" { cheap_tag: Z \"ct\"; exp_tag: Z \"et\"; val: Z \"v\"; } }\n",
        r#"
law AdL using AdS {
  invariant required target_ok(b: Box) { b.val == 10 }
  change costs(b: Box) {
    observe_cost b.cheap_tag = 1;
    observe_cost b.exp_tag = 10;
    observe_cost b.val = 20;
    allow b.val = 10 cost 1;
  }
}
"#,
        r#"
archmap AdM using AdS {
  origin o specification via static_analysis note "fixture";
  origin p proposed via llm_candidate note "branch";
  snapshot s0 by o { subject b1: Box {} }
  interpretation hyp on s0 {
    branch br_alpha by p { b1.cheap_tag = 1; b1.exp_tag = 1; b1.val = 10; }
    branch br_beta  by p { b1.cheap_tag = 2; b1.exp_tag = 1; b1.val = 0; }
    branch br_gamma by p { b1.cheap_tag = 2; b1.exp_tag = 2; b1.val = 10; }
  }
}
"#,
    )?;
    let ad_json_out = cli(
        &ws5,
        &[
            "plan-obs",
            "--interpretation",
            "hyp",
            "--target",
            "AdL.target_ok",
            "--adaptive",
            "--no-cache",
        ],
    );
    let ad_env = parse_env(&ad_json_out)?;
    assert_ne!(
        ad_env.verdict,
        Verdict::Invalid,
        "ad_out={}",
        ad_json_out.stdout
    );
    let ad_handle = ad_env.handle.as_deref().expect("adaptive handle");
    let tree_cand = ad_env
        .candidates
        .iter()
        .find(|c| c.kind == "adaptive_decision_tree")
        .unwrap_or_else(|| {
            panic!(
                "expected adaptive_decision_tree candidate, got: {}",
                ad_json_out.stdout
            )
        });
    let tp = tree_cand.payload.as_obj("tp")?;
    assert_eq!(tp["pre_observation_common_solution"], WireJson::Bool(false));
    assert_eq!(tp["adaptive_tree_decidable"], WireJson::Bool(true));
    let first_q = tp["first_query"].as_str("fq")?;
    assert!(
        first_q.contains("cheap_tag"),
        "optimal first query should be cheap_tag, got: {first_q}"
    );
    // Index 0 of next_actions must correspond to the optimal first query
    match ad_env.next_actions.first() {
        Some(NextAction::RecordObservation { field, .. }) => {
            assert_eq!(
                field, "cheap_tag",
                "first next_action must be optimal first query"
            );
        }
        other => {
            panic!("expected RecordObservation for cheap_tag at next_actions[0], got {other:?}")
        }
    }

    // -H, show -H, explain -H all render tree, costs, separation flags, and user branch names
    let ad_h = cli(
        &ws5,
        &[
            "-H",
            "plan-obs",
            "--interpretation",
            "hyp",
            "--target",
            "AdL.target_ok",
            "--adaptive",
            "--no-cache",
        ],
    );
    let show_h = cli(&ws5, &["-H", "show", ad_handle]);
    let explain_h = cli(&ws5, &["-H", "explain", ad_handle]);
    for (label, txt) in [
        ("plan-obs -H", &ad_h.stdout),
        ("show -H", &show_h.stdout),
        ("explain -H", &explain_h.stdout),
    ] {
        assert!(
            txt.contains("pre_observation_common_solution=false")
                && txt.contains("adaptive_tree_decidable=true"),
            "{label} missing separation flags:\n{txt}"
        );
        assert!(
            txt.contains("br_alpha") && txt.contains("br_beta") && txt.contains("br_gamma"),
            "{label} missing user branch names:\n{txt}"
        );
        assert!(
            txt.contains("adaptive_cost=") && txt.contains("static_cost="),
            "{label} missing adaptive vs static cost:\n{txt}"
        );
    }
    Ok(())
}

/// R1 監査で検出された健全性回帰（Major #1, #2, #3, #4, #6 + Minor #5）。
#[test]
fn ac_r1_audit_soundness_regressions() -> TRes {
    // Major #1: 非パラメータ多 allow change で未変更の分岐代入スロットへ架空の 0 を捏造して偽 Established にしない
    let ws1 = TempWs::new("r1_m1_no_fake_zero")?;
    ws1.setup_ws(
        "schema S1 version 1 { entity E \"e\" { x: Q \"x\"; y: Q \"y\"; } }\n",
        r#"
law L1 using S1 {
  invariant required sum1(e: E) { e.x + e.y == 1 }
  change patch_xy(e: E) {
    allow e.x = 1 cost 1;
    allow e.y = 2 cost 1;
  }
}
"#,
        r#"
archmap M1 using S1 {
  origin o specification via static_analysis note "fixture";
  origin p proposed via llm_candidate note "branch";
  snapshot s0 by o { subject e1: E {} }
  interpretation hyp on s0 {
    branch b1 by p { e1.x = 10; e1.y = 20; }
    branch b2 by p { e1.x = 30; e1.y = 40; }
  }
}
"#,
    )?;
    let r1 = cli(
        &ws1,
        &[
            "plan-obs",
            "--interpretation",
            "hyp",
            "--change",
            "L1.patch_xy",
            "--no-cache",
        ],
    );
    let e1 = parse_env(&r1)?;
    assert_ne!(
        e1.verdict,
        Verdict::Established,
        "must not fabricate 0 for unmodified branch-assigned slot: {e1:?}"
    );
    assert_eq!(e1.verdict, Verdict::Undetermined, "r1={}", r1.stdout);

    // Major #2: 未観測 enum allow スロットに対して solve --optimize scope,cost が偽 Established を返さない
    let ws2 = TempWs::new("r1_m2_unobs_enum")?;
    ws2.setup_ws(
        r#"
schema S2 version 1 {
  data Role "r" { Guest "g"; Admin "a"; }
  entity Item "i" { role: Role "role"; }
}
"#,
        r#"
law L2 using S2 {
  invariant required ok(i: Item) { i.role == Role.Admin }
  change patch_role(i: Item) { allow i.role = Role.Admin cost 1; }
}
"#,
        r#"
archmap M2 using S2 {
  origin o specification via static_analysis note "fixture";
  snapshot s0 by o { subject i1: Item {} }
}
"#,
    )?;
    let r2 = cli(
        &ws2,
        &[
            "solve",
            "--snapshot",
            "s0",
            "--change",
            "L2.patch_role",
            "--optimize",
            "scope,cost",
            "--no-cache",
        ],
    );
    let e2 = parse_env(&r2)?;
    assert_eq!(
        e2.verdict,
        Verdict::Undetermined,
        "unobserved enum allow slot must fail-closed: {e2:?}"
    );
    assert!(
        e2.findings
            .iter()
            .any(|f| f.code == "unobserved_dependency"),
        "expected unobserved_dependency, got: {:?}",
        e2.findings
    );

    // Major #3: data コンストラクタ内の Q 引数で 0 vs 0/1 が文脈型付けで同一視される
    let ws3 = TempWs::new("r1_m3_ctor_q")?;
    ws3.setup_ws(
        r#"
schema S3 version 1 {
  data Price "p" { Fixed(Q) "fixed"; }
  entity Item "i" { p: Price "p"; }
}
"#,
        r#"
law L3 using S3 {
  invariant required zero_eq(i: Item) { i.p == Price.Fixed(0/1) and i.p == Price.Fixed(0) }
}
"#,
        r#"
archmap M3 using S3 {
  origin o specification via static_analysis note "fixture";
  snapshot s0 by o { subject i1: Item { p = Price.Fixed(0); } }
}
"#,
    )?;
    let r3 = cli(&ws3, &["verify", "--snapshot", "s0", "--no-cache"]);
    assert_eq!(r3.exit_code, 0, "stdout={}", r3.stdout);
    let e3 = parse_env(&r3)?;
    assert_eq!(e3.verdict, Verdict::Established);

    // Major #4: 孤立ロックエントリに対して失敗する `lock --rehash --anchor` を提案しない
    let ws4 = TempWs::new("r1_m4_orphan_lock")?;
    ws4.write("src/a.rs", "fn a() {}\n")?;
    ws4.write("src/b.rs", "fn b() {}\n")?;
    ws4.setup_ws(
        "schema S4 version 1 { entity E \"e\" { x: Z \"x\"; } }\n",
        "law L4 using S4 { invariant required ok(e: E) { e.x >= 0 } }\n",
        r#"
archmap M4 using S4 {
  origin o1 observed via static_analysis @ "src/a.rs:1-1";
  origin o2 observed via static_analysis @ "src/b.rs:1-1";
  snapshot s0 by o1 { subject e1: E { x = 1 by o2; } }
}
"#,
    )?;
    assert_eq!(cli(&ws4, &["lock"]).exit_code, 0);
    // Remove o2 anchor from archmap so src/b.rs:1-1 becomes an orphaned lock entry
    ws4.write(
        "maps/m.archmap",
        r#"
archmap M4 using S4 {
  origin o1 observed via static_analysis @ "src/a.rs:1-1";
  snapshot s0 by o1 { subject e1: E { x = 1; } }
}
"#,
    )?;
    let lc4 = cli(&ws4, &["lock", "--check"]);
    let e4 = parse_env(&lc4)?;
    assert_eq!(e4.verdict, Verdict::Refuted);
    assert!(
        !e4.next_actions.iter().any(|a| matches!(
            a,
            NextAction::RunCommand { command, .. } if command.contains("src/b.rs:1-1")
        )),
        "must not emit failing `--rehash --anchor` for orphaned lock entry: {:?}",
        e4.next_actions
    );

    // Major #6: ベーススナップショット未観測スロットに対する 3 方向 --merge は偽 Refuted でなく Undetermined(UnobservedDependency)
    let ws6 = TempWs::new("r1_m6_merge3_missing")?;
    ws6.setup_ws(
        "schema S6 version 1 { entity Cfg \"c\" { x: Q \"x\"; y: Q \"y\"; } }\n",
        r#"
law L6 using S6 {
  invariant required ok(c: Cfg) { c.x - c.x == 0 }
  change p1(c: Cfg, d: Q) { allow c.x = d cost 1; goal c.x' == 1; }
  change p2(c: Cfg, d: Q) { allow c.x = d cost 1; goal c.x' == 2; }
  change p3(c: Cfg, d: Q) { allow c.y = d cost 1; goal c.y' == 3; }
}
"#,
        r#"
archmap M6 using S6 {
  origin o specification via static_analysis note "fixture";
  snapshot s_known by o { subject c1: Cfg { x = 0; y = 0; } }
  snapshot s_miss by o { subject c1: Cfg { y = 0; } }
}
"#,
    )?;
    let h1 = parse_env(&cli(
        &ws6,
        &["solve", "--snapshot", "s_known", "--change", "L6.p1"],
    ))?
    .handle
    .expect("h1");
    let h2 = parse_env(&cli(
        &ws6,
        &["solve", "--snapshot", "s_known", "--change", "L6.p2"],
    ))?
    .handle
    .expect("h2");
    let h3 = parse_env(&cli(
        &ws6,
        &["solve", "--snapshot", "s_known", "--change", "L6.p3"],
    ))?
    .handle
    .expect("h3");
    let m6 = cli(
        &ws6,
        &[
            "compose",
            "--merge",
            &h1,
            &h2,
            &h3,
            "--snapshot",
            "s_miss",
            "--no-cache",
        ],
    );
    let e6 = parse_env(&m6)?;
    assert_eq!(
        e6.verdict,
        Verdict::Undetermined,
        "missing baseline slot in 3-way merge must be Undetermined, not Refuted: {e6:?}"
    );
    assert!(
        e6.findings
            .iter()
            .any(|f| f.code == "unobserved_dependency"),
        "expected unobserved_dependency, got: {:?}",
        e6.findings
    );

    // Minor #5: 不正な --join 書式（空セグメント）を exit 64 (`invalid_join`) で拒否
    let bad_join = cli(
        &ws6,
        &[
            "compose",
            "--assemble",
            "--snapshot",
            "s_known",
            "--join",
            ".x==Cfg.y",
        ],
    );
    assert_eq!(bad_join.exit_code, 64, "stdout={}", bad_join.stdout);
    Ok(())
}

#[test]
fn issue_8565_compose_merge_law_module() -> TRes {
    let ws = TempWs::new("iss8565_compose_law_module")?;
    let schema = r#"
schema S65 version 1 {
  entity Sys "sys" {
    x1: Q "x1";
    x2: Q "x2";
    x3: Q "x3";
    x4: Q "x4";
  }
}
"#;
    let law_base = r#"
law Base using S65 {
  invariant required sum_cap(s: Sys) { s.x1 + s.x2 + s.x3 + s.x4 <= 3 }
}
"#;
    let law_prs = r#"
law PR1 using S65 {
  invariant required pr1_goal(s: Sys) { s.x1 == 1 }
  change edit_x1(s: Sys, d: Q) {
    allow s.x1 = s.x1 + d;
  }
}
law PR2 using S65 {
  invariant required pr2_goal(s: Sys) { s.x2 == 1 }
  change edit_x2(s: Sys, d: Q) {
    allow s.x2 = s.x2 + d;
  }
}
law PR3 using S65 {
  invariant required pr3_goal(s: Sys) { s.x3 == 1 }
  change edit_x3(s: Sys, d: Q) {
    allow s.x3 = s.x3 + d;
  }
}
law PR4 using S65 {
  invariant required pr4_goal(s: Sys) { s.x4 == 1 }
  change edit_x4(s: Sys, d: Q) {
    allow s.x4 = s.x4 + d;
  }
}
"#;
    let map = r#"
archmap M65 using S65 {
  origin o0 specification via human_adopted note "seed";
  snapshot v0 by o0 {
    subject s0: Sys {
      x1 = 0;
      x2 = 0;
      x3 = 0;
      x4 = 0;
    }
  }
}
"#;
    ws.write(
        "archsig.workspace",
        r#"
workspace W65 {
  root ".";
  schemas ["schemas/s.atoms"];
  laws ["laws/base.law", "laws/prs.law"];
  maps ["maps/m.archmap"];
  default_snapshot v0;
}
"#,
    )?;
    ws.write("schemas/s.atoms", schema)?;
    ws.write("laws/base.law", law_base)?;
    ws.write("laws/prs.law", law_prs)?;
    ws.write("maps/m.archmap", map)?;

    // 1. help に --law-module が含まれること
    let help = cli(&ws, &["compose", "--help"]);
    assert_eq!(help.exit_code, 0);
    assert!(
        help.stdout.contains("--law-module"),
        "compose --help missing --law-module: {}",
        help.stdout
    );

    // 2. 各 PR を --law-module PR_i で独立求解（同一ワークスペース統一 ir_digest）
    let mut handles = Vec::new();
    for (mod_name, ch_name) in [
        ("PR1", "PR1.edit_x1"),
        ("PR2", "PR2.edit_x2"),
        ("PR3", "PR3.edit_x3"),
        ("PR4", "PR4.edit_x4"),
    ] {
        let sol = parse_env(&cli(
            &ws,
            &[
                "solve",
                "--change",
                ch_name,
                "--law-module",
                mod_name,
                "--snapshot",
                "v0",
            ],
        ))?;
        assert_eq!(sol.exit_code, 0, "solve {mod_name} failed: {sol:?}");
        handles.push(format!("{}#0", sol.handle.expect("solve handle")));
    }

    // 3. 2 枝合流: --law-module Base のみで評価すると x1+x2 = 2 <= 3 で Established (exit 0)
    //    （--law-module なしだと PR3/PR4 の goal 未達で Refuted になるが、Base 指定なら成功する）
    let merge_2 = parse_env(&cli(
        &ws,
        &[
            "compose",
            "--merge",
            &handles[0],
            &handles[1],
            "--law-module",
            "Base",
        ],
    ))?;
    assert_eq!(
        merge_2.exit_code, 0,
        "#8565 2-way merge --law-module Base must succeed: {merge_2:?}"
    );
    assert_eq!(merge_2.verdict, Verdict::Established);

    // 4. 4 枝 Borromean 合流: 1+1+1+1 = 4 > 3 で Base.sum_cap に違反 -> Refuted (exit 1)
    let merge_4 = parse_env(&cli(
        &ws,
        &[
            "compose",
            "--merge",
            &handles[0],
            &handles[1],
            &handles[2],
            &handles[3],
            "--law-module",
            "Base",
        ],
    ))?;
    assert_eq!(
        merge_4.exit_code, 1,
        "#8565 4-way Borromean merge violating Base must be Refuted (exit 1): {merge_4:?}"
    );
    assert_eq!(merge_4.verdict, Verdict::Refuted);

    // 5. 存在しない --law-module UnknownMod -> fail-closed exit 65
    let merge_unk = cli(
        &ws,
        &[
            "compose",
            "--merge",
            &handles[0],
            &handles[1],
            "--law-module",
            "UnknownMod",
        ],
    );
    assert_eq!(
        merge_unk.exit_code, 65,
        "#8565 unknown --law-module must exit 65: {}",
        merge_unk.stdout
    );
    assert!(
        merge_unk.stdout.contains("unknown_law_module"),
        "stdout={}",
        merge_unk.stdout
    );

    // 6. --merge 以外の compose モードで --law-module 指定 -> exit 64 (conflicting_flags)
    let bad_mode = cli(
        &ws,
        &[
            "compose",
            "--assemble",
            "--snapshots",
            "v0",
            "--law-module",
            "Base",
        ],
    );
    assert_eq!(bad_mode.exit_code, 64, "stdout={}", bad_mode.stdout);
    Ok(())
}
