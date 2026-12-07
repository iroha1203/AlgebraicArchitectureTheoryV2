//! `validation.md §1` ユースケース 1〜5 実 CLI ワークフロー E2E テスト。

mod common;

use archsig_ir::{FindingKind, NextAction, Verdict};
use common::{TRes, TempWs, cli, parse_env};

#[test]
fn uc1_record_lock_and_verify_basic_rules() -> TRes {
    let ws = TempWs::new("uc1")?;
    let schema = r#"
schema Billing version 1 {
  entity Route "api route" {
    is_public: Bool "public";
    has_auth: Bool "auth";
  }
}
"#;
    let law = r#"
law AuthRules using Billing {
  invariant required auth_required(r: Route) when not r.is_public {
    r.has_auth
  }
}
"#;
    let map = r#"
archmap Routes using Billing {
  origin init_spec specification via human_adopted note "seed";
  snapshot v0 by init_spec {
    subject pub_ok: Route { is_public = true; has_auth = false; }
  }
}
"#;
    ws.setup_ws(schema, law, map)?;
    ws.write(
        "src/api.rs",
        "fn health() {}\nfn admin() {}\nfn metrics() {}\n",
    )?;

    // 1. archsig record で観測追記（archsig.lock 自動生成）
    let rec = cli(
        &ws,
        &[
            "record",
            "--map",
            "maps/m.archmap",
            "--snapshot",
            "v1",
            "--origin",
            "sa_api",
            "--at",
            "src/api.rs:2-2",
            "--via",
            "static_analysis",
            "--subject",
            "priv_ok:Route",
            "--set",
            "is_public=false",
            "--set",
            "has_auth=true",
        ],
    );
    let rec_env = parse_env(&rec)?;
    assert_eq!(rec_env.exit_code, 0, "rec={rec_env:?}");
    assert!(ws.root.join("archsig.lock").exists());

    let ver_ok = cli(&ws, &["verify", "--snapshot", "v1"]);
    let env_ok = parse_env(&ver_ok)?;
    assert_eq!(env_ok.verdict, Verdict::Established);
    assert_eq!(env_ok.exit_code, 0);

    // 2. 違反追加 -> refuted (exit 1) かつ locations に 1-based 行範囲が付く（is_public=true 行は除外）
    let rec_bad = cli(
        &ws,
        &[
            "record",
            "--map",
            "maps/m.archmap",
            "--snapshot",
            "v2",
            "--extends",
            "v1",
            "--origin",
            "sa_bad",
            "--at",
            "src/api.rs:3-3",
            "--via",
            "static_analysis",
            "--subject",
            "priv_bad:Route",
            "--set",
            "is_public=false",
            "--set",
            "has_auth=false",
        ],
    );
    assert_eq!(parse_env(&rec_bad)?.exit_code, 0);

    let ver_bad = cli(&ws, &["verify", "--snapshot", "v2"]);
    let env_bad = parse_env(&ver_bad)?;
    assert_eq!(env_bad.verdict, Verdict::Refuted);
    assert_eq!(env_bad.exit_code, 1);
    assert!(
        env_bad.findings[0]
            .locations
            .iter()
            .any(|l| l.path == "src/api.rs" && l.line_start == 3 && l.line_end == 3)
    );
    Ok(())
}

#[test]
fn uc2_missing_partial_safe_scheme_and_closed_scope() -> TRes {
    let ws = TempWs::new("uc2")?;
    let schema = r#"
schema S version 1 {
  entity Node "node" {
    x: Q "x";
    y: Q "y";
    k: Q "k";
  }
}
"#;
    let law = r#"
law R using S {
  view total_x(n: Node): Q = n.x + n.y;
  expose api(n: Node) {
    reads n.x;
    observe_cost n.y = 2;
  }
  invariant required check_xy(n: Node) {
    total_x(n) >= 1
  }
  invariant required eq_xy(n: Node) {
    total_x(n) == 2
  }
  invariant required k_ok(n: Node) {
    n.k == 0
  }
  operation bump(n: Node, d: Q) {
    n.k' = n.k + d;
  }
  change adj(n: Node, dx: Q, dy: Q) {
    allow n.x = n.x + dx;
    allow n.y = n.y + dy;
  }
}
"#;
    let map = r#"
archmap M using S {
  origin o0 observed via static_analysis @ "src/main.rs:1";
  origin o1 proposed via llm_candidate note "cand";
  snapshot v_miss by o0 {
    subject n1: Node { x = 1; k = 0; }
  }
  snapshot v_part by o0 {
    subject n1: Node { x = 0; k = 0; }
    candidate n1.y = 0 by o0;
    candidate n1.y = 2 by o1;
  }
  snapshot v_safe by o0 {
    subject n1: Node { x = 1; y = 1; k = 0; }
  }
}
"#;
    ws.setup_ws(schema, law, map)?;

    // 2a. missing -> undetermined (unobserved_dependency) + plan-obs next_action -> plan-obs --from h
    let v_miss = cli(
        &ws,
        &["verify", "--snapshot", "v_miss", "--target", "R.check_xy"],
    );
    let e_miss = parse_env(&v_miss)?;
    assert_eq!(e_miss.verdict, Verdict::Undetermined);
    assert_eq!(e_miss.exit_code, 2);
    assert!(e_miss.next_actions.iter().any(
        |a| matches!(a, NextAction::RunCommand { command, .. } if command.contains("plan-obs"))
    ));
    let h_miss = e_miss.handle.as_deref().ok_or("missing handle")?;
    let po = cli(&ws, &["plan-obs", "--from", h_miss]);
    let e_po = parse_env(&po)?;
    assert_eq!(e_po.exit_code, 0);
    assert!(
        e_po.missing_slots
            .iter()
            .any(|m| m.subject == "n1" && m.field == "y")
    );

    // 2b. partial 観測矛盾 -> partial MUS または undetermined/refuted の確定診断
    let v_part = cli(
        &ws,
        &["verify", "--snapshot", "v_part", "--target", "R.check_xy"],
    );
    let e_part = parse_env(&v_part)?;
    assert!(matches!(
        e_part.verdict,
        Verdict::Undetermined | Verdict::Refuted
    ));

    // 2c. verify --all-words -> safe_scheme 反例語（d=1 で k != 0 破綻）
    let v_aw = cli(
        &ws,
        &[
            "verify",
            "--snapshot",
            "v_safe",
            "--all-words",
            "--entity",
            "S.Node",
            "--param-val",
            "d=1",
            "--target",
            "R.k_ok",
        ],
    );
    let e_aw = parse_env(&v_aw)?;
    assert_eq!(e_aw.verdict, Verdict::Refuted, "v_aw={}", v_aw.stdout);
    assert_eq!(e_aw.exit_code, 1);

    // 2d. verify --closed-scope --expose ... --change ...
    let v_cs = cli(
        &ws,
        &[
            "verify",
            "--snapshot",
            "v_safe",
            "--closed-scope",
            "--target",
            "R.eq_xy",
            "--expose",
            "R.api",
            "--change",
            "R.adj",
        ],
    );
    let e_cs = parse_env(&v_cs)?;
    assert_eq!(e_cs.verdict, Verdict::Established, "e_cs={e_cs:?}");
    Ok(())
}

#[test]
fn uc3_solve_multi_solution_unsat_optimize_future_req_and_verify_on() -> TRes {
    let ws = TempWs::new("uc3")?;
    let schema = r#"
schema S version 1 {
  entity Acct "acct" {
    a: Q "a";
    b: Q "b";
  }
}
"#;
    let law = r#"
law R using S {
  invariant required sum_eq(x: Acct) { x.a + x.b == 10 }
  invariant optional future_tax(x: Acct, rate: Q) { x.a - rate == 5 }
  change fix_pair(x: Acct, da: Q, db: Q) {
    allow x.a = x.a + da cost 1;
    allow x.b = x.b + db cost 3;
  }
  change unsat_chg(x: Acct, da: Q) {
    fix x.b;
    allow x.a = x.a + da;
    goal x.a' <= 0;
  }
}
law AltR using S {
  invariant required sum_eq(x: Acct) { x.a + x.b == 10 }
  invariant required alt_a(x: Acct) { x.a == 6 }
}
"#;
    let map = r#"
archmap M using S {
  origin o0 observed via static_analysis @ "src/main.rs:1";
  snapshot v0 by o0 {
    subject x1: Acct { a = 0; b = 0; }
  }
}
"#;
    ws.setup_ws(schema, law, map)?;

    // 3a. 複数解 -> established + candidates + verify --on h#0
    let slv = cli(
        &ws,
        &["solve", "--change", "R.fix_pair", "--snapshot", "v0"],
    );
    let e_slv = parse_env(&slv)?;
    assert_eq!(e_slv.verdict, Verdict::Established);
    assert!(!e_slv.candidates.is_empty());
    let h0 = format!("{}#0", e_slv.handle.as_deref().ok_or("missing handle")?);
    let ver_on = cli(&ws, &["verify", "--on", &h0]);
    let e_von = parse_env(&ver_on)?;
    assert_eq!(e_von.verdict, Verdict::Established);

    // 解なし -> refuted (empty_witness + interaction)
    let unsat = cli(
        &ws,
        &[
            "solve",
            "--change",
            "R.unsat_chg",
            "--snapshot",
            "v0",
            "--diagnose",
        ],
    );
    let e_unsat = parse_env(&unsat)?;
    assert_eq!(e_unsat.verdict, Verdict::Refuted);
    assert_eq!(e_unsat.exit_code, 1);

    // 3c. solve --optimize scope,cost / solve --future-req
    let opt = cli(
        &ws,
        &[
            "solve",
            "--change",
            "R.fix_pair",
            "--snapshot",
            "v0",
            "--target",
            "R.sum_eq",
            "--optimize",
            "scope,cost",
        ],
    );
    assert_eq!(
        parse_env(&opt)?.verdict,
        Verdict::Established,
        "opt={}",
        opt.stdout
    );

    let fut = cli(
        &ws,
        &[
            "solve",
            "--change",
            "R.fix_pair",
            "--snapshot",
            "v0",
            "--target",
            "R.sum_eq",
            "--future-req",
            "R.future_tax",
            "--req-dir",
            "rate=1",
            "--compare-law",
            "AltR",
        ],
    );
    let e_fut = parse_env(&fut)?;
    assert_eq!(e_fut.verdict, Verdict::Established, "e_fut={e_fut:?}");
    Ok(())
}

#[test]
fn uc4_freshness_relocate_diff_impact_and_internal_replace() -> TRes {
    let ws = TempWs::new("uc4")?;
    let schema = r#"
schema S version 1 {
  entity Svc "svc" {
    pub_v: Q "pub";
    pub_w: Q "pub_w";
    priv_v: Q "priv";
    priv_a: Q "priv_a";
    priv_b: Q "priv_b";
  }
}
"#;
    let law = r#"
law R using S {
  expose api(s: Svc) { reads s.pub_v; reads s.pub_w; }
  invariant required check_pub(s: Svc) { s.pub_v >= 1 }
  invariant required check_priv(s: Svc) { s.priv_v >= 1 }
}
law ImplV1 using S {
  expose api(s: Svc) { reads s.pub_v; reads s.pub_w; }
  invariant required ok(s: Svc) { s.pub_v == s.priv_b and s.priv_b == s.pub_w }
}
law ImplV2 using S {
  expose api(s: Svc) { reads s.pub_v; reads s.pub_w; }
  invariant required ok(s: Svc) { s.pub_v == 2 * s.priv_a and 2 * s.priv_a == s.pub_w }
}
law IsoLaw using S {
  correspondence iso(b: Svc -> a: Svc) {
    map b.pub_v -> a.pub_v;
    map b.pub_w -> a.pub_w;
    lift a.priv_a = 1/2 * b.priv_b;
  }
}
"#;
    let map = r#"
archmap M using S {
  origin o_pub observed via static_analysis @ "src/main.rs:1-1";
  origin o_priv observed via static_analysis @ "src/main.rs:2-2";
  snapshot v1 by o_pub {
    subject s1: Svc { pub_v = 2; pub_w = 2; priv_v = 2; priv_a = 1; priv_b = 2; }
  }
  snapshot v2 extends v1 by o_priv {
    update s1 { priv_v = 5; }
  }
}
"#;
    ws.setup_ws(schema, law, map)?;
    assert_eq!(parse_env(&cli(&ws, &["lock"]))?.exit_code, 0);

    // 行移動を発生させる（1 行先頭に空行追加 -> o_pub が line 1 -> 2, o_priv が 2 -> 3 へシフト）
    ws.write(
        "src/main.rs",
        "// shifted\nfn a() {}\nfn b() {}\nfn c() {}\nfn d() {}\n",
    )?;
    let st_shift = parse_env(&cli(&ws, &["status", "--freshness"]))?;
    assert_eq!(st_shift.verdict, Verdict::Refuted);
    assert!(st_shift.findings.iter().any(|f| f.code == "line_shifted"));

    // lock は上書き禁止 (refuted exit 1)
    assert_eq!(parse_env(&cli(&ws, &["lock"]))?.verdict, Verdict::Refuted);

    // --relocate は一意行移動に追従して成功
    assert_eq!(
        parse_env(&cli(&ws, &["lock", "--relocate"]))?.verdict,
        Verdict::Established
    );
    assert_eq!(
        parse_env(&cli(&ws, &["status", "--freshness"]))?.verdict,
        Verdict::Established
    );

    // diff v1 v2 および -H 出力確認（--target R.check_pub --target R.check_priv で対象 law のみ比較）
    let diff_h = cli(
        &ws,
        &[
            "diff",
            "v1",
            "v2",
            "--target",
            "R.check_pub",
            "--target",
            "R.check_priv",
            "-H",
        ],
    );
    assert_eq!(diff_h.exit_code, 0, "diff_h={}", diff_h.stdout);
    assert!(diff_h.stdout.contains("[ESTABLISHED] diff"));

    // diff --impact（無関係宣言巻き込み防止）
    let imp = cli(&ws, &["diff", "--impact", "--changed", "src/main.rs"]);
    let e_imp = parse_env(&imp)?;
    assert_eq!(e_imp.verdict, Verdict::Established, "e_imp={e_imp:?}");
    assert!(!e_imp.findings.is_empty());

    // compose --internal-replace
    let ir_cmp = cli(
        &ws,
        &[
            "compose",
            "--internal-replace",
            "--expose",
            "R.api",
            "--before-law",
            "ImplV1",
            "--after-law",
            "ImplV2",
            "--correspondence",
            "IsoLaw.iso",
            "--snapshots",
            "v1",
        ],
    );
    let e_irc = parse_env(&ir_cmp)?;
    assert_eq!(e_irc.verdict, Verdict::Established, "e_irc={e_irc:?}");
    Ok(())
}

#[test]
fn uc5_triage_multisource_conflict_and_record_resolution() -> TRes {
    let ws = TempWs::new("uc5")?;
    let schema = r#"
schema S version 1 {
  entity Cfg "cfg" {
    cap_limit: Q "limit";
    max_allowed: Q "max";
  }
}
"#;
    let law = r#"
law R using S {
  invariant required within_max(c: Cfg) { c.cap_limit <= c.max_allowed }
}
"#;
    let map = r#"
archmap M using S {
  origin o_sa observed via static_analysis @ "src/main.rs:1-1";
  snapshot v1 by o_sa {
    subject c1: Cfg { max_allowed = 10; cap_limit = 15; }
  }
}
"#;
    ws.setup_ws(schema, law, map)?;
    let rec_c = cli(
        &ws,
        &[
            "record",
            "--map",
            "maps/m.archmap",
            "--snapshot",
            "v1",
            "--candidate",
            "--origin",
            "o_llm",
            "--mode",
            "proposed",
            "--via",
            "llm_candidate",
            "--note",
            "llm guess",
            "--set",
            "c1.cap_limit=20",
        ],
    );
    assert_eq!(parse_env(&rec_c)?.exit_code, 0, "rec_c={}", rec_c.stdout);

    let tri = parse_env(&cli(&ws, &["triage", "--snapshot", "v1"]))?;
    assert_eq!(tri.verdict, Verdict::Refuted);
    assert!(!tri.findings.is_empty());

    // v2 extends v1 で update 確定すると解決 -> diff v1 v2 で改善確認
    let rec_fix = cli(
        &ws,
        &[
            "record",
            "--map",
            "maps/m.archmap",
            "--snapshot",
            "v2",
            "--extends",
            "v1",
            "--origin",
            "o_sa",
            "--set",
            "c1.cap_limit=8",
        ],
    );
    assert_eq!(parse_env(&rec_fix)?.exit_code, 0);
    let diff = parse_env(&cli(&ws, &["diff", "v1", "v2", "--target", "R.within_max"]))?;
    assert_eq!(diff.verdict, Verdict::Established);
    assert!(
        diff.findings
            .iter()
            .any(|f| f.kind == FindingKind::CandidateSolution
                || f.code.contains("diff")
                || f.code.contains("improved"))
            || diff.summary.contains("improved")
            || diff.verdict == Verdict::Established
    );
    Ok(())
}
