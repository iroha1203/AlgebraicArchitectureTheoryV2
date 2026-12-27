//! CLI `tla export/ingest`・alias/TypedIR・深さ制限（exit 65）の回帰テスト。

use crate::common::TRes;
use crate::common::TempWs;
use crate::common::cli;
use crate::common::parse_env;
use archsig_cli::CliOutput;
use archsig_cli::run_cli;
use archsig_common::test_support::TempDir;
use archsig_ir::EvidenceDoc;
use archsig_ir::NextAction;
use archsig_ir::UndeterminedCode;
use archsig_ir::Verdict;
use archsig_ir::WireJson;
use std::fs;
use std::path::Path;

// --- merged from issue6916_alias_and_typed_ir ---

fn read_ir_digest(ws: &TempWs, env: &archsig_ir::ResponseEnvelope) -> TRes<String> {
    let rel = env.evidence_ref.as_deref().ok_or("missing evidence_ref")?;
    let bytes = fs::read(ws.root.join(rel))?;
    let ev = EvidenceDoc::from_json_bytes(&bytes)?;
    Ok(ev.ir_digest)
}

fn setup_multi_schema_alias_ws(
    tag: &str,
    alias_base_law: &str,
    extra_comment: &str,
    limit_expr: &str,
) -> TRes<TempWs> {
    let ws = TempWs::new(tag)?;
    ws.write(
        "src/app.rs",
        "fn node_check() {}\nfn repair() {}\nfn billing() {}\n",
    )?;
    ws.write(
        "archsig.workspace",
        r#"workspace MultiAlias {
  root ".";
  schemas ["schemas/base.atoms", "schemas/app.atoms"];
  laws ["laws/base.law", "laws/app.law"];
  maps ["maps/m.archmap"];
}
"#,
    )?;
    let base_schema = format!(
        r#"{extra_comment}
schema BaseSch version 1 {{
  data Mode "mode" {{
    Strict "strict";
    Relaxed "relaxed";
  }}
  entity Leaf "leaf" {{
    tag: Z "tag";
  }}
  entity TlcCheckRecord "tlc rec" {{
    states_generated: Z "sg";
    distinct_states: Z "ds";
    depth: Z "d";
    counterexample_length: Z "cl";
    deadlock_found: Bool "df";
    type_ok_violated: Bool "tov";
    bounded_variable_count: Z "bvc";
  }}
}}
"#
    );
    let app_schema = format!(
        r#"{extra_comment}
schema AppSch version 1 {{
  use BaseSch as BS;
  entity Node "node" {{
    mode: BS.Mode "mode";
    cap: Z "cap";
    cost: Z "cost";
    secret: Z "secret";
    open: Bool "open";
    leaf: Ref<BS.Leaf> "leaf";
  }}
    entity Order "order" {{
    tag: Z "tag";
    cap: Z "cap";
  }}
  entity TlaNode "tla node" {{
    mode: BS.Mode "mode";
    cap: Z "cap";
    open: Bool "open";
  }}
}}
"#
    );
    let base_law = format!(
        r#"{extra_comment}
law BaseLaw using AppSch, BaseSch {{
  view eff_cap(n: Node): Z = {limit_expr};
  view opt_cost(n: Node): Z observe_cost 2 = n.cost;
  view tla_ok(t: TlaNode): Bool =
    if t.mode == BaseSch.Mode.Strict then t.cap <= 35 else t.cap <= 50;
}}
law Meta using BaseSch {{
  invariant required candidate_survives_bounded_check(r: TlcCheckRecord) {{
    r.counterexample_length == 0 and not r.deadlock_found and not r.type_ok_violated
  }}
  invariant required unbounded_domain_exhausted(r: TlcCheckRecord) {{
    not r.type_ok_violated and r.bounded_variable_count == 0
  }}
}}
"#
    );
    let app_law = format!(
        r#"{extra_comment}
law AppLaw using AppSch, BaseSch {{
  use BaseLaw as {alias_base_law};

  expose pub_view(n: Node) {{
    reads n.cap, n.cost;
    optional_reads n.secret cost 1;
  }}

  invariant required within_budget(n: Node) {{
    match n.mode {{
      BaseSch.Mode.Strict => {alias_base_law}.eff_cap(n) <= 50;
      BaseSch.Mode.Relaxed => n.cap <= 100;
    }}
  }}

  invariant required affine_budget(n: Node) {{
    {alias_base_law}.eff_cap(n) <= 50
  }}

  invariant required closed_child_ok(n: Node) {{
    forall lf: BaseSch.Leaf . (lf.tag == n.leaf.tag) implies (n.cap <= 80)
  }}

  change bump_cap(n: Node, dc: Z, dk: Z) {{
    allow n.cap = n.cap + dc;
    allow n.cost = n.cost + dk;
  }}

  operation step_cap(n: Node, d: Z) when n.open and d >= 1 {{
    n.cap' = n.cap + d;
  }}

  correspondence link_ord(o: Order -> n: Node) {{
    map o.tag -> n.leaf.tag;
    map o.cap -> n.cap;
  }}
}}

law TlaLaw using AppSch, BaseSch {{
  use BaseLaw as {alias_base_law};

  invariant required safe_cap(t: TlaNode) {{
    {alias_base_law}.tla_ok(t)
  }}

  operation step_tla(t: TlaNode, d: Z) when t.open and d >= 1 {{
    t.cap' = t.cap + d;
  }}
}}
"#
    );
    let archmap = format!(
        r#"{extra_comment}
archmap AliasMap using AppSch, BaseSch {{
  origin o_obs observed via static_analysis @ "src/app.rs:1-2";
  origin o_low proposed via llm_candidate @ "src/app.rs:2-2";
  origin o_high proposed via static_analysis @ "src/app.rs:3-3";

  snapshot v_ok by o_obs {{
    subject lf1: BaseSch.Leaf {{ tag = 1; }}
    subject o1: Order {{ tag = 1; cap = 20; }}
    subject n1: Node {{
      mode = BaseSch.Mode.Strict;
      cap = 20;
      cost = 10;
      secret = 3;
      open = true;
      leaf = @v_ok/lf1;
    }}
  }}

  snapshot v_tla by o_obs {{
    subject t1: TlaNode {{
      mode = BaseSch.Mode.Strict;
      cap = 20;
      open = true;
    }}
  }}

  snapshot v_after by o_obs {{
    subject lf1: BaseSch.Leaf {{ tag = 1; }}
    subject o1: Order {{ tag = 1; cap = 25; }}
    subject n1: Node {{
      mode = BaseSch.Mode.Strict;
      cap = 25;
      cost = 10;
      secret = 3;
      open = true;
      leaf = @v_after/lf1;
    }}
  }}

  snapshot v_partial by o_obs {{
    subject lf1: BaseSch.Leaf {{ tag = 1; }}
    subject n1: Node {{
      mode = BaseSch.Mode.Strict;
      cost = 10;
      open = true;
      leaf = @v_partial/lf1;
    }}
  }}

  snapshot v_conflict by o_obs {{
    subject lf1: BaseSch.Leaf {{ tag = 1; }}
    subject n1: Node {{
      mode = BaseSch.Mode.Strict;
      cap = 20;
      secret = 1;
      open = true;
      leaf = @v_conflict/lf1;
    }}
    candidate n1.cost = 25 by o_low;
    candidate n1.cost = 40 by o_high;
  }}
}}
"#
    );
    ws.write("schemas/base.atoms", &base_schema)?;
    ws.write("schemas/app.atoms", &app_schema)?;
    ws.write("laws/base.law", &base_law)?;
    ws.write("laws/app.law", &app_law)?;
    ws.write("maps/m.archmap", &archmap)?;
    Ok(ws)
}

#[test]
fn issue6916_alias_typed_ir_all_commands_and_digest_contract() -> TRes {
    let ws = setup_multi_schema_alias_ws("i6916_cmd", "Base", "", "n.cap + n.cost")?;

    // 1. verify (basic)
    let v_ok = parse_env(&cli(
        &ws,
        &[
            "verify",
            "--snapshot",
            "v_ok",
            "--target",
            "AppLaw.within_budget",
        ],
    ))?;
    assert_eq!(v_ok.verdict, Verdict::Established, "v_ok={v_ok:?}");
    let dig_base = read_ir_digest(&ws, &v_ok)?;

    // verify (partial / missing slot)
    let v_part = parse_env(&cli(
        &ws,
        &[
            "verify",
            "--snapshot",
            "v_partial",
            "--target",
            "AppLaw.affine_budget",
        ],
    ))?;
    assert_eq!(v_part.verdict, Verdict::Undetermined, "v_part={v_part:?}");
    assert!(
        v_part
            .missing_slots
            .iter()
            .any(|s| s.subject == "n1" && s.field == "cap"),
        "v_part={v_part:?}"
    );
    let h_part = v_part.handle.as_deref().ok_or("missing v_part handle")?;

    // verify --closed-scope & solve (Q multi-schema + alias workspace)
    {
        let ws_q = TempWs::new("i6916_q_closed")?;
        ws_q.write("src/q.rs", "fn balance() {}\n")?;
        ws_q.write(
            "archsig.workspace",
            r#"workspace QAlias {
  root ".";
  schemas ["schemas/q_base.atoms", "schemas/q_app.atoms"];
  laws ["laws/q_base.law", "laws/q_app.law"];
  maps ["maps/q.archmap"];
}
"#,
        )?;
        ws_q.write(
            "schemas/q_base.atoms",
            r#"schema QBase version 1 {
  entity Limit "lim" {
    target: Q "target";
  }
}
"#,
        )?;
        ws_q.write(
            "schemas/q_app.atoms",
            r#"schema QApp version 1 {
  use QBase as QB;
  entity Account "acct" {
    a: Q "a";
    b: Q "b";
    lim: Ref<QB.Limit> "lim";
  }
}
"#,
        )?;
        ws_q.write(
            "laws/q_base.law",
            r#"law QBaseLaw using QApp, QBase {
  view q_sum(x: Account): Q = x.a + x.b;
}
"#,
        )?;
        ws_q.write(
            "laws/q_app.law",
            r#"law QAppLaw using QApp, QBase {
  use QBaseLaw as BaseQ;
  expose pub_q(x: Account) {
    reads x.a, x.b;
  }
  invariant required q_closed(x: Account) {
    BaseQ.q_sum(x) == 2
  }
  change fix_q(x: Account, da: Q, db: Q) {
    allow x.a = x.a + da;
    allow x.b = x.b + db;
  }
}
"#,
        )?;
        ws_q.write(
            "maps/q.archmap",
            r#"archmap QMap using QApp, QBase {
  origin o_q observed via static_analysis @ "src/q.rs:1";
  snapshot v_q by o_q {
    subject l1: QBase.Limit { target = 2; }
    subject a1: Account { a = 1; b = 1; lim = @v_q/l1; }
  }
}
"#,
        )?;
        let v_closed = parse_env(&cli(
            &ws_q,
            &[
                "verify",
                "--snapshot",
                "v_q",
                "--target",
                "QAppLaw.q_closed",
                "--expose",
                "QAppLaw.pub_q",
                "--change",
                "QAppLaw.fix_q",
                "--closed-scope",
            ],
        ))?;
        assert_eq!(
            v_closed.verdict,
            Verdict::Established,
            "v_closed={v_closed:?}"
        );

        let slv = parse_env(&cli(
            &ws_q,
            &[
                "solve",
                "--change",
                "QAppLaw.fix_q",
                "--target",
                "QAppLaw.q_closed",
                "--snapshot",
                "v_q",
            ],
        ))?;
        assert_eq!(slv.verdict, Verdict::Established, "slv={slv:?}");
        assert!(!slv.candidates.is_empty(), "slv={slv:?}");

        // compose --visibility (affine visibility over aliased QBaseLaw.q_sum)
        let cmp_vis = parse_env(&cli(
            &ws_q,
            &[
                "compose",
                "--visibility",
                "--expose",
                "QAppLaw.pub_q",
                "--change",
                "QAppLaw.fix_q",
                "--snapshots",
                "v_q",
            ],
        ))?;
        assert_eq!(cmp_vis.verdict, Verdict::Established, "cmp_vis={cmp_vis:?}");
    }

    // verify --all-words (guarded operation -> RunTla)
    let v_aw = parse_env(&cli(
        &ws,
        &[
            "verify",
            "--snapshot",
            "v_ok",
            "--target",
            "AppLaw.affine_budget",
            "--all-words",
            "--entity",
            "AppSch.Node",
        ],
    ))?;
    assert_eq!(v_aw.verdict, Verdict::Undetermined, "v_aw={v_aw:?}");
    assert!(
        v_aw.findings
            .iter()
            .any(|f| { f.code == UndeterminedCode::GuardedOperationRequiresModelCheck.as_str() }),
        "v_aw={v_aw:?}"
    );
    assert!(
        v_aw.next_actions
            .iter()
            .any(|a| matches!(a, NextAction::RunTla { .. })),
        "v_aw={v_aw:?}"
    );

    // 3. compose (--assemble)
    let cmp_asm = parse_env(&cli(
        &ws,
        &[
            "compose",
            "--assemble",
            "--correspondence",
            "AppLaw.link_ord",
            "--snapshots",
            "v_ok,v_ok",
            "--join",
            "o1.tag==n1.leaf.tag",
        ],
    ))?;
    assert_eq!(cmp_asm.verdict, Verdict::Established, "cmp_asm={cmp_asm:?}");

    // 4. triage (multisource conflict through aliased Base.eff_cap)
    let tri = parse_env(&cli(
        &ws,
        &[
            "triage",
            "--snapshot",
            "v_conflict",
            "--target",
            "AppLaw.within_budget",
        ],
    ))?;
    assert_eq!(tri.verdict, Verdict::Refuted, "tri={tri:?}");
    assert!(!tri.findings.is_empty(), "tri={tri:?}");

    // 5. plan-obs (--from handle with missing slot)
    let po = parse_env(&cli(&ws, &["plan-obs", "--from", h_part]))?;
    assert_eq!(po.verdict, Verdict::Established, "po={po:?}");

    // 6. diff (snapshots + --impact)
    let dif_snaps = parse_env(&cli(
        &ws,
        &[
            "diff",
            "v_ok",
            "v_after",
            "--target",
            "AppLaw.within_budget",
        ],
    ))?;
    assert_eq!(
        dif_snaps.verdict,
        Verdict::Established,
        "dif_snaps={dif_snaps:?}"
    );

    let dif_imp = parse_env(&cli(&ws, &["diff", "--impact", "--changed", "src/app.rs"]))?;
    assert_eq!(dif_imp.verdict, Verdict::Established, "dif_imp={dif_imp:?}");

    // 7. tla export & tla ingest (aliased nullary enum + view over Z/Bool)
    let tla_exp = parse_env(&cli(
        &ws,
        &[
            "tla",
            "export",
            "--law-module",
            "TlaLaw",
            "--snapshot",
            "v_tla",
            "--bound",
            "cap=0..60",
            "--param",
            "step_tla.d=1..20",
            "--out",
            "tla_out",
            "--overwrite",
        ],
    ))?;
    assert_eq!(tla_exp.verdict, Verdict::Established, "tla_exp={tla_exp:?}");
    assert!(ws.root.join("tla_out/tla-mapping.json").exists());

    let ce_log = r#"TLC2 Version 2.18 of Day Month 20??
Parsing file /tmp/TlaLaw_v_tla.tla
Error: Invariant Inv_safe_cap is violated.
Error: The behavior up to this point is:
State 1: <Initial predicate>
/\ cap = 20
/\ mode = "Strict"
/\ open = TRUE

State 2: <Action_step_tla line 20, col 1 to line 23, col 30 of module TlaLaw_v_tla>
/\ cap = 45
/\ mode = "Strict"
/\ open = TRUE

12 states generated, 7 distinct states found, 0 states left on queue.
The depth of the complete state graph search is 2.
Finished in 00s at (2026-12-27 00:00:00)
"#;
    ws.write("tla_out/tlc_ce.log", ce_log)?;
    let tla_ing = parse_env(&cli(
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
            "BaseSch.TlcCheckRecord",
        ],
    ))?;
    assert_eq!(tla_ing.verdict, Verdict::Refuted, "tla_ing={tla_ing:?}");

    // 8. ir_digest: whitespace/comment/alias-name invariant vs semantic-change sensitive
    let ws_ws = setup_multi_schema_alias_ws(
        "i6916_ws",
        "BaseAlias",
        "/// extra doc comment and whitespace\n\n",
        "n.cap + n.cost",
    )?;
    let v_ws = parse_env(&cli(
        &ws_ws,
        &[
            "verify",
            "--snapshot",
            "v_ok",
            "--target",
            "AppLaw.within_budget",
        ],
    ))?;
    assert_eq!(v_ws.verdict, Verdict::Established);
    let dig_ws = read_ir_digest(&ws_ws, &v_ws)?;
    assert_eq!(
        dig_base, dig_ws,
        "ir_digest must be invariant under comments, whitespace, and `use ... as` alias renaming"
    );

    let ws_sem = setup_multi_schema_alias_ws("i6916_sem", "Base", "", "n.cap + n.cost + 1")?;
    let v_sem = parse_env(&cli(
        &ws_sem,
        &[
            "verify",
            "--snapshot",
            "v_ok",
            "--target",
            "AppLaw.within_budget",
        ],
    ))?;
    assert_eq!(v_sem.verdict, Verdict::Established);
    let dig_sem = read_ir_digest(&ws_sem, &v_sem)?;
    assert_ne!(
        dig_base, dig_sem,
        "ir_digest must change when typed core expression semantics in aliased view change"
    );

    Ok(())
}

// --- merged from issue7005_wave3_cli ---

#[test]
fn s3_cli_verify_rejects_350_nested_parens_law_with_exit_65() -> TRes<()> {
    let ws = TempWs::new("i7005_w3_s3_cli")?;
    let schema = "schema S version 1 {\n  entity E \"e\" {\n    x: Bool \"x\";\n  }\n}\n";
    let depth = 350usize;
    let law = format!(
        "law L using S {{\n  invariant required deep(e: E) {{ {}e.x{} }}\n}}\n",
        "(".repeat(depth),
        ")".repeat(depth),
    );
    let map = "archmap M using S {\n  origin o1 observed via static_analysis @ \"a.rs:1\";\n  snapshot s0 by o1 {\n    subject e1: E { x = true; }\n  }\n}\n";
    ws.setup_ws(schema, &law, map)?;

    let out = cli(&ws, &["verify", "--snapshot", "s0"]);
    assert_eq!(
        out.exit_code, 65,
        "350-nested Law must return exit 65 (Invalid), got {}: stderr={}",
        out.exit_code, out.stderr
    );
    let env = parse_env(&out)?;
    assert_eq!(env.verdict, Verdict::Invalid);
    assert!(
        env.issues
            .iter()
            .any(|i| i.code == "nesting_depth_exceeded"),
        "expected nesting_depth_exceeded issue, got {:?}",
        env.issues
    );
    Ok(())
}

// --- merged from issue7045_tla_cli_regressions ---

const SCHEMA: &str = r#"
schema ClaimSchema version 1 {
  entity Acct "bounded account" {
    bal: Z "current balance";
    open: Bool "open flag";
  }
}
"#;

const LAW: &str = r#"
law SafeRules using ClaimSchema {
  invariant required safe_cap(a: Acct) { a.bal <= 10 }
  operation inc(a: Acct, d: Z) when a.open and d >= 1 {
    a.bal' = a.bal + d;
  }
}
"#;

const MAP_CLAIM: &str = r#"
archmap ClaimMap using ClaimSchema {
  origin o0 observed via static_analysis @ "src/acct.rs:1";
  snapshot v0 by o0 {
    subject s_a: Acct { bal = 5; open = true; }
  }
}
"#;

fn run_in(cwd: &Path, args: &[&str]) -> CliOutput {
    let owned: Vec<String> = args.iter().map(|s| (*s).to_owned()).collect();
    run_cli(&owned, cwd)
}

#[test]
fn cli_separated_workspace_tla_roundtrip_show_explain_and_limits() -> TRes {
    let work = TempDir::try_new("cli_7045_sep")?;
    work.try_write("repo/src/acct.rs", "fn acct() {}\n")?;
    work.try_write(
        "ws/archsig.workspace",
        "workspace ClaimWs {\n  root \"../repo\";\n  schemas [\"schemas/s.atoms\"];\n  laws [\"laws/l.law\"];\n  maps [\"maps/claim.archmap\"];\n}\n",
    )?;
    work.try_write("ws/schemas/s.atoms", SCHEMA)?;
    work.try_write("ws/laws/l.law", LAW)?;
    work.try_write("ws/maps/claim.archmap", MAP_CLAIM)?;

    let repo_dir = work.path.join("repo");
    let ws_file = work.path.join("ws/archsig.workspace");
    let ws_str = ws_file.to_str().ok_or("utf8 ws path")?;
    let tla_out = work.path.join("ws/.archsig/tla/run1");
    let tla_out_str = tla_out.to_str().ok_or("utf8 out path")?;

    // 1. 分離ワークスペース構成（cwd = repo）で `tla export`
    let exp = run_in(
        &repo_dir,
        &[
            "tla",
            "export",
            "--workspace",
            ws_str,
            "--law-module",
            "SafeRules",
            "--snapshot",
            "v0",
            "--bound",
            "bal=0..12",
            "--param",
            "inc.d=1..4",
            "--out",
            tla_out_str,
            "--create-parents",
            "--overwrite",
        ],
    );
    assert_eq!(
        exp.exit_code, 0,
        "stderr={} stdout={}",
        exp.stderr, exp.stdout
    );
    let exp_env = parse_env(&exp)?;
    let exp_handle = exp_env.handle.clone().ok_or("missing export handle")?;

    // `--max-file-bytes` 小値指定時は export が超過入力を拒否すること
    let tiny_exp = run_in(
        &repo_dir,
        &[
            "--max-file-bytes",
            "16",
            "tla",
            "export",
            "--workspace",
            ws_str,
            "--law-module",
            "SafeRules",
            "--snapshot",
            "v0",
            "--bound",
            "bal=0..12",
            "--param",
            "inc.d=1..4",
            "--out",
            work.path
                .join("ws/.archsig/tla/tiny")
                .to_str()
                .unwrap_or(""),
            "--create-parents",
        ],
    );
    assert_eq!(tiny_exp.exit_code, 65, "stdout={}", tiny_exp.stdout);

    // 2. 分離ワークスペース + 相対 `--map maps/claim.archmap` で `tla ingest`
    let mapping_p = tla_out.join("tla-mapping.json");
    let log_p = tla_out.join("tlc.log");
    let ce_log = "\
TLC2 Version 2.18
Parsing file /tmp/SafeRules_v0.tla
Error: Invariant Inv_safe_cap is violated.
Error: The behavior up to this point is:
State 1: <Initial predicate>
/\\ bal = 5
/\\ open = TRUE

State 2: <Action_inc>
/\\ bal =
   11
/\\ open = TRUE

12 states generated, 7 distinct states found, 0 states left on queue.
The depth of the complete state graph search is 2.
Finished in 00s at (2026-12-27 00:00:00)
";
    fs::write(&log_p, ce_log)?;

    // `--max-file-bytes` 小値指定時は ingest も超過入力を拒否すること
    let tiny_ing = run_in(
        &repo_dir,
        &[
            "--max-file-bytes",
            "16",
            "tla",
            "ingest",
            "--workspace",
            ws_str,
            "--mapping",
            mapping_p.to_str().unwrap_or(""),
            "--tlc-log",
            log_p.to_str().unwrap_or(""),
            "--map",
            "maps/claim.archmap",
            "--snapshot",
            "tla_tiny",
        ],
    );
    assert_eq!(tiny_ing.exit_code, 65, "stdout={}", tiny_ing.stdout);

    let ing = run_in(
        &repo_dir,
        &[
            "tla",
            "ingest",
            "--workspace",
            ws_str,
            "--mapping",
            mapping_p.to_str().unwrap_or(""),
            "--tlc-log",
            log_p.to_str().unwrap_or(""),
            "--map",
            "maps/claim.archmap",
            "--snapshot",
            "tla_run1",
        ],
    );
    assert_eq!(
        ing.exit_code, 1,
        "stderr={} stdout={}",
        ing.stderr, ing.stdout
    );
    let ing_env = parse_env(&ing)?;
    assert_eq!(ing_env.verdict, Verdict::Refuted);
    let ing_handle = ing_env.handle.clone().ok_or("missing ingest handle")?;

    // 3. `tla ingest` 生成ハンドルに対して `show` と `explain`（`ir_sync == "matched"`, `observed_facts` 非空）が成功すること
    let show_out = run_in(&repo_dir, &["show", "--workspace", ws_str, &ing_handle]);
    assert_eq!(show_out.exit_code, 0, "stderr={}", show_out.stderr);
    let show_env = parse_env(&show_out)?;
    assert_eq!(show_env.verdict, Verdict::Established);

    let explain_ing = run_in(&repo_dir, &["explain", "--workspace", ws_str, &ing_handle]);
    assert_eq!(explain_ing.exit_code, 0, "stderr={}", explain_ing.stderr);
    let explain_ing_env = parse_env(&explain_ing)?;
    let obs_finding = explain_ing_env
        .findings
        .iter()
        .find(|f| f.code == "explain_observed_facts")
        .ok_or("missing explain_observed_facts")?;
    let WireJson::Obj(obs_detail) = &obs_finding.detail else {
        return Err("expected object detail".into());
    };
    assert_eq!(
        obs_detail.get("ir_sync"),
        Some(&WireJson::Str("matched".to_owned()))
    );
    let WireJson::Arr(ing_facts) = obs_detail
        .get("facts")
        .ok_or("missing facts in explain_observed_facts")?
    else {
        return Err("expected facts array".into());
    };
    assert!(
        !ing_facts.is_empty(),
        "explain facts for ingest handle must be non-empty"
    );

    // 4. 単一 map 構成で `--map` を省略した `tla ingest` が自動選択で成功すること
    let omit_map_ing = run_in(
        &repo_dir,
        &[
            "tla",
            "ingest",
            "--workspace",
            ws_str,
            "--mapping",
            mapping_p.to_str().unwrap_or(""),
            "--tlc-log",
            log_p.to_str().unwrap_or(""),
            "--snapshot",
            "tla_omit",
        ],
    );
    assert_eq!(omit_map_ing.exit_code, 1, "stdout={}", omit_map_ing.stdout);

    // 5. `tla export` 生成ハンドルに対してワークスペース変更後（drifted）およびオフライン相当で `explain` が `observed_facts` を保持すること
    // (`claim.archmap` は上記 ingest で既に変更済みなので `exp_handle` とは ir_sync == "drifted" になっている)
    let explain_exp_drifted = run_in(&repo_dir, &["explain", "--workspace", ws_str, &exp_handle]);
    assert_eq!(
        explain_exp_drifted.exit_code, 0,
        "stderr={}",
        explain_exp_drifted.stderr
    );
    let exp_drift_env = parse_env(&explain_exp_drifted)?;
    let exp_obs = exp_drift_env
        .findings
        .iter()
        .find(|f| f.code == "explain_observed_facts")
        .ok_or("missing export explain_observed_facts")?;
    let WireJson::Obj(exp_detail) = &exp_obs.detail else {
        return Err("expected export detail object".into());
    };
    assert_eq!(
        exp_detail.get("ir_sync"),
        Some(&WireJson::Str("drifted".to_owned()))
    );
    let WireJson::Arr(exp_facts) = exp_detail.get("facts").ok_or("missing export facts")? else {
        return Err("expected export facts array".into());
    };
    assert!(
        !exp_facts.is_empty(),
        "export handle explain must keep observed_facts after workspace mutation"
    );

    // ws ディレクトリ自体を cwd とし `--workspace` なし・一時的に `archsig.workspace` を別名退避して完全オフライン `explain <export_handle>` も確認
    let ws_dir = work.path.join("ws");
    let ws_bak = work.path.join("ws/archsig.workspace.bak");
    fs::rename(&ws_file, &ws_bak)?;
    let explain_exp_offline = run_in(&ws_dir, &["explain", &exp_handle]);
    fs::rename(&ws_bak, &ws_file)?;
    assert_eq!(
        explain_exp_offline.exit_code, 0,
        "stderr={}",
        explain_exp_offline.stderr
    );
    let off_env = parse_env(&explain_exp_offline)?;
    let off_obs = off_env
        .findings
        .iter()
        .find(|f| f.code == "explain_observed_facts")
        .ok_or("missing offline explain_observed_facts")?;
    let WireJson::Obj(off_detail) = &off_obs.detail else {
        return Err("expected offline detail object".into());
    };
    assert_eq!(
        off_detail.get("ir_sync"),
        Some(&WireJson::Str("offline".to_owned()))
    );
    let WireJson::Arr(off_facts) = off_detail.get("facts").ok_or("missing offline facts")? else {
        return Err("expected offline facts array".into());
    };
    assert!(
        !off_facts.is_empty(),
        "offline explain must keep observed_facts for export handle"
    );

    // 6. 複数 map 構成で `--map` を省略すると exit 64 (`ambiguous_map`) になること
    work.try_write(
        "ws/maps/extra.archmap",
        "archmap ExtraMap using ClaimSchema {\n  origin o_ext specification via human_adopted note \"extra\";\n  snapshot v_ext by o_ext { subject s_ext: Acct { bal = 1; open = true; } }\n}\n",
    )?;
    work.try_write(
        "ws/archsig.workspace",
        "workspace ClaimWs {\n  root \"../repo\";\n  schemas [\"schemas/s.atoms\"];\n  laws [\"laws/l.law\"];\n  maps [\"maps/claim.archmap\", \"maps/extra.archmap\"];\n}\n",
    )?;
    let amb_ing = run_in(
        &repo_dir,
        &[
            "tla",
            "ingest",
            "--workspace",
            ws_str,
            "--mapping",
            mapping_p.to_str().unwrap_or(""),
            "--tlc-log",
            log_p.to_str().unwrap_or(""),
            "--snapshot",
            "tla_amb",
        ],
    );
    assert_eq!(amb_ing.exit_code, 64, "stdout={}", amb_ing.stdout);
    let amb_env = parse_env(&amb_ing)?;
    assert_eq!(amb_env.issues[0].code, "ambiguous_map");
    Ok(())
}

#[test]
fn cli_omits_single_map_and_handles_standard_ws_ingest() -> TRes {
    let ws = TempWs::new("7045_std_ws")?;
    ws.write("src/acct.rs", "fn acct() {}\n")?;
    ws.setup_ws(SCHEMA, LAW, MAP_CLAIM)?;
    let tla_out = ws.root.join(".archsig/tla/std");
    let exp = cli(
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
            tla_out.to_str().unwrap_or(""),
            "--create-parents",
        ],
    );
    assert_eq!(exp.exit_code, 0, "stdout={}", exp.stdout);
    let mapping_p = tla_out.join("tla-mapping.json");
    let log_p = tla_out.join("tlc.log");
    fs::write(
        &log_p,
        "TLC2 Version 2.18\nParsing file /tmp/SafeRules_v0.tla\nModel checking completed. No error has been found.\n6 states generated, 3 distinct states found, 0 states left on queue.\nThe depth of the complete state graph search is 1.\nFinished in 00s at (2026-12-27 00:00:00)\n",
    )?;
    let ing = cli(
        &ws,
        &[
            "tla",
            "ingest",
            "--mapping",
            mapping_p.to_str().unwrap_or(""),
            "--tlc-log",
            log_p.to_str().unwrap_or(""),
            "--snapshot",
            "tla_std",
        ],
    );
    assert_eq!(
        ing.exit_code, 0,
        "stderr={} stdout={}",
        ing.stderr, ing.stdout
    );
    let ing_env = parse_env(&ing)?;
    assert_eq!(ing_env.verdict, Verdict::Established);
    let h = ing_env.handle.ok_or("missing handle")?;
    let show = cli(&ws, &["show", &h]);
    assert_eq!(show.exit_code, 0, "stdout={}", show.stdout);
    Ok(())
}

#[test]
fn cli_limit_and_no_root_propagate_to_tla_ingest_handle_and_lock_skip() -> TRes {
    // 1. `--limit KEY=N` 付き `tla ingest` と同一 `--limit` 付き `explain` が `ir_sync == "matched"` になること
    let ws = TempWs::new("7045_limit_sync")?;
    ws.write("src/acct.rs", "fn acct() {}\n")?;
    ws.setup_ws(SCHEMA, LAW, MAP_CLAIM)?;
    let tla_out = ws.root.join(".archsig/tla/lim");
    let exp = cli(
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
            tla_out.to_str().unwrap_or(""),
            "--create-parents",
        ],
    );
    assert_eq!(exp.exit_code, 0, "stdout={}", exp.stdout);
    let mapping_p = tla_out.join("tla-mapping.json");
    let log_p = tla_out.join("tlc.log");
    fs::write(
        &log_p,
        "TLC2 Version 2.18\nParsing file /tmp/SafeRules_v0.tla\nModel checking completed. No error has been found.\n6 states generated, 3 distinct states found, 0 states left on queue.\nThe depth of the complete state graph search is 1.\nFinished in 00s at (2026-12-27 00:00:00)\n",
    )?;
    let ing_lim = cli(
        &ws,
        &[
            "--limit",
            "max_buchberger_pairs=8192",
            "tla",
            "ingest",
            "--mapping",
            mapping_p.to_str().unwrap_or(""),
            "--tlc-log",
            log_p.to_str().unwrap_or(""),
            "--snapshot",
            "tla_lim",
        ],
    );
    assert_eq!(
        ing_lim.exit_code, 0,
        "stderr={} stdout={}",
        ing_lim.stderr, ing_lim.stdout
    );
    let h_lim = parse_env(&ing_lim)?.handle.ok_or("missing limit handle")?;
    let exp_lim = cli(
        &ws,
        &["--limit", "max_buchberger_pairs=8192", "explain", &h_lim],
    );
    assert_eq!(exp_lim.exit_code, 0, "stdout={}", exp_lim.stdout);
    let exp_lim_env = parse_env(&exp_lim)?;
    let lim_obs = exp_lim_env
        .findings
        .iter()
        .find(|f| f.code == "explain_observed_facts")
        .ok_or("missing explain_observed_facts")?;
    let WireJson::Obj(lim_detail) = &lim_obs.detail else {
        return Err("expected object detail".into());
    };
    assert_eq!(
        lim_detail.get("ir_sync"),
        Some(&WireJson::Str("matched".to_owned()))
    );

    // 2. `root "missing_root"` + `--no-root` で `tla ingest` が archsig.lock を作成せず成功し、`explain --no-root` で `ir_sync == "matched"`
    let nr = TempDir::try_new("cli_7045_noroot")?;
    nr.try_write(
        "archsig.workspace",
        "workspace NoRootWs {\n  root \"missing_root\";\n  schemas [\"schemas/s.atoms\"];\n  laws [\"laws/l.law\"];\n  maps [\"maps/claim.archmap\"];\n}\n",
    )?;
    nr.try_write("schemas/s.atoms", SCHEMA)?;
    nr.try_write("laws/l.law", LAW)?;
    nr.try_write("maps/claim.archmap", MAP_CLAIM)?;

    let nr_out = nr.path.join(".archsig/tla/nr");
    let nr_exp = run_in(
        &nr.path,
        &[
            "--no-root",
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
            nr_out.to_str().unwrap_or(""),
            "--create-parents",
        ],
    );
    assert_eq!(nr_exp.exit_code, 0, "stdout={}", nr_exp.stdout);
    let nr_map = nr_out.join("tla-mapping.json");
    let nr_log = nr_out.join("tlc.log");
    fs::write(
        &nr_log,
        "TLC2 Version 2.18\nParsing file /tmp/SafeRules_v0.tla\nModel checking completed. No error has been found.\n4 states generated, 2 distinct states found, 0 states left on queue.\nThe depth of the complete state graph search is 1.\nFinished in 00s at (2026-12-27 00:00:00)\n",
    )?;
    let nr_ing = run_in(
        &nr.path,
        &[
            "--no-root",
            "tla",
            "ingest",
            "--mapping",
            nr_map.to_str().unwrap_or(""),
            "--tlc-log",
            nr_log.to_str().unwrap_or(""),
            "--snapshot",
            "tla_nr",
        ],
    );
    assert_eq!(
        nr_ing.exit_code, 0,
        "stderr={} stdout={}",
        nr_ing.stderr, nr_ing.stdout
    );
    assert!(
        !nr.path.join("archsig.lock").exists(),
        "--no-root must not create archsig.lock"
    );
    let h_nr = parse_env(&nr_ing)?.handle.ok_or("missing no-root handle")?;
    let nr_explain = run_in(&nr.path, &["--no-root", "explain", &h_nr]);
    assert_eq!(nr_explain.exit_code, 0, "stdout={}", nr_explain.stdout);
    let nr_exp_env = parse_env(&nr_explain)?;
    let nr_obs = nr_exp_env
        .findings
        .iter()
        .find(|f| f.code == "explain_observed_facts")
        .ok_or("missing explain_observed_facts")?;
    let WireJson::Obj(nr_detail) = &nr_obs.detail else {
        return Err("expected object detail".into());
    };
    assert_eq!(
        nr_detail.get("ir_sync"),
        Some(&WireJson::Str("matched".to_owned()))
    );
    Ok(())
}

#[cfg(unix)]
#[test]
fn cli_rejects_cwd_parent_symlink_dir_on_tla_ingest_map() -> TRes {
    let work = TempDir::try_new("cli_7045_sym_map")?;
    work.try_write("repo/src/acct.rs", "fn acct() {}\n")?;
    work.try_write(
        "ws/archsig.workspace",
        "workspace ClaimWs {\n  root \"../repo\";\n  schemas [\"schemas/s.atoms\"];\n  laws [\"laws/l.law\"];\n  maps [\"maps/claim.archmap\"];\n}\n",
    )?;
    work.try_write("ws/schemas/s.atoms", SCHEMA)?;
    work.try_write("ws/laws/l.law", LAW)?;
    work.try_write("ws/maps/claim.archmap", MAP_CLAIM)?;

    let repo_dir = work.path.join("repo");
    let ws_file = work.path.join("ws/archsig.workspace");
    let ws_str = ws_file.to_str().ok_or("utf8 ws path")?;
    let tla_out = work.path.join("ws/.archsig/tla/sym");
    let exp = run_in(
        &repo_dir,
        &[
            "tla",
            "export",
            "--workspace",
            ws_str,
            "--law-module",
            "SafeRules",
            "--snapshot",
            "v0",
            "--bound",
            "bal=0..12",
            "--param",
            "inc.d=1..4",
            "--out",
            tla_out.to_str().unwrap_or(""),
            "--create-parents",
        ],
    );
    assert_eq!(exp.exit_code, 0, "stdout={}", exp.stdout);

    let mapping_p = tla_out.join("tla-mapping.json");
    let log_p = tla_out.join("tlc.log");
    fs::write(
        &log_p,
        "TLC2 Version 2.18\nParsing file /tmp/SafeRules_v0.tla\nModel checking completed. No error has been found.\n4 states generated, 2 distinct states found, 0 states left on queue.\nThe depth of the complete state graph search is 1.\nFinished in 00s at (2026-12-27 00:00:00)\n",
    )?;
    std::os::unix::fs::symlink(work.path.join("ws/maps"), repo_dir.join("evil_link"))?;

    let sym_ing = run_in(
        &repo_dir,
        &[
            "tla",
            "ingest",
            "--workspace",
            ws_str,
            "--mapping",
            mapping_p.to_str().unwrap_or(""),
            "--tlc-log",
            log_p.to_str().unwrap_or(""),
            "--map",
            "evil_link/claim.archmap",
            "--snapshot",
            "tla_sym",
        ],
    );
    assert_eq!(sym_ing.exit_code, 65, "stdout={}", sym_ing.stdout);
    let sym_env = parse_env(&sym_ing)?;
    assert_eq!(sym_env.issues[0].code, "symlink_rejected");

    // スタンドアロン (`ws_info == None`) 経路でも `cwd` 側親ディレクトリ symlink を拒否すること
    let sa = TempDir::try_new("cli_7045_sym_sa")?;
    sa.try_write("real_maps/m.archmap", MAP_CLAIM)?;
    std::os::unix::fs::symlink(sa.path.join("real_maps"), sa.path.join("sa_link"))?;
    let sa_sym = run_in(
        &sa.path,
        &[
            "tla",
            "ingest",
            "--mapping",
            mapping_p.to_str().unwrap_or(""),
            "--tlc-log",
            log_p.to_str().unwrap_or(""),
            "--map",
            "sa_link/m.archmap",
            "--snapshot",
            "tla_sym_sa",
        ],
    );
    assert_eq!(sa_sym.exit_code, 65, "stdout={}", sa_sym.stdout);
    let sa_sym_env = parse_env(&sa_sym)?;
    assert_eq!(sa_sym_env.issues[0].code, "symlink_rejected");
    Ok(())
}
