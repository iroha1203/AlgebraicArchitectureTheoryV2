//! Issue #6916: マルチスキーマ＋`use ... as ...` エイリアス＋型付きコア IR 全コマンド E2E テスト。

use crate::common;

use archsig_ir::{EvidenceDoc, NextAction, UndeterminedCode, Verdict};
use common::{TRes, TempWs, cli, parse_env};
use std::fs;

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
