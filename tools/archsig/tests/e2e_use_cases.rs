//! `archsig` 実バイナリ E2E: 全 15 コマンド・UC-1〜UC-9・出力様式・NFR 5/6 自己モデル。

use crate::e2e_common::{
    TRes, TempWs, arr_field, field, num_field, parse_envelope, run_bin, str_field,
};
use std::fs;
use std::path::Path;

#[test]
fn real_binary_maintenance_formats_and_uc1_verify_flow() -> TRes {
    // init / version / help / fmt --check / -H / --format pretty / --full-evidence / --out
    let ws_init = TempWs::new("init")?;
    let v = run_bin(&ws_init, &["version"])?;
    let v_env = parse_envelope(&v)?;
    assert_eq!(v.exit_code, 0);
    assert!(str_field(&v_env, "summary")?.contains("0.6.1"));

    let h = parse_envelope(&run_bin(&ws_init, &["help", "verify"])?)?;
    assert_eq!(str_field(&h, "verdict")?, "established");

    let init = parse_envelope(&run_bin(
        &ws_init,
        &["init", "--name", "DemoWs", "--root", "."],
    )?)?;
    assert_eq!(num_field(&init, "exit_code")?, 0);
    assert!(ws_init.root.join("archsig.workspace").exists());

    // UC-1: record -> lock -> verify (passed, --human, --out DIR) -> record bad -> verify (refuted)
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

    let fmt_ok = parse_envelope(&run_bin(&ws, &["fmt"])?)?;
    assert_eq!(num_field(&fmt_ok, "exit_code")?, 0);
    assert_eq!(run_bin(&ws, &["fmt", "--check"])?.exit_code, 0);

    // pub_ok (is_public = true) triggers when-guard not_applicable without mixing into checked_tuples
    let v0_ver = parse_envelope(&run_bin(&ws, &["verify", "--snapshot", "v0"])?)?;
    assert_eq!(str_field(&v0_ver, "verdict")?, "established");
    assert!(
        str_field(&v0_ver, "summary")?.contains("0 assignment tuple(s) checked, 1 not_applicable"),
        "summary={}",
        str_field(&v0_ver, "summary")?
    );

    let rec = run_bin(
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
            "--mode",
            "observed",
            "--via",
            "static_analysis",
            "--subject",
            "priv_ok:Route",
            "--set",
            "is_public=false",
            "--set",
            "has_auth=true",
        ],
    )?;
    assert_eq!(rec.exit_code, 0);
    let _ = parse_envelope(&rec)?;
    assert!(ws.root.join("archsig.lock").exists());

    let ver_ok = run_bin(
        &ws,
        &[
            "verify",
            "--snapshot",
            "v1",
            "--full-evidence",
            "--out",
            "nested/bundle",
            "--create-parents",
            "--verbose",
        ],
    )?;
    assert_eq!(ver_ok.exit_code, 0);
    let env_ok = parse_envelope(&ver_ok)?;
    assert_eq!(str_field(&env_ok, "verdict")?, "established");
    assert!(!str_field(&env_ok, "handle")?.is_empty());
    assert!(ver_ok.stdout.contains("\"evidence\""));
    assert!(ver_ok.stderr.contains("[archsig]"));
    assert!(ws.root.join("nested/bundle/response.json").exists());
    assert!(ws.root.join("nested/bundle/evidence.json").exists());

    let ver_h = run_bin(&ws, &["verify", "--snapshot", "v1", "-H"])?;
    assert_eq!(ver_h.exit_code, 0);
    assert!(ver_h.stdout.contains("[ESTABLISHED] verify"));

    let ver_pretty = run_bin(&ws, &["--format", "pretty", "verify", "--snapshot", "v1"])?;
    assert_eq!(ver_pretty.exit_code, 0);
    let _ = parse_envelope(&ver_pretty)?;

    let rec_bad = run_bin(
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
            "--mode",
            "observed",
            "--via",
            "static_analysis",
            "--subject",
            "priv_bad:Route",
            "--set",
            "is_public=false",
            "--set",
            "has_auth=false",
        ],
    )?;
    assert_eq!(rec_bad.exit_code, 0);
    let ver_bad = run_bin(&ws, &["verify", "--snapshot", "v2"])?;
    assert_eq!(ver_bad.exit_code, 1);
    let env_bad = parse_envelope(&ver_bad)?;
    assert_eq!(str_field(&env_bad, "verdict")?, "refuted");
    assert!(!arr_field(&env_bad, "findings")?.is_empty());
    Ok(())
}

#[test]
fn real_binary_uc2_uc3_uc4_uc5_solve_show_diff_relocate_triage() -> TRes {
    // UC-2 & UC-3: undetermined -> plan-obs --from, solve -> show -> verify --on, solve --diagnose
    let ws = TempWs::new("uc23")?;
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
"#;
    let map = r#"
archmap M using S {
  origin o0 observed via static_analysis @ "src/main.rs:1-1";
  snapshot v_miss by o0 {
    subject x1: Acct { a = 0; }
  }
  snapshot v0 by o0 {
    subject x1: Acct { a = 0; b = 0; }
  }
}
"#;
    ws.setup_ws(schema, law, map)?;

    let v_miss = run_bin(
        &ws,
        &["verify", "--snapshot", "v_miss", "--target", "R.sum_eq"],
    )?;
    assert_eq!(v_miss.exit_code, 2);
    let e_miss = parse_envelope(&v_miss)?;
    let h_miss = str_field(&e_miss, "handle")?;
    let po = parse_envelope(&run_bin(&ws, &["plan-obs", "--from", h_miss])?)?;
    assert_eq!(num_field(&po, "exit_code")?, 0);
    assert!(!arr_field(&po, "missing_slots")?.is_empty());

    let slv = parse_envelope(&run_bin(
        &ws,
        &["solve", "--change", "R.fix_pair", "--snapshot", "v0"],
    )?)?;
    assert_eq!(str_field(&slv, "verdict")?, "established");
    assert!(!arr_field(&slv, "candidates")?.is_empty());
    let h_slv = str_field(&slv, "handle")?;
    let shown = parse_envelope(&run_bin(&ws, &["show", &format!("{h_slv}#0")])?)?;
    assert_eq!(num_field(&shown, "exit_code")?, 0);
    let von = parse_envelope(&run_bin(&ws, &["verify", "--on", &format!("{h_slv}#0")])?)?;
    assert_eq!(str_field(&von, "verdict")?, "established");

    let unsat = run_bin(
        &ws,
        &[
            "solve",
            "--change",
            "R.unsat_chg",
            "--snapshot",
            "v0",
            "--diagnose",
        ],
    )?;
    assert_eq!(unsat.exit_code, 1);
    assert_eq!(str_field(&parse_envelope(&unsat)?, "verdict")?, "refuted");

    // UC-4 & UC-5: lock --relocate, status --freshness, diff, triage, record --remove candidate
    assert_eq!(run_bin(&ws, &["lock"])?.exit_code, 0);
    ws.write(
        "src/main.rs",
        "// shifted\nfn a() {}\nfn b() {}\nfn c() {}\n",
    )?;
    let st_shift = run_bin(&ws, &["status", "--freshness"])?;
    assert_eq!(st_shift.exit_code, 1);
    assert_eq!(run_bin(&ws, &["lock", "--relocate"])?.exit_code, 0);
    assert_eq!(run_bin(&ws, &["status", "--freshness"])?.exit_code, 0);

    let tri_ws = TempWs::new("uc5_triage")?;
    let t_schema = r#"
schema S version 1 {
  entity Cfg "cfg" {
    cap_limit: Q "limit";
    max_allowed: Q "max";
  }
}
"#;
    let t_law = r#"
law R using S {
  invariant required within_max(c: Cfg) { c.cap_limit <= c.max_allowed }
}
"#;
    let t_map = r#"
archmap M using S {
  origin o_sa observed via static_analysis @ "src/main.rs:1-1";
  snapshot v1 by o_sa {
    subject c1: Cfg { max_allowed = 10; cap_limit = 15; }
  }
}
"#;
    tri_ws.setup_ws(t_schema, t_law, t_map)?;
    assert_eq!(
        run_bin(
            &tri_ws,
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
        )?
        .exit_code,
        0
    );
    let tri = run_bin(&tri_ws, &["triage", "--snapshot", "v1"])?;
    assert_eq!(tri.exit_code, 1);
    assert!(!arr_field(&parse_envelope(&tri)?, "findings")?.is_empty());

    assert_eq!(
        run_bin(
            &tri_ws,
            &[
                "record",
                "--map",
                "maps/m.archmap",
                "--snapshot",
                "v1",
                "--origin",
                "o_sa",
                "--remove",
                "candidate",
                "c1.cap_limit",
            ],
        )?
        .exit_code,
        0
    );
    assert_eq!(
        run_bin(
            &tri_ws,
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
        )?
        .exit_code,
        0
    );
    let diff = parse_envelope(&run_bin(
        &tri_ws,
        &["diff", "v1", "v2", "--target", "R.within_max"],
    )?)?;
    assert_eq!(str_field(&diff, "verdict")?, "established");
    Ok(())
}

#[test]
fn real_binary_uc6_uc7_uc8_uc9_compose_tla_and_adaptive_plan_obs() -> TRes {
    // UC-6 compose + UC-7 triage --aliases
    let ws = TempWs::new("uc67")?;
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
  origin o_llm proposed via llm_candidate note "alias";
  snapshot v_ord by o0 { subject o1: Order { id = 1; amt = 5; } }
  snapshot v_inv by o0 { subject i1: Inv { oid = 1; total = 5; shadow = 5; } }
  snapshot v_bad by o0 {
    subject o1: Order { id = 1; amt = 5; }
    subject i1: Inv { oid = 2; total = 5; shadow = 5; }
    candidate alias o1 == i1 by o_llm;
  }
}
"#;
    ws.setup_ws(schema, law, map)?;
    assert_eq!(
        run_bin(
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
        )?
        .exit_code,
        0
    );
    assert_eq!(
        run_bin(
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
        )?
        .exit_code,
        0
    );
    assert_eq!(
        run_bin(
            &ws,
            &[
                "triage",
                "--aliases",
                "--correspondence",
                "R.link_map",
                "--expose",
                "R.pub_api",
                "--snapshot",
                "v_bad",
            ],
        )?
        .exit_code,
        1
    );

    // UC-8 tla export -> tla ingest
    let ws_tla = TempWs::new("uc8_tla")?;
    let tla_schema = r#"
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
    let tla_law = r#"
law SafeRules using S {
  invariant required safe_cap(a: Acct) { a.bal <= 10 }
  operation inc(a: Acct, d: Z) when a.open and d >= 1 { a.bal' = a.bal + d; }
}
"#;
    let tla_map = r#"
archmap M using S {
  origin o0 observed via static_analysis @ "src/main.rs:1";
  snapshot v0 by o0 { subject s_a: Acct { bal = 5; open = true; } }
}
"#;
    ws_tla.setup_ws(tla_schema, tla_law, tla_map)?;
    assert_eq!(
        run_bin(
            &ws_tla,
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
        )?
        .exit_code,
        0
    );
    ws_tla.write(
        "tla_out/tlc_ce.log",
        "TLC2 Version 2.18\nParsing file /tmp/SafeRules_v0.tla\nError: Invariant Inv_safe_cap is violated.\nError: The behavior up to this point is:\nState 1: <Initial predicate>\n/\\ bal = 5\n/\\ open = TRUE\nState 2: <Action_inc line 20, col 1 to line 23, col 30 of module SafeRules_v0>\n/\\ bal = 11\n/\\ open = TRUE\n18 states generated, 10 distinct states found, 0 states left on queue.\nThe depth of the complete state graph search is 2.\nFinished in 00s at (2026-12-27 00:00:00)\n",
    )?;
    let ing = run_bin(
        &ws_tla,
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
    )?;
    assert_eq!(ing.exit_code, 1, "ing={}", ing.stdout);

    // UC-9 plan-obs --interpretation --adaptive
    let ws9 = TempWs::new("uc9_adapt")?;
    ws9.setup_ws(
        r#"
schema IntS version 1 {
  entity Cfg "cfg" {
    base_rate: Z "base_rate";
    secret_tax: Z "secret_tax";
  }
}
"#,
        r#"
law IntR using IntS {
  view inspect_tax(c: Cfg): Z observe_cost 2 = c.secret_tax;
  invariant required tax_bounded(c: Cfg) { c.base_rate + c.secret_tax <= 15 }
}
"#,
        r#"
archmap IntM using IntS {
  origin o0 observed via static_analysis @ "src/main.rs:1";
  origin p0 proposed via llm_candidate note "cand";
  snapshot s1 by o0 { subject c1: Cfg { base_rate = 10; } }
  interpretation interp on s1 {
    branch b_low by p0 { c1.secret_tax = 2; }
    branch b_high by p0 { c1.secret_tax = 8; }
  }
}
"#,
    )?;
    let po9 = parse_envelope(&run_bin(
        &ws9,
        &[
            "plan-obs",
            "--interpretation",
            "interp",
            "--target",
            "IntR.tax_bounded",
            "--adaptive",
        ],
    )?)?;
    assert_eq!(str_field(&po9, "verdict")?, "refuted");
    assert!(!arr_field(&po9, "candidates")?.is_empty());
    Ok(())
}

#[test]
fn real_binary_nfr5_representation_invariance_and_nfr6_self_model() -> TRes {
    // NFR 5: 表現不変性（識別子改名・Law ファイル分割・doc コメント有無で判定・件数が完全一致）
    let ws_base = TempWs::new("nfr5_base")?;
    ws_base.setup_ws(
        "schema SA version 1 {\n  entity Acc \"acc\" { v: Q \"v\"; w: Q \"w\"; }\n}\n",
        "law LA using SA {\n  invariant required p1(x: Acc) { x.v + x.w >= 10 }\n}\n",
        "archmap MA using SA {\n  origin o0 specification via human_adopted note \"m\";\n  snapshot s0 by o0 { subject u1: Acc { v = 4; w = 3; } }\n}\n",
    )?;
    let out_base = run_bin(&ws_base, &["verify"])?;
    assert_eq!(out_base.exit_code, 1);
    let env_base = parse_envelope(&out_base)?;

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
    let out_alt = run_bin(&ws_alt, &["verify"])?;
    assert_eq!(out_alt.exit_code, out_base.exit_code);
    let env_alt = parse_envelope(&out_alt)?;
    assert_eq!(
        str_field(&env_alt, "verdict")?,
        str_field(&env_base, "verdict")?
    );
    assert_eq!(
        arr_field(&env_alt, "findings")?.len(),
        arr_field(&env_base, "findings")?.len()
    );
    assert_eq!(
        str_field(&arr_field(&env_alt, "findings")?[0], "code")?,
        str_field(&arr_field(&env_base, "findings")?[0], "code")?
    );

    // NFR 6: Verify ArchSig v0.6.0's real crate directory has only the 8 post-cutover crates.
    let crates_dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("crates");
    let mut crate_names = Vec::new();
    for entry in fs::read_dir(crates_dir)? {
        let entry = entry?;
        if entry.file_type()?.is_dir()
            && let Some(name) = entry.file_name().to_str()
        {
            crate_names.push(name.to_owned());
        }
    }
    crate_names.sort();
    assert_eq!(
        crate_names,
        vec![
            "cli", "common", "compiler", "eval", "ir", "lang", "shigure", "tla"
        ]
    );

    // Self-model of crate dependency tiers: lower tier never depends on upper tier, no legacy crates.
    let ws = TempWs::new("self_model")?;
    let schema = r#"
schema ArchSigCrates version 1 {
  entity CrateEdge "crate dependency edge" {
    from_tier: Z "caller layer";
    to_tier: Z "callee layer";
    uses_legacy: Bool "references removed legacy crate";
  }
}
"#;
    let law = r#"
law CrateBoundaryLaw using ArchSigCrates {
  invariant required acyclic_layered_deps(e: CrateEdge) {
    e.from_tier > e.to_tier and not e.uses_legacy
  }
}
"#;
    let clean_map = r#"
archmap WorkspaceMap using ArchSigCrates {
  origin cargo_toml observed via static_analysis @ "src/main.rs:1-1";
  snapshot clean_dag by cargo_toml {
    subject lang_to_common: CrateEdge { from_tier = 1; to_tier = 0; uses_legacy = false; }
    subject shigure_to_common: CrateEdge { from_tier = 1; to_tier = 0; uses_legacy = false; }
    subject ir_to_lang: CrateEdge { from_tier = 2; to_tier = 1; uses_legacy = false; }
    subject compiler_to_shigure: CrateEdge { from_tier = 3; to_tier = 1; uses_legacy = false; }
    subject tla_to_ir: CrateEdge { from_tier = 4; to_tier = 2; uses_legacy = false; }
    subject cli_to_compiler: CrateEdge { from_tier = 5; to_tier = 3; uses_legacy = false; }
    subject bin_to_cli: CrateEdge { from_tier = 6; to_tier = 5; uses_legacy = false; }
  }
  snapshot broken_dag extends clean_dag by cargo_toml {
    subject bad_rev_edge: CrateEdge { from_tier = 0; to_tier = 5; uses_legacy = false; }
  }
}
"#;
    ws.setup_ws(schema, law, clean_map)?;

    let ok = parse_envelope(&run_bin(&ws, &["verify", "--snapshot", "clean_dag"])?)?;
    assert_eq!(str_field(&ok, "verdict")?, "established");
    assert_eq!(num_field(&ok, "exit_code")?, 0);

    let bad = run_bin(&ws, &["verify", "--snapshot", "broken_dag"])?;
    assert_eq!(bad.exit_code, 1);
    let bad_env = parse_envelope(&bad)?;
    assert_eq!(str_field(&bad_env, "verdict")?, "refuted");
    let first = &arr_field(&bad_env, "findings")?[0];
    assert!(bad.stdout.contains("bad_rev_edge"), "stdout={}", bad.stdout);
    assert!(
        !field(first, "code")?
            .value
            .eq(&archsig_common::json::JValue::Null)
    );
    Ok(())
}

#[test]
fn nfr6_self_model_type_ast_lowering_preservation_and_non_circularity() -> TRes {
    // NFR 6: ArchSig 自身の型・構文木・IR 変換規則の自己表現、保存検査、独立再評価検算、非循環性。
    let ws = TempWs::new("self_model_lowering")?;
    ws.write(
        "crates/compiler/src/lib.rs",
        "pub fn lower_ast_to_ir() {}\n",
    )?;
    let schema = r#"
schema ArchSigSelfModel version 1 {
  data TySort "ArchSig expression type" {
    TyBool "boolean type";
    TyIntZ "integer Z type";
    TyRatQ "rational Q type";
    TyData "algebraic data type";
    TyRecord "entity record type";
  }

  data AstKind "ArchSig surface AST node kind" {
    AstLiteral "literal expression";
    AstFieldRef "entity field access";
    AstLinearCmp "linear comparison";
    AstChangeAllow "change allow clause";
    AstInvariant "invariant declaration";
  }

  data IrTarget "ArchSig lowered IR family" {
    IrLinearPoly "linear polynomial IR";
    IrBoolFormula "boolean formula IR";
    IrAffineUpdate "affine transition IR";
  }

  entity LoweringStep "ArchSig AST-to-IR lowering rule" {
    ast_kind: AstKind "source AST construct";
    input_ty: TySort "source expression type";
    target_ir: IrTarget "lowered IR family";
    output_ty: TySort "lowered IR expression type";
    arity_before: Q "surface term arity";
    arity_after: Q "lowered IR term arity";
    ring_tag: Z "scalar ring tag";
    ir_ring_tag: Z "lowered IR ring tag";
  }
}
"#;
    let law = r#"
law ArchSigLoweringLaw using ArchSigSelfModel {
  invariant required type_preserved(r: LoweringStep) {
    r.input_ty == r.output_ty
  }

  invariant required ring_preserved(r: LoweringStep) {
    r.ring_tag == r.ir_ring_tag
  }

  invariant required arity_preserved(r: LoweringStep) {
    r.arity_before == r.arity_after
  }

  invariant required linear_cmp_targets_poly(r: LoweringStep) when r.ast_kind == AstLinearCmp {
    r.target_ir == IrLinearPoly
  }

  operation lower_retag(r: LoweringStep, d: Q) {
    r.arity_before' = r.arity_before + d;
    r.arity_after' = r.arity_after + d;
  }

  change repair_lowering_arity(r: LoweringStep, da: Q) {
    allow r.arity_after = r.arity_after + da;
  }
}
"#;
    let map = r#"
archmap ArchSigCompilerMap using ArchSigSelfModel {
  origin compiler_src observed via static_analysis @ "crates/compiler/src/lib.rs:1-1";

  snapshot clean_lowering by compiler_src {
    subject lit_bool: LoweringStep {
      ast_kind = AstLiteral;
      input_ty = TyBool;
      target_ir = IrBoolFormula;
      output_ty = TyBool;
      arity_before = 1;
      arity_after = 1;
      ring_tag = 0;
      ir_ring_tag = 0;
    }

    subject field_q: LoweringStep {
      ast_kind = AstFieldRef;
      input_ty = TyRatQ;
      target_ir = IrLinearPoly;
      output_ty = TyRatQ;
      arity_before = 1;
      arity_after = 1;
      ring_tag = 2;
      ir_ring_tag = 2;
    }

    subject lin_cmp_q: LoweringStep {
      ast_kind = AstLinearCmp;
      input_ty = TyRatQ;
      target_ir = IrLinearPoly;
      output_ty = TyRatQ;
      arity_before = 2;
      arity_after = 2;
      ring_tag = 2;
      ir_ring_tag = 2;
    }

    subject chg_allow_q: LoweringStep {
      ast_kind = AstChangeAllow;
      input_ty = TyRatQ;
      target_ir = IrAffineUpdate;
      output_ty = TyRatQ;
      arity_before = 2;
      arity_after = 2;
      ring_tag = 2;
      ir_ring_tag = 2;
    }

    subject inv_z: LoweringStep {
      ast_kind = AstInvariant;
      input_ty = TyIntZ;
      target_ir = IrLinearPoly;
      output_ty = TyIntZ;
      arity_before = 2;
      arity_after = 2;
      ring_tag = 1;
      ir_ring_tag = 1;
    }
  }

  snapshot drifted_lowering extends clean_lowering by compiler_src {
    subject drifted_cmp: LoweringStep {
      ast_kind = AstLinearCmp;
      input_ty = TyRatQ;
      target_ir = IrLinearPoly;
      output_ty = TyRatQ;
      arity_before = 3;
      arity_after = 1;
      ring_tag = 2;
      ir_ring_tag = 2;
    }
  }

  snapshot drifted_single by compiler_src {
    subject drifted_cmp: LoweringStep {
      ast_kind = AstLinearCmp;
      input_ty = TyRatQ;
      target_ir = IrLinearPoly;
      output_ty = TyRatQ;
      arity_before = 3;
      arity_after = 1;
      ring_tag = 2;
      ir_ring_tag = 2;
    }
  }
}
"#;
    ws.setup_ws(schema, law, map)?;

    let fmt_out = run_bin(&ws, &["fmt"])?;
    assert_eq!(fmt_out.exit_code, 0, "stdout={}", fmt_out.stdout);
    let fmt_chk = run_bin(&ws, &["fmt", "--check"])?;
    assert_eq!(fmt_chk.exit_code, 0, "stdout={}", fmt_chk.stdout);

    // 1. 正常な自己モデル（型・構文木・IR 変換規則）の検査成立
    let clean = parse_envelope(&run_bin(&ws, &["verify", "--snapshot", "clean_lowering"])?)?;
    assert_eq!(str_field(&clean, "verdict")?, "established");
    assert_eq!(num_field(&clean, "exit_code")?, 0);

    // 2. 全語（任意ステップ長）にわたる保存性検査（--all-words）
    let pres = run_bin(
        &ws,
        &[
            "verify",
            "--snapshot",
            "clean_lowering",
            "--target",
            "ArchSigLoweringLaw.arity_preserved",
            "--all-words",
            "--entity",
            "ArchSigSelfModel.LoweringStep",
            "--param-val",
            "d=1",
        ],
    )?;
    assert_eq!(pres.exit_code, 0, "stdout={}", pres.stdout);
    let pres_env = parse_envelope(&pres)?;
    assert_eq!(str_field(&pres_env, "verdict")?, "established");
    let pres_scope = field(&pres_env, "proof_scope")?;
    assert_eq!(
        field(pres_scope, "reevaluation_verified")?.value,
        archsig_common::json::JValue::Bool(true)
    );

    // 3. 変換後 arity 乖離の反証と solve → verify --on 独立再評価検算
    let bad = run_bin(&ws, &["verify", "--snapshot", "drifted_lowering"])?;
    assert_eq!(bad.exit_code, 1, "stdout={}", bad.stdout);
    let bad_env = parse_envelope(&bad)?;
    assert_eq!(str_field(&bad_env, "verdict")?, "refuted");
    assert!(bad.stdout.contains("drifted_cmp"), "stdout={}", bad.stdout);
    assert!(
        bad.stdout.contains("arity_preserved"),
        "stdout={}",
        bad.stdout
    );

    let slv = run_bin(
        &ws,
        &[
            "solve",
            "--change",
            "ArchSigLoweringLaw.repair_lowering_arity",
            "--target",
            "ArchSigLoweringLaw.arity_preserved",
            "--snapshot",
            "drifted_single",
        ],
    )?;
    assert_eq!(slv.exit_code, 0, "stdout={}", slv.stdout);
    let slv_env = parse_envelope(&slv)?;
    assert_eq!(str_field(&slv_env, "verdict")?, "established");
    assert!(!arr_field(&slv_env, "candidates")?.is_empty());
    let slv_scope = field(&slv_env, "proof_scope")?;
    assert_eq!(
        field(slv_scope, "reevaluation_verified")?.value,
        archsig_common::json::JValue::Bool(true)
    );
    let handle = str_field(&slv_env, "handle")?;

    let reeval = run_bin(&ws, &["verify", "--on", &format!("{handle}#0")])?;
    assert_eq!(reeval.exit_code, 0, "stdout={}", reeval.stdout);
    let reeval_env = parse_envelope(&reeval)?;
    assert_eq!(str_field(&reeval_env, "verdict")?, "established");

    // 4. 非循環性: 自己検査結果の識別子を入力事実へ再投入する循環を conclusion_injection (exit 65) で拒否
    let ws_circ = TempWs::new("self_model_circular")?;
    let circ_schema = r#"
schema CircularSelfModel version 1 {
  entity LoweringStep "circular self-check injection" {
    is_established: Bool "forbidden self-check verdict injected into input";
  }
}
"#;
    let circ_law = r#"
law CircularLaw using CircularSelfModel {
  invariant required self_ok(r: LoweringStep) {
    r.is_established
  }
}
"#;
    let circ_map = r#"
archmap CircularMap using CircularSelfModel {
  origin compiler_src observed via static_analysis @ "src/main.rs:1-1";
  snapshot v0 by compiler_src {
    subject s0: LoweringStep { is_established = true; }
  }
}
"#;
    ws_circ.setup_ws(circ_schema, circ_law, circ_map)?;
    let circ_out = run_bin(&ws_circ, &["verify"])?;
    assert_eq!(circ_out.exit_code, 65, "stdout={}", circ_out.stdout);
    let circ_env = parse_envelope(&circ_out)?;
    assert_eq!(str_field(&circ_env, "verdict")?, "invalid");
    assert!(
        circ_out.stdout.contains("conclusion_injection"),
        "stdout={}",
        circ_out.stdout
    );
    Ok(())
}
