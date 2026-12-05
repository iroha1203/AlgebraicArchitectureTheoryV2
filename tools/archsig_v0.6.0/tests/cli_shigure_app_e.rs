//! SHIGURE 付録 E（`shigure migration_plan` / `shigure_migration_plan`）実バイナリ CLI E2E 統合テスト。

use crate::common::cli::{BinaryRun, arr, get, num, run_binary, s, workdir};
use archsig_common::json::{JNode, JValue, parse};
use archsig_input::definition::check_definitions;
use std::path::{Path, PathBuf};

const APP_E_ATOMS_JSON: &str = r#"{
  "format": "archsig.atom-definition/1",
  "semantics": "archsig/0.6.0",
  "vocabularies": [
    {
      "semantics": "archsig/0.6.0",
      "namespace": "AppECli",
      "version": "1",
      "dependencies": [],
      "declarations": [
        {
          "kind": "entity",
          "name": "AppECli.Node",
          "meaning": "Appendix E CLI test entity.",
          "parameters": [],
          "fields": [
            { "name": "tier", "type": "Z", "meaning": "Observed integer value." },
            { "name": "unobserved_cap", "type": "Z", "meaning": "Unobserved capacity." }
          ],
          "alignments": []
        }
      ]
    }
  ]
}"#;

fn setup_workspace(name: &str, law_body: &str) -> (PathBuf, PathBuf, PathBuf, PathBuf) {
    let dir = workdir(name);
    let defs = check_definitions(&[("def0", APP_E_ATOMS_JSON.as_bytes())]).unwrap();
    let digest = defs.vocabularies()["AppECli"].digest.clone();
    let def_path = dir.join("app_e.atoms.json");
    let law_path = dir.join("app_e.law");
    let map_path = dir.join("app_e.archmap.json");
    std::fs::write(&def_path, APP_E_ATOMS_JSON).unwrap();
    let law = format!(
        "law \"archsig.law/2\" semantics \"archsig/0.6.0\";\nreading AppECliR {{\n  use vocabulary AppECli version \"1\" digest \"{digest}\";\n{law_body}\n}}\n"
    );
    std::fs::write(&law_path, law).unwrap();
    let map = format!(
        r#"{{
  "format": "archsig.archmap/2",
  "semantics": "archsig/0.6.0",
  "vocabularies": [{{"namespace":"AppECli","version":"1","digest":"{digest}"}}],
  "sources": [{{"id":"s1","uri":"file://svc.rs","revision":"r1","digest":"sha256:0000000000000000000000000000000000000000000000000000000000000003"}}],
  "origins": [
    {{"id":"o_sa","mode":"observed","method":"ast","kind":"static_analysis","locations":[{{"source":"s1","path":"src/svc.rs","span":[1,10]}}]}},
    {{"id":"o_rt","mode":"observed","method":"probe","kind":"runtime_observation","locations":[{{"source":"s1","path":"src/rt.rs","span":[1,10]}}]}}
  ],
  "snapshots": [{{
    "id": "snap1",
    "origin": "o_sa",
    "subjects": [{{"id":"n1","type":"AppECli.Node","origin":"o_sa"}}],
    "atoms": [
      {{"id":"a_tier","subject":"n1","field":"AppECli.Node.tier","value":"1","origin":"o_rt"}}
    ]
  }}]
}}"#
    );
    std::fs::write(&map_path, map).unwrap();
    (dir, def_path, law_path, map_path)
}

fn run_cli(
    dir: &Path,
    def: &Path,
    law: &Path,
    map: &Path,
    asks: &[&str],
    extra: &[&str],
) -> (BinaryRun, JNode) {
    let mut args = vec![
        "run",
        "--atom-definition",
        def.to_str().unwrap(),
        "--law",
        law.to_str().unwrap(),
        "--archmap",
        map.to_str().unwrap(),
        "--detail",
        "full",
    ];
    for a in asks {
        args.push("--ask");
        args.push(a);
    }
    args.extend_from_slice(extra);
    let out = run_binary(dir, &args);
    let parsed = parse(out.stdout.as_bytes()).expect("stdout must be valid json");
    (out, parsed)
}

fn answer_shigure<'a>(summary: &'a JNode, id: &str) -> &'a JNode {
    for ans in arr(get(summary, "answers")) {
        if s(get(ans, "id")) == id {
            return get(get(ans, "outputs"), "shigure");
        }
    }
    panic!("missing answer for `{id}`");
}

#[test]
fn cli_shigure_migration_plan_end_to_end_and_jobs_determinism() {
    let law_body = r#"
  shigure migration_plan CaseBridge {
    domain Z;
    origin static_analysis "src/svc.rs";
    coord tier observed AppECli.Node.tier;
    named_bridges {
      vertices [v0, v1, v2, v3];
      edge e01 between v0, v1;
      edge e12 between v1, v2;
      edge e23 between v2, v3;
      max_width 2;
      bridge_budget 1;
      fixed_stages [[v0], [v1], [v2], [v3]];
    }
  }

  shigure migration_plan CaseGraphTree {
    domain Q;
    origin static_analysis "src/svc.rs";
    state_graph {
      state s0 resource 1;
      state s1 resource 2;
      state s2 resource 2;
      state s3 resource 1;
      edge e01 from s0 to s1 cost 1 width 1;
      edge z12 from s1 to s2 cost 0 width 1;
      edge z21 from s2 to s1 cost 0 width 1;
      edge e23 from s2 to s3 cost 2 width 1;
      start s0;
      goal s3;
      max_width 1;
    }
    tree_groupoid {
      steps 1;
      var a domain [idA, swA];
      var e1 domain [f, g];
      var b domain [idB];
      relation r on [a, e1] tuples [[idA, f], [swA, g]];
      cost_fn c on [e1] default 9 {
        entry [f] cost 2;
        entry [g] cost 2;
      }
      bag b0 vars [a, e1];
      bag b1 vars [e1, b];
      tree_edge b0 -- b1;
      groupoid {
        state_iso idA from A to A;
        state_iso swA from A to A;
        state_iso idB from B to B;
        state_identity A = idA;
        state_identity B = idB;
        state_compose idA * idA = idA;
        state_compose idA * swA = swA;
        state_compose swA * idA = swA;
        state_compose swA * swA = idA;
        state_compose idB * idB = idB;
        step_vars [e1];
        conn_vars [];
        alpha_var a;
        beta_var b;
        step_mor idf from f to f src_iso idA dst_iso idB;
        step_mor idg from g to g src_iso idA dst_iso idB;
        step_mor flip_fg from f to g src_iso swA dst_iso idB;
        step_mor flip_gf from g to f src_iso swA dst_iso idB;
        step_identity f = idf;
        step_identity g = idg;
        step_compose idf * idf = idf;
        step_compose idf * flip_gf = flip_gf;
        step_compose flip_fg * idf = flip_fg;
        step_compose flip_gf * flip_fg = idf;
        step_compose idg * idg = idg;
        step_compose idg * flip_fg = flip_fg;
        step_compose flip_gf * idg = flip_gf;
        step_compose flip_fg * flip_gf = idg;
      }
    }
  }
"#;
    let (dir, def, law, map) = setup_workspace("cli_app_e_e2e", law_body);
    let (out1, sum1) = run_cli(
        &dir,
        &def,
        &law,
        &map,
        &[
            "a=shigure_migration_plan(AppECliR.CaseBridge, snapshot=snap1)",
            "b=shigure_migration_plan(AppECliR.CaseGraphTree)",
        ],
        &["--jobs", "1"],
    );
    assert_eq!(out1.code, 0, "stderr={}", out1.stderr);
    assert_eq!(s(get(&sum1, "status")), "complete");

    let mp_a = get(answer_shigure(&sum1, "a"), "migration_plan");
    let nb = get(mp_a, "named_bridges");
    assert_eq!(num(get(nb, "min_peak_bridges")), 1);
    assert_eq!(num(get(nb, "min_required_width")), 1);
    assert_eq!(get(nb, "reeval_verified").value, JValue::Bool(true));

    let mp_b = get(answer_shigure(&sum1, "b"), "migration_plan");
    let sg = get(mp_b, "state_graph");
    assert_eq!(num(get(sg, "min_peak_resource")), 2);
    assert_eq!(s(get(sg, "min_total_cost")), "3");
    assert_eq!(
        get(get(sg, "optimal_word_graph"), "has_zero_cost_cycles").value,
        JValue::Bool(true)
    );
    let tg = get(mp_b, "tree_groupoid");
    assert_eq!(s(get(tg, "min_total_cost")), "2");
    assert_eq!(num(get(get(tg, "groupoid"), "morphism_count")), 4);

    let (out4, sum4) = run_cli(
        &dir,
        &def,
        &law,
        &map,
        &[
            "a=shigure_migration_plan(AppECliR.CaseBridge, snapshot=snap1)",
            "b=shigure_migration_plan(AppECliR.CaseGraphTree)",
        ],
        &["--jobs", "4"],
    );
    assert_eq!(out4.code, 0);
    assert_eq!(sum1, sum4);
}

#[test]
fn cli_shigure_migration_plan_needed_limits_scope_flags_and_rejections() {
    let law_body = r#"
  shigure migration_plan UnobsCap {
    domain Z;
    origin static_analysis "src/svc.rs";
    coord cap observed AppECli.Node.unobserved_cap;
    named_bridges {
      vertices [v0, v1];
      edge e0 between v0, v1;
      max_width 1;
    }
  }

  shigure migration_plan ThreeVerts {
    origin static_analysis "o";
    named_bridges {
      vertices [v0, v1, v2];
      edge e0 between v0, v1;
      max_width 1;
    }
  }

  shigure migration_plan ThreeStates {
    origin static_analysis "o";
    state_graph {
      state s0 resource 0;
      state s1 resource 0;
      state s2 resource 0;
      start s0;
      goal s2;
      max_width 1;
    }
  }

  shigure migration_plan ThreeTuples {
    origin static_analysis "o";
    tree_groupoid {
      steps 0;
      var x domain [a, b, c];
      bag b0 vars [x];
    }
  }

  shigure migration_plan Unbounded {
    origin static_analysis "o";
    unbounded_paths;
  }

  shigure migration_plan Infinite {
    origin static_analysis "o";
    infinite_candidates;
  }
"#;
    let (dir, def, law, map) = setup_workspace("cli_app_e_bounds", law_body);

    // 1. needed($u) が未観測座標を報告すること
    let (out_u, sum_u) = run_cli(
        &dir,
        &def,
        &law,
        &map,
        &[
            "u=shigure_migration_plan(AppECliR.UnobsCap, snapshot=snap1)",
            "n=needed($u)",
        ],
        &[],
    );
    assert_eq!(out_u.code, 2);
    let u_shig = answer_shigure(&sum_u, "u");
    assert_eq!(s(get(u_shig, "verdict")), "undetermined");
    assert_eq!(
        s(get(get(u_shig, "silence_reason"), "code")),
        "unobserved_dependency"
    );

    // 2. 新設 3 shigure-limit キーが exit 2 / resource_limit_exceeded を返すこと
    let (out_lim, sum_lim) = run_cli(
        &dir,
        &def,
        &law,
        &map,
        &[
            "lv=shigure_migration_plan(AppECliR.ThreeVerts)",
            "ls=shigure_migration_plan(AppECliR.ThreeStates)",
            "lt=shigure_migration_plan(AppECliR.ThreeTuples)",
        ],
        &[
            "--shigure-limit",
            "max_migration_vertices=2",
            "--shigure-limit",
            "max_migration_states=2",
            "--shigure-limit",
            "max_treewidth_bag_tuples=2",
        ],
    );
    assert_eq!(out_lim.code, 2);
    for (req, key) in [
        ("lv", "max_migration_vertices"),
        ("ls", "max_migration_states"),
        ("lt", "max_treewidth_bag_tuples"),
    ] {
        let sr = get(answer_shigure(&sum_lim, req), "silence_reason");
        assert_eq!(s(get(sr, "code")), "resource_limit_exceeded");
        assert_eq!(s(get(sr, "limit_name")), key);
    }

    // 3. 問題 E.1 の無限・無界指定は exit 2
    let (out_e1, sum_e1) = run_cli(
        &dir,
        &def,
        &law,
        &map,
        &[
            "unb=shigure_migration_plan(AppECliR.Unbounded)",
            "inf=shigure_migration_plan(AppECliR.Infinite)",
        ],
        &[],
    );
    assert_eq!(out_e1.code, 2);
    assert_eq!(
        s(get(
            get(answer_shigure(&sum_e1, "unb"), "silence_reason"),
            "code"
        )),
        "unbounded_search_out_of_scope"
    );
    assert_eq!(
        s(get(
            get(answer_shigure(&sum_e1, "inf"), "silence_reason"),
            "code"
        )),
        "finite_enumeration_out_of_scope"
    );

    // 4. 負ケース（負費用・幅 0・不正頂点参照・running-intersection 違反・結論注入）が exit 65 で拒否される
    for (tag, ask, body) in [
        (
            "concl",
            "x=shigure_migration_plan(Bad.min_peak_bridges)",
            "shigure migration_plan min_peak_bridges { origin static_analysis \"o\"; unbounded_paths; }",
        ),
        (
            "concl_opt_stages",
            "x=shigure_migration_plan(Bad.optimal_stages)",
            "shigure migration_plan optimal_stages { origin static_analysis \"o\"; unbounded_paths; }",
        ),
        (
            "negcost",
            "x=shigure_migration_plan(Bad.NegCost)",
            "shigure migration_plan NegCost { origin static_analysis \"o\"; state_graph { state s0 resource 0; state s1 resource 0; edge e from s0 to s1 cost -1 width 1; start s0; goal s1; max_width 1; } }",
        ),
        (
            "zerow",
            "x=shigure_migration_plan(Bad.ZeroW)",
            "shigure migration_plan ZeroW { origin static_analysis \"o\"; named_bridges { vertices [v0, v1]; edge e between v0, v1; max_width 0; } }",
        ),
        (
            "badv",
            "x=shigure_migration_plan(Bad.BadV)",
            "shigure migration_plan BadV { origin static_analysis \"o\"; named_bridges { vertices [v0]; edge e between v0, missing_v; max_width 1; } }",
        ),
        (
            "riviol",
            "x=shigure_migration_plan(Bad.RiViol)",
            "shigure migration_plan RiViol { origin static_analysis \"o\"; tree_groupoid { steps 1; var x domain [a]; var y domain [b]; bag b0 vars [x]; bag b1 vars [y]; bag b2 vars [x]; tree_edge b0 -- b1; tree_edge b1 -- b2; } }",
        ),
    ] {
        let (dir2, d2, l2, m2) = setup_workspace(&format!("cli_app_e_bad_{tag}"), body);
        let res = run_binary(
            &dir2,
            &[
                "run",
                "--atom-definition",
                d2.to_str().unwrap(),
                "--law",
                l2.to_str().unwrap(),
                "--archmap",
                m2.to_str().unwrap(),
                "--ask",
                ask,
            ],
        );
        assert_eq!(
            res.code, 65,
            "expected exit 65 for {tag}, got {}, stderr={}",
            res.code, res.stderr
        );
    }
}
