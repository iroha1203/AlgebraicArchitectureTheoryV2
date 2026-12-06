//! SHIGURE 第23章 §23.4（`shigure hankel_realization` / `shigure_hankel_realization`）実バイナリ CLI E2E 統合テスト。

use crate::common::cli::{BinaryRun, arr, bin, get, num, run_binary, s, workdir};
use archsig_common::json::{JNode, JValue, parse};
use archsig_input::definition::check_definitions;
use std::path::{Path, PathBuf};

const CH23_ATOMS_JSON: &str = r#"{
  "format": "archsig.atom-definition/1",
  "semantics": "archsig/0.6.0",
  "vocabularies": [
    {
      "semantics": "archsig/0.6.0",
      "namespace": "Ch23Cli",
      "version": "1",
      "dependencies": [],
      "declarations": [
        {
          "kind": "entity",
          "name": "Ch23Cli.Mod",
          "meaning": "Chapter 23 CLI test entity.",
          "parameters": [],
          "fields": [
            { "name": "coeff", "type": "Q", "meaning": "Observed parameter." }
          ],
          "alignments": []
        }
      ]
    }
  ]
}"#;

fn bool_val(node: &JNode) -> bool {
    match &node.value {
        JValue::Bool(b) => *b,
        other => panic!("expected bool, got {other:?}"),
    }
}

fn path<'a>(mut node: &'a JNode, keys: &[&str]) -> &'a JNode {
    for &k in keys {
        if let Ok(idx) = k.parse::<usize>()
            && matches!(node.value, JValue::Arr(_))
        {
            node = &arr(node)[idx];
        } else {
            node = get(node, k);
        }
    }
    node
}

fn setup_workspace(name: &str, law_body: &str) -> (PathBuf, PathBuf, PathBuf, PathBuf) {
    let dir = workdir(name);
    let defs = check_definitions(&[("def0", CH23_ATOMS_JSON.as_bytes())]).unwrap();
    let digest = defs.vocabularies()["Ch23Cli"].digest.clone();
    let def_path = dir.join("ch23.atoms.json");
    let law_path = dir.join("ch23.law");
    let map_path = dir.join("ch23.archmap.json");
    std::fs::write(&def_path, CH23_ATOMS_JSON).unwrap();
    let law = format!(
        "law \"archsig.law/2\" semantics \"archsig/0.6.0\";\nreading Ch23R {{\n  use vocabulary Ch23Cli version \"1\" digest \"{digest}\";\n{law_body}\n}}\n"
    );
    std::fs::write(&law_path, law).unwrap();
    let map = format!(
        r#"{{
  "format": "archsig.archmap/2",
  "semantics": "archsig/0.6.0",
  "vocabularies": [{{"namespace":"Ch23Cli","version":"1","digest":"{digest}"}}],
  "sources": [{{"id":"s1","uri":"file://mod.rs","revision":"r1","digest":"sha256:0000000000000000000000000000000000000000000000000000000000000023"}}],
  "origins": [
    {{"id":"o_sa","mode":"observed","method":"ast","kind":"static_analysis","locations":[{{"source":"s1","path":"src/mod.rs","span":[1,10]}}]}}
  ],
  "snapshots": [{{
    "id": "snap1",
    "origin": "o_sa",
    "subjects": [{{"id":"m1","type":"Ch23Cli.Mod","origin":"o_sa"}}],
    "atoms": [
      {{"id":"a_coeff","subject":"m1","field":"Ch23Cli.Mod.coeff","value":["2","1"],"origin":"o_sa"}}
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
    let res = run_binary(dir, &args);
    let json = parse(res.stdout.as_bytes()).unwrap_or_else(|e| {
        panic!(
            "invalid JSON ({e:?}), code={}, stderr={}, stdout={}",
            res.code, res.stderr, res.stdout
        )
    });
    (res, json)
}

fn first_shigure(json: &JNode) -> &JNode {
    path(json, &["answers", "0", "outputs", "shigure"])
}

#[test]
fn cli_ch23_thm_23_10_positive_q_fp3_z_and_observed_coord() {
    for (tag, dom, e2_val) in [
        ("q", "Q", "observed Ch23Cli.Mod.coeff"),
        ("fp3", "Fp(3)", "2"),
        ("z", "Z", "2"),
    ] {
        let body = format!(
            r#"  shigure hankel_realization Syn_{tag} {{
    domain {dom};
    origin static_analysis "src/mod.rs";
    sort S {{ state_dim 1; input_dim 1; output_dim 1; }}
    op e : S -> S;
    hankel_table {{
      entry [] : S -> S = [[1]];
      entry [e] : S -> S = [[{e2_val}]];
    }}
  }}"#
        );
        let (dir, def, law, map) = setup_workspace(&format!("ch23_pos_{tag}"), &body);
        let ask = if tag == "q" {
            format!("s=shigure_hankel_realization(Ch23R.Syn_{tag}, snapshot=snap1)")
        } else {
            format!("s=shigure_hankel_realization(Ch23R.Syn_{tag})")
        };
        let (res, json) = run_cli(&dir, &def, &law, &map, &[&ask], &[]);
        assert_eq!(res.code, 0, "tag={tag}: {}", res.stderr);
        let shig = first_shigure(&json);
        assert_eq!(s(path(shig, &["verdict"])), "established");
        let syn = path(shig, &["hankel_realization", "synthesis"]);
        assert!(bool_val(path(syn, &["condition1_satisfied"])));
        assert!(bool_val(path(syn, &["condition2_satisfied"])));
        assert!(bool_val(path(syn, &["condition3_satisfied"])));
        assert!(bool_val(path(syn, &["reevaluation", "matched"])));
        assert_eq!(
            s(path(syn, &["reconstructed_ops", "0", "matrix", "0", "0"])),
            "2"
        );
    }
}

#[test]
fn cli_ch23_thm_23_10_refutes_cond1_cond2_cond3_independently() {
    // Cond 1 violated: rank(H_S) = 1 != state_dim 2
    let body_c1 = r#"  shigure hankel_realization RefC1 {
    domain Q;
    origin static_analysis "src/mod.rs";
    sort S { state_dim 2; input_dim 1; output_dim 1; }
    op e : S -> S;
    hankel_table {
      entry [] : S -> S = [[1]];
      entry [e] : S -> S = [[1]];
      entry [e, e] : S -> S = [[1]];
      entry [e, e, e] : S -> S = [[1]];
    }
  }"#;
    let (d1, def1, law1, map1) = setup_workspace("ch23_ref_c1", body_c1);
    let (r1, j1) = run_cli(
        &d1,
        &def1,
        &law1,
        &map1,
        &["x=shigure_hankel_realization(Ch23R.RefC1)"],
        &[],
    );
    assert_eq!(r1.code, 1, "{}", r1.stderr);
    let syn1 = path(first_shigure(&j1), &["hankel_realization", "synthesis"]);
    assert!(!bool_val(path(syn1, &["condition1_satisfied"])));

    // Cond 2 violated: diag(1,0) vs diag(0,1)
    let body_c2 = r#"  shigure hankel_realization RefC2 {
    domain Q;
    origin static_analysis "src/mod.rs";
    sort S { state_dim 1; input_dim 2; output_dim 2; }
    op e : S -> S;
    hankel_table {
      entry [] : S -> S = [[1, 0], [0, 0]];
      entry [e] : S -> S = [[0, 0], [0, 1]];
    }
  }"#;
    let (d2, def2, law2, map2) = setup_workspace("ch23_ref_c2", body_c2);
    let (r2, j2) = run_cli(
        &d2,
        &def2,
        &law2,
        &map2,
        &["x=shigure_hankel_realization(Ch23R.RefC2)"],
        &[],
    );
    assert_eq!(r2.code, 1, "{}", r2.stderr);
    let syn2 = path(first_shigure(&j2), &["hankel_realization", "synthesis"]);
    assert!(bool_val(path(syn2, &["condition1_satisfied"])));
    assert!(!bool_val(path(syn2, &["condition2_satisfied"])));

    // Cond 3 violated: T_e = 0 unsatisfied since T_e = [[1]]
    let body_c3 = r#"  shigure hankel_realization RefC3 {
    domain Q;
    origin static_analysis "src/mod.rs";
    sort S { state_dim 1; input_dim 1; output_dim 1; }
    op e : S -> S;
    law l_zero : state S -> S : [e] = 0;
    hankel_table {
      entry [] : S -> S = [[1]];
      entry [e] : S -> S = [[1]];
    }
  }"#;
    let (d3, def3, law3, map3) = setup_workspace("ch23_ref_c3", body_c3);
    let (r3, j3) = run_cli(
        &d3,
        &def3,
        &law3,
        &map3,
        &["x=shigure_hankel_realization(Ch23R.RefC3)"],
        &[],
    );
    assert_eq!(r3.code, 1, "{}", r3.stderr);
    let syn3 = path(first_shigure(&j3), &["hankel_realization", "synthesis"]);
    assert!(bool_val(path(syn3, &["condition1_satisfied"])));
    assert!(bool_val(path(syn3, &["condition2_satisfied"])));
    assert!(!bool_val(path(syn3, &["condition3_satisfied"])));
}

#[test]
fn cli_ch23_thm_23_9_iso_and_ex_23_11_sharpness_n2_n3() {
    let body_iso = r#"  shigure hankel_realization IsoQ {
    domain Q;
    origin static_analysis "src/mod.rs";
    sort S { state_dim 2; input_dim 1; output_dim 1; }
    op e : S -> S;
    compare_realizations {
      left {
        input S = [[1], [0]];
        output S = [[0, 1]];
        op_matrix e = [[0, 1], [1, 0]];
      }
      right {
        input S = [[1], [2]];
        output S = [[-2, 1]];
        op_matrix e = [[-2, 1], [-3, 2]];
      }
    }
  }"#;
    let (dir, def, law, map) = setup_workspace("ch23_iso_pos", body_iso);
    let (res, json) = run_cli(
        &dir,
        &def,
        &law,
        &map,
        &["c=shigure_hankel_realization(Ch23R.IsoQ)"],
        &[],
    );
    assert_eq!(res.code, 0, "{}", res.stderr);
    let cmp = path(first_shigure(&json), &["hankel_realization", "comparison"]);
    assert!(bool_val(path(cmp, &["isomorphic"])));
    assert!(bool_val(path(cmp, &["reevaluation", "matched"])));
    assert_eq!(
        s(path(cmp, &["isomorphisms", "0", "phi_matrix", "1", "0"])),
        "2"
    );

    // Ex 23.11 for N = 2 (bound = 3, sep length = 3) and N = 3 (bound = 5, sep length = 5)
    for n in [2usize, 3] {
        let mut i_rows = Vec::new();
        let mut o_row = Vec::new();
        let mut t0_rows = Vec::new();
        let mut t1_rows = Vec::new();
        for r in 0..n {
            i_rows.push(if r == 0 { "[1]" } else { "[0]" });
            o_row.push(if r + 1 == n { "1" } else { "0" });
            let mut r0 = vec!["0"; n];
            let mut r1 = vec!["0"; n];
            if r > 0 {
                r0[r - 1] = "1";
                r1[r - 1] = "1";
            } else {
                r1[n - 1] = "1";
            }
            t0_rows.push(format!("[{}]", r0.join(", ")));
            t1_rows.push(format!("[{}]", r1.join(", ")));
        }
        let body_ex = format!(
            r#"  shigure hankel_realization Ex2311_{n} {{
    domain Q;
    origin static_analysis "src/mod.rs";
    sort S {{ state_dim {n}; input_dim 1; output_dim 1; }}
    op e : S -> S;
    compare_realizations {{
      left {{
        input S = [{i_str}];
        output S = [[{o_str}]];
        op_matrix e = [{t0_str}];
      }}
      right {{
        input S = [{i_str}];
        output S = [[{o_str}]];
        op_matrix e = [{t1_str}];
      }}
    }}
  }}"#,
            i_str = i_rows.join(", "),
            o_str = o_row.join(", "),
            t0_str = t0_rows.join(", "),
            t1_str = t1_rows.join(", "),
        );
        let (de, defe, lawe, mape) = setup_workspace(&format!("ch23_ex2311_n{n}"), &body_ex);
        let ask = format!("c=shigure_hankel_realization(Ch23R.Ex2311_{n})");
        let (re, je) = run_cli(&de, &defe, &lawe, &mape, &[&ask], &[]);
        assert_eq!(re.code, 1, "n={n}: {}", re.stderr);
        let cmp_e = path(first_shigure(&je), &["hankel_realization", "comparison"]);
        assert!(!bool_val(path(cmp_e, &["isomorphic"])));
        assert_eq!(
            num(path(cmp_e, &["word_bound_2n_minus_1"])),
            (2 * n - 1) as u64
        );
        assert_eq!(
            num(path(cmp_e, &["agrees_up_to_length"])),
            (2 * n - 2) as u64
        );
        assert_eq!(
            num(path(cmp_e, &["shortest_separating_word", "length"])),
            (2 * n - 1) as u64
        );
    }
}

#[test]
fn cli_ch23_lem_23_8_z_counterexample_unobserved_nonlinear_limits_modes_and_exit_65() {
    // Lemma 23.8: Z with o = [[2]]
    let body_lem = r#"  shigure hankel_realization Lem238 {
    domain Z;
    origin static_analysis "src/mod.rs";
    sort S { state_dim 1; input_dim 1; output_dim 1; }
    minimality_check {
      input S = [[1]];
      output S = [[2]];
    }
  }"#;
    let (dl, defl, lawl, mapl) = setup_workspace("ch23_lem238", body_lem);
    let (rl, jl) = run_cli(
        &dl,
        &defl,
        &lawl,
        &mapl,
        &["m=shigure_hankel_realization(Ch23R.Lem238)"],
        &[],
    );
    assert_eq!(rl.code, 1, "{}", rl.stderr);
    let min_l = path(first_shigure(&jl), &["hankel_realization", "minimality"]);
    assert!(!bool_val(path(min_l, &["all_minimal"])));
    assert!(bool_val(path(
        min_l,
        &["per_sort", "0", "observability_injective"]
    )));
    assert!(!bool_val(path(
        min_l,
        &["per_sort", "0", "dual_observability_surjective"]
    )));
    assert_eq!(
        s(path(
            min_l,
            &["per_sort", "0", "observability_cokernel_torsion", "0"]
        )),
        "2"
    );

    // Missing table entry -> exit 2 + needed($u)
    let body_miss = r#"  shigure hankel_realization MissCase {
    domain Q;
    origin static_analysis "src/mod.rs";
    sort S { state_dim 1; input_dim 1; output_dim 1; }
    op e : S -> S;
    hankel_table {
      entry [] : S -> S = [[1]];
    }
  }"#;
    let (dm, defm, lawm, mapm) = setup_workspace("ch23_missing", body_miss);
    let r_miss = run_binary(
        &dm,
        &[
            "run",
            "--atom-definition",
            defm.to_str().unwrap(),
            "--law",
            lawm.to_str().unwrap(),
            "--archmap",
            mapm.to_str().unwrap(),
            "--ask",
            "u=shigure_hankel_realization(Ch23R.MissCase)",
            "--ask",
            "n=needed($u)",
        ],
    );
    assert_eq!(r_miss.code, 2, "{}", r_miss.stderr);
    let jm = parse(r_miss.stdout.as_bytes()).unwrap();
    assert_eq!(
        s(path(first_shigure(&jm), &["silence_reason", "code"])),
        "unobserved_dependency"
    );

    // nonlinear_out_of_scope -> exit 2
    let body_nl = r#"  shigure hankel_realization NlCase {
    origin static_analysis "src/mod.rs";
    nonlinear_out_of_scope;
    sort S { state_dim 1; input_dim 1; output_dim 1; }
  }"#;
    let (dnl, defnl, lawnl, mapnl) = setup_workspace("ch23_nl", body_nl);
    let (r_nl, j_nl) = run_cli(
        &dnl,
        &defnl,
        &lawnl,
        &mapnl,
        &["u=shigure_hankel_realization(Ch23R.NlCase)"],
        &[],
    );
    assert_eq!(r_nl.code, 2, "{}", r_nl.stderr);
    assert_eq!(
        s(path(first_shigure(&j_nl), &["silence_reason", "code"])),
        "applicability_condition_not_met"
    );

    // Limits + --jobs 1 vs --jobs 4 + --detail concise + --format human + inspect
    let body_ok = r#"  shigure hankel_realization OkCase {
    domain Q;
    origin static_analysis "src/mod.rs";
    sort S { state_dim 1; input_dim 2; output_dim 1; }
    op e : S -> S;
    hankel_table {
      entry [] : S -> S = [[1, 0]];
      entry [e] : S -> S = [[2, 0]];
    }
  }"#;
    let (d_ok, def_ok, law_ok, map_ok) = setup_workspace("ch23_modes", body_ok);
    let (r_lim_w, j_lim_w) = run_cli(
        &d_ok,
        &def_ok,
        &law_ok,
        &map_ok,
        &["u=shigure_hankel_realization(Ch23R.OkCase)"],
        &["--shigure-limit", "max_hankel_words=1"],
    );
    assert_eq!(r_lim_w.code, 2);
    assert_eq!(
        s(path(first_shigure(&j_lim_w), &["silence_reason", "code"])),
        "resource_limit_exceeded"
    );

    let (r_lim_d, j_lim_d) = run_cli(
        &d_ok,
        &def_ok,
        &law_ok,
        &map_ok,
        &["u=shigure_hankel_realization(Ch23R.OkCase)"],
        &["--shigure-limit", "max_hankel_dim=1"],
    );
    assert_eq!(r_lim_d.code, 2);
    assert_eq!(
        s(path(first_shigure(&j_lim_d), &["silence_reason", "code"])),
        "resource_limit_exceeded"
    );

    let (r_j1, _) = run_cli(
        &d_ok,
        &def_ok,
        &law_ok,
        &map_ok,
        &["u=shigure_hankel_realization(Ch23R.OkCase)"],
        &["--jobs", "1"],
    );
    let (r_j4, _) = run_cli(
        &d_ok,
        &def_ok,
        &law_ok,
        &map_ok,
        &["u=shigure_hankel_realization(Ch23R.OkCase)"],
        &["--jobs", "4"],
    );
    assert_eq!(r_j1.code, 0);
    assert_eq!(r_j1.stdout, r_j4.stdout);

    let r_concise = run_binary(
        &d_ok,
        &[
            "run",
            "--atom-definition",
            def_ok.to_str().unwrap(),
            "--law",
            law_ok.to_str().unwrap(),
            "--archmap",
            map_ok.to_str().unwrap(),
            "--ask",
            "u=shigure_hankel_realization(Ch23R.OkCase)",
            "--detail",
            "concise",
        ],
    );
    assert_eq!(r_concise.code, 0);

    let out_human = bin()
        .args([
            "run",
            "--atom-definition",
            def_ok.to_str().unwrap(),
            "--law",
            law_ok.to_str().unwrap(),
            "--archmap",
            map_ok.to_str().unwrap(),
            "--ask",
            "u=shigure_hankel_realization(Ch23R.OkCase)",
            "--format",
            "human",
        ])
        .output()
        .unwrap();
    assert_eq!(out_human.status.code(), Some(0));
    let human_stdout = String::from_utf8_lossy(&out_human.stdout);
    assert!(
        human_stdout.contains("hankel_realization"),
        "{human_stdout}"
    );

    let r_insp = run_binary(
        &d_ok,
        &[
            "inspect",
            "--atom-definition",
            def_ok.to_str().unwrap(),
            "--law",
            law_ok.to_str().unwrap(),
        ],
    );
    assert_eq!(r_insp.code, 0);
    let insp_json = parse(r_insp.stdout.as_bytes()).unwrap();
    assert_eq!(
        s(path(
            &insp_json,
            &["shigure_declarations", "hankel_realization_tasks", "0"]
        )),
        "Ch23R.OkCase"
    );

    // Exit 65 rejections: forbidden keyword, composition order mismatch, dim mismatch, dup path
    for (tag, bad_body) in [
        (
            "forbidden",
            r#"  shigure hankel_realization B1 { domain Q; origin static_analysis "a.rs"; sort S { state_dim 1; input_dim 1; output_dim 1; hankel_rank 1; } }"#,
        ),
        (
            "order",
            r#"  shigure hankel_realization B1 { domain Q; origin static_analysis "a.rs"; sort S { state_dim 1; input_dim 1; output_dim 1; } sort T { state_dim 1; input_dim 1; output_dim 1; } op f : S -> T; op g : T -> S; hankel_table { entry [f, g] : S -> S = [[1]]; } }"#,
        ),
        (
            "dim",
            r#"  shigure hankel_realization B1 { domain Q; origin static_analysis "a.rs"; sort S { state_dim 1; input_dim 1; output_dim 2; } hankel_table { entry [] : S -> S = [[1]]; } }"#,
        ),
        (
            "dup",
            r#"  shigure hankel_realization B1 { domain Q; origin static_analysis "a.rs"; sort S { state_dim 1; input_dim 1; output_dim 1; } hankel_table { entry [] : S -> S = [[1]]; entry [] : S -> S = [[2]]; } }"#,
        ),
    ] {
        let (bd, bdef, blaw, bmap) = setup_workspace(&format!("ch23_bad_{tag}"), bad_body);
        let r_bad = run_binary(
            &bd,
            &[
                "run",
                "--atom-definition",
                bdef.to_str().unwrap(),
                "--law",
                blaw.to_str().unwrap(),
                "--archmap",
                bmap.to_str().unwrap(),
                "--ask",
                "x=shigure_hankel_realization(Ch23R.B1)",
            ],
        );
        assert_eq!(r_bad.code, 65, "tag={tag}: {}", r_bad.stderr);
    }
}
