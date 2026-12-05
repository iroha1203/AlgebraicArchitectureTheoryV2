//! SHIGURE 第20章後半（`shigure visibility` / `shigure_visibility`）実バイナリ CLI E2E 統合テスト。

use crate::common::cli::{BinaryRun, arr, get, run_binary, s, workdir};
use archsig_common::json::{JNode, JValue, parse};
use archsig_input::definition::check_definitions;
use std::path::{Path, PathBuf};

const CH20_ATOMS_JSON: &str = r#"{
  "format": "archsig.atom-definition/1",
  "semantics": "archsig/0.6.0",
  "vocabularies": [
    {
      "semantics": "archsig/0.6.0",
      "namespace": "Ch20Cli",
      "version": "1",
      "dependencies": [],
      "declarations": [
        {
          "kind": "entity",
          "name": "Ch20Cli.Mod",
          "meaning": "Chapter 20 CLI test entity.",
          "parameters": [],
          "fields": [
            { "name": "port", "type": "Q", "meaning": "Observed rational value." },
            { "name": "hidden", "type": "Q", "meaning": "Unobserved rational slot." }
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

fn setup_workspace(name: &str, law_body: &str) -> (PathBuf, PathBuf, PathBuf, PathBuf) {
    let dir = workdir(name);
    let defs = check_definitions(&[("def0", CH20_ATOMS_JSON.as_bytes())]).unwrap();
    let digest = defs.vocabularies()["Ch20Cli"].digest.clone();
    let def_path = dir.join("ch20.atoms.json");
    let law_path = dir.join("ch20.law");
    let map_path = dir.join("ch20.archmap.json");
    std::fs::write(&def_path, CH20_ATOMS_JSON).unwrap();
    let law = format!(
        "law \"archsig.law/2\" semantics \"archsig/0.6.0\";\nreading Ch20R {{\n  use vocabulary Ch20Cli version \"1\" digest \"{digest}\";\n{law_body}\n}}\n"
    );
    std::fs::write(&law_path, law).unwrap();
    let map = format!(
        r#"{{
  "format": "archsig.archmap/2",
  "semantics": "archsig/0.6.0",
  "vocabularies": [{{"namespace":"Ch20Cli","version":"1","digest":"{digest}"}}],
  "sources": [{{"id":"s1","uri":"file://mod.rs","revision":"r1","digest":"sha256:0000000000000000000000000000000000000000000000000000000000000004"}}],
  "origins": [
    {{"id":"o_sa","mode":"observed","method":"ast","kind":"static_analysis","locations":[{{"source":"s1","path":"src/mod.rs","span":[1,10]}}]}},
    {{"id":"o_rt","mode":"observed","method":"probe","kind":"runtime_observation","locations":[{{"source":"s1","path":"src/rt.rs","span":[1,10]}}]}}
  ],
  "snapshots": [{{
    "id": "snap1",
    "origin": "o_sa",
    "subjects": [{{"id":"m1","type":"Ch20Cli.Mod","origin":"o_sa"}}],
    "atoms": [
      {{"id":"a_port","subject":"m1","field":"Ch20Cli.Mod.port","value":["1","1"],"origin":"o_rt"}}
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
fn cli_shigure_visibility_e2e_examples_and_jobs_determinism() {
    let law_body = r#"
  shigure visibility Ex20Z {
    domain Z;
    origin static_analysis "src/mod.rs";
    affine {
      coords [t];
      patch P {
        coords [t];
        base_point [0];
        direction_matrix [[1]];
        eval_matrix [[1]];
        eval_offset [0];
        pub_matrix [[2]];
      }
    }
  }

  shigure visibility Ex23Q {
    domain Q;
    origin static_analysis "src/mod.rs";
    coord port observed Ch20Cli.Mod.port;
    affine {
      coords [x, y];
      patch P1 {
        coords [x, y];
        base_point [0, 0];
        direction_matrix [[1, 0], [0, 1]];
        eval_matrix [[1, 1]];
        eval_offset [0];
        pub_matrix [];
      }
      patch P2 {
        coords [x, y];
        base_point [0, 0];
        direction_matrix [[1, 0], [0, 1]];
        eval_matrix [[1, 1]];
        eval_offset [0];
        pub_matrix [];
      }
      shared_readout sum between P1, P2 on [x, y] {
        left P1 [[1, 1]];
        right P2 [[1, 1]];
      }
      candidate cand_x cost 3 origin runtime_observation "src/rt.rs"; {
        shared between P1, P2 on [x] {
          left P1 [[1]];
          right P2 [[1]];
        }
      }
      candidate cand_y cost 1 origin runtime_observation "src/rt.rs"; {
        shared between P1, P2 on [y] {
          left P1 [[1]];
          right P2 [[1]];
        }
      }
    }
  }

  shigure visibility TableCase {
    domain Q;
    origin static_analysis "src/mod.rs";
    finite_table {
      coords [x, y];
      patch P1 {
        coords [x];
        row a1 { values [0]; eval [A]; ok true; pub [0]; }
        row a2 { values [1]; eval [B]; ok true; pub [0]; }
      }
      patch P2 {
        coords [y];
        row b1 { values [0]; eval [C]; ok true; pub [0]; }
      }
      candidate fix_p1 cost 1 origin runtime_observation "src/rt.rs"; {
        local P1 {
          row a1 -> [0];
          row a2 -> [1];
        }
      }
    }
  }
"#;
    let (dir, def, law, map) = setup_workspace("ch20_vis_e2e", law_body);
    let asks = &[
        "z=shigure_visibility(Ch20R.Ex20Z)",
        "q=shigure_visibility(Ch20R.Ex23Q, snapshot=snap1)",
        "t=shigure_visibility(Ch20R.TableCase)",
    ];
    let (run1, json1) = run_cli(&dir, &def, &law, &map, asks, &["--jobs", "1"]);
    assert_eq!(run1.code, 0, "stderr: {}", run1.stderr);
    assert_eq!(s(get(&json1, "status")), "complete");

    let sh_z = answer_shigure(&json1, "z");
    assert_eq!(s(get(sh_z, "verdict")), "established");
    let vis_z = get(sh_z, "visibility");
    let p_z = &arr(get(vis_z, "patches"))[0];
    assert!(bool_val(get(p_z, "locally_visible")));
    assert!(!bool_val(get(p_z, "ambient_z_extension_exists")));

    let sh_q = answer_shigure(&json1, "q");
    assert_eq!(s(get(sh_q, "verdict")), "established");
    let origins_q = arr(get(get(sh_q, "provenance"), "origins"));
    assert!(
        origins_q
            .iter()
            .any(|o| s(get(o, "origin_id")) == "src/rt.rs"
                && s(get(o, "kind")) == "runtime_observation"),
        "adopted candidate origin must appear in provenance.origins"
    );
    let vis_q = get(sh_q, "visibility");
    assert!(bool_val(get(vis_q, "initial_locally_visible")));
    assert!(!bool_val(get(vis_q, "initial_shared_faithful")));
    assert_eq!(
        s(get(
            &arr(get(vis_q, "min_cost_completions"))[0],
            "total_cost"
        )),
        "1"
    );

    let sh_t = answer_shigure(&json1, "t");
    assert_eq!(s(get(sh_t, "verdict")), "established");
    let origins_t = arr(get(get(sh_t, "provenance"), "origins"));
    assert!(
        origins_t
            .iter()
            .any(|o| s(get(o, "origin_id")) == "src/rt.rs"
                && s(get(o, "kind")) == "runtime_observation"),
        "adopted TableCase candidate origin must appear in provenance.origins"
    );

    let (run4, _) = run_cli(&dir, &def, &law, &map, asks, &["--jobs", "4"]);
    assert_eq!(run4.code, 0);
    assert_eq!(run1.stdout, run4.stdout);
}

#[test]
fn cli_shigure_visibility_refuted_needed_limits_and_rejections() {
    let law_body = r#"
  shigure visibility Ex27Impossible {
    domain Q;
    origin static_analysis "src/mod.rs";
    affine {
      coords [x, y];
      patch P {
        coords [x, y];
        base_point [0, 0];
        direction_matrix [[1, 0], [0, 1]];
        eval_matrix [[0, 1]];
        eval_offset [0];
        pub_matrix [[1, 0]];
      }
      candidate useless cost 1 origin runtime_observation "src/rt.rs"; {
        local P [[2, 0]];
      }
    }
  }

  shigure visibility EmptyFiZ {
    domain Z;
    origin static_analysis "src/mod.rs";
    affine {
      coords [x];
      patch P1 {
        coords [x];
        base_point [0];
        direction_matrix [[1]];
        eval_matrix [[1]];
        eval_offset [0];
        pub_matrix [[1]];
      }
      patch P2 {
        coords [x];
        base_point [0];
        direction_matrix [[1]];
        eval_matrix [[2]];
        eval_offset [1];
        pub_matrix [[2]];
      }
    }
  }

  shigure visibility ThreeCands {
    domain Q;
    origin static_analysis "src/mod.rs";
    affine {
      coords [x];
      patch P {
        coords [x];
        base_point [0];
        direction_matrix [[1]];
        eval_matrix [[1]];
        eval_offset [0];
        pub_matrix [];
      }
      candidate c1 cost 1 origin runtime_observation "src/rt.rs"; { local P [[1]]; }
      candidate c2 cost 2 origin runtime_observation "src/rt.rs"; { local P [[1]]; }
    }
  }

  shigure visibility NL {
    domain Q;
    origin static_analysis "src/mod.rs";
    nonlinear_out_of_scope;
  }

  shigure visibility UnobsSlot {
    domain Q;
    origin static_analysis "src/mod.rs";
    coord hidden observed Ch20Cli.Mod.hidden;
    affine {
      coords [x];
      patch P {
        coords [x];
        base_point [0];
        direction_matrix [[1]];
        eval_matrix [[1]];
        eval_offset [0];
        pub_matrix [[1]];
      }
    }
  }

  shigure visibility TableRows {
    domain Q;
    origin static_analysis "src/mod.rs";
    finite_table {
      coords [x];
      patch P1 {
        coords [x];
        row a1 { values [0]; eval [A]; ok true; pub [0]; }
        row a2 { values [1]; eval [B]; ok true; pub [1]; }
      }
    }
  }
"#;
    let (dir, def, law, map) = setup_workspace("ch20_vis_limits", law_body);

    // Ex27 refuted (exit 1)
    let (r_imp, j_imp) = run_cli(
        &dir,
        &def,
        &law,
        &map,
        &["imp=shigure_visibility(Ch20R.Ex27Impossible)"],
        &[],
    );
    assert_eq!(r_imp.code, 1, "stderr: {}", r_imp.stderr);
    let vis_imp = get(answer_shigure(&j_imp, "imp"), "visibility");
    assert!(!bool_val(get(vis_imp, "completion_exists")));

    // Empty Fi (Prop 20.26) -> established (exit 0)
    let (r_emp, j_emp) = run_cli(
        &dir,
        &def,
        &law,
        &map,
        &["emp=shigure_visibility(Ch20R.EmptyFiZ)"],
        &[],
    );
    assert_eq!(r_emp.code, 0, "stderr: {}", r_emp.stderr);
    let vis_emp = get(answer_shigure(&j_emp, "emp"), "visibility");
    assert!(bool_val(get(vis_emp, "initial_shared_faithful")));
    assert_eq!(
        s(&arr(get(vis_emp, "empty_local_solution_patches"))[0]),
        "P2"
    );

    // needed($u) reports unobserved slot (exit 2)
    let (r_need, j_need) = run_cli(
        &dir,
        &def,
        &law,
        &map,
        &[
            "u=shigure_visibility(Ch20R.UnobsSlot, snapshot=snap1)",
            "n=needed($u)",
        ],
        &[],
    );
    assert_eq!(r_need.code, 2, "stderr: {}", r_need.stderr);
    assert_eq!(
        s(get(
            get(answer_shigure(&j_need, "u"), "silence_reason"),
            "code"
        )),
        "unobserved_dependency"
    );
    assert!(
        format!("{:?}", j_need).contains("hidden"),
        "needed($u) must report missing hidden field"
    );

    // --shigure-limit max_visibility_candidates=1 + max_visibility_table_rows=1 + nonlinear -> undetermined (exit 2)
    let (r_lim, j_lim) = run_cli(
        &dir,
        &def,
        &law,
        &map,
        &["lim=shigure_visibility(Ch20R.ThreeCands)"],
        &["--shigure-limit", "max_visibility_candidates=1"],
    );
    assert_eq!(r_lim.code, 2, "stderr: {}", r_lim.stderr);
    let sh_lim = answer_shigure(&j_lim, "lim");
    assert_eq!(s(get(sh_lim, "verdict")), "undetermined");
    assert_eq!(
        s(get(get(sh_lim, "silence_reason"), "code")),
        "resource_limit_exceeded"
    );
    assert_eq!(
        s(get(get(sh_lim, "silence_reason"), "limit_name")),
        "max_visibility_candidates"
    );

    let (r_tlim, j_tlim) = run_cli(
        &dir,
        &def,
        &law,
        &map,
        &["tlim=shigure_visibility(Ch20R.TableRows)"],
        &["--shigure-limit", "max_visibility_table_rows=1"],
    );
    assert_eq!(r_tlim.code, 2, "stderr: {}", r_tlim.stderr);
    let sh_tlim = answer_shigure(&j_tlim, "tlim");
    assert_eq!(s(get(sh_tlim, "verdict")), "undetermined");
    assert_eq!(
        s(get(get(sh_tlim, "silence_reason"), "code")),
        "resource_limit_exceeded"
    );
    assert_eq!(
        s(get(get(sh_tlim, "silence_reason"), "limit_name")),
        "max_visibility_table_rows"
    );

    let (r_nl, _) = run_cli(
        &dir,
        &def,
        &law,
        &map,
        &["nl=shigure_visibility(Ch20R.NL)"],
        &[],
    );
    assert_eq!(r_nl.code, 2, "stderr: {}", r_nl.stderr);

    // Exit 65 rejections: missing right side, escaping support, conclusion injection
    for (tag, bad_body, ask) in [
        (
            "missing_right",
            r#"shigure visibility B {
              domain Q;
              origin static_analysis "src/mod.rs";
              affine {
                coords [x, y];
                patch P1 { coords [x, y]; base_point [0, 0]; direction_matrix [[1, 0], [0, 1]]; eval_matrix [[1, 0]]; eval_offset [0]; pub_matrix []; }
                patch P2 { coords [x, y]; base_point [0, 0]; direction_matrix [[1, 0], [0, 1]]; eval_matrix [[1, 0]]; eval_offset [0]; pub_matrix []; }
                shared_readout sr between P1, P2 on [x] { left P1 [[1]]; }
              }
            }"#,
            "b=shigure_visibility(Ch20R.B)",
        ),
        (
            "partial_cost",
            r#"shigure visibility B2 {
              domain Q;
              origin static_analysis "src/mod.rs";
              affine {
                coords [x];
                patch P1 { coords [x]; base_point [0]; direction_matrix [[1]]; eval_matrix [[1]]; eval_offset [0]; pub_matrix []; }
                candidate c1 cost 1 origin runtime_observation "src/rt.rs"; { local P1 [[1]]; }
                candidate c2 origin runtime_observation "src/rt.rs"; { local P1 [[1]]; }
              }
            }"#,
            "b=shigure_visibility(Ch20R.B2)",
        ),
        (
            "forbidden_conclusion",
            r#"shigure visibility B3 {
              domain Q;
              origin static_analysis "src/mod.rs";
              minimal_completions;
            }"#,
            "b=shigure_visibility(Ch20R.B3)",
        ),
    ] {
        let (bd, bdef, blaw, bmap) = setup_workspace(&format!("ch20_rej_{tag}"), bad_body);
        let res = run_binary(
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
                ask,
            ],
        );
        assert_eq!(res.code, 65, "{tag} must exit 65, got {}", res.code);
    }

    // archsig check も finite_table の空行パッチを exit 65 で拒否（check/run 一致）
    let (ed, edef, elaw, emap) = setup_workspace(
        "ch20_empty_rows",
        r#"shigure visibility EmptyRows {
          domain Q;
          origin static_analysis "src/mod.rs";
          finite_table {
            coords [x];
            patch P1 { coords [x]; }
          }
        }"#,
    );
    let check_empty = run_binary(
        &ed,
        &[
            "check",
            "--atom-definition",
            edef.to_str().unwrap(),
            "--law",
            elaw.to_str().unwrap(),
            "--archmap",
            emap.to_str().unwrap(),
        ],
    );
    assert_eq!(check_empty.code, 65, "archsig check must reject empty rows");
}
