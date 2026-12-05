//! SHIGURE 第21章後半（`shigure repair_obs` / `shigure_repair_obs`）実バイナリ CLI E2E 統合テスト。

use crate::common::cli::{BinaryRun, arr, get, num, run_binary, s, workdir};
use archsig_common::json::{JNode, JValue, parse};
use archsig_input::definition::check_definitions;
use std::path::{Path, PathBuf};

const CH21_ATOMS_JSON: &str = r#"{
  "format": "archsig.atom-definition/1",
  "semantics": "archsig/0.6.0",
  "vocabularies": [
    {
      "semantics": "archsig/0.6.0",
      "namespace": "Ch21Cli",
      "version": "1",
      "dependencies": [],
      "declarations": [
        {
          "kind": "entity",
          "name": "Ch21Cli.Node",
          "meaning": "Ch21 CLI test entity.",
          "parameters": [],
          "fields": [
            { "name": "coeff", "type": "Z", "meaning": "Observed scalar." },
            { "name": "unobserved_val", "type": "Z", "meaning": "Unobserved scalar." }
          ],
          "alignments": []
        }
      ]
    }
  ]
}"#;

fn setup_workspace(name: &str, law_body: &str) -> (PathBuf, PathBuf, PathBuf, PathBuf) {
    let dir = workdir(name);
    let defs = check_definitions(&[("def0", CH21_ATOMS_JSON.as_bytes())]).unwrap();
    let digest = defs.vocabularies()["Ch21Cli"].digest.clone();
    let def_path = dir.join("ch21.atoms.json");
    let law_path = dir.join("ch21.law");
    let map_path = dir.join("ch21.archmap.json");
    std::fs::write(&def_path, CH21_ATOMS_JSON).unwrap();
    let law = format!(
        "law \"archsig.law/2\" semantics \"archsig/0.6.0\";\nreading Ch21CliR {{\n  use vocabulary Ch21Cli version \"1\" digest \"{digest}\";\n{law_body}\n}}\n"
    );
    std::fs::write(&law_path, law).unwrap();
    let map = format!(
        r#"{{
  "format": "archsig.archmap/2",
  "semantics": "archsig/0.6.0",
  "vocabularies": [{{"namespace":"Ch21Cli","version":"1","digest":"{digest}"}}],
  "sources": [{{"id":"s1","uri":"file://unit.rs","revision":"r1","digest":"sha256:0000000000000000000000000000000000000000000000000000000000000001"}}],
  "origins": [
    {{"id":"o_static","mode":"observed","method":"ast","kind":"static_analysis","locations":[{{"source":"s1","path":"src/unit.rs","span":[1,10]}}]}},
    {{"id":"o_rt","mode":"observed","method":"probe","kind":"runtime_observation","locations":[{{"source":"s1","path":"src/rt.rs","span":[1,10]}}]}}
  ],
  "snapshots": [{{
    "id": "snap1",
    "origin": "o_static",
    "subjects": [{{"id":"u1","type":"Ch21Cli.Node","origin":"o_static"}}],
    "atoms": [
      {{"id":"a_c","subject":"u1","field":"Ch21Cli.Node.coeff","value":"0","origin":"o_rt"}}
    ]
  }}]
}}"#
    );
    std::fs::write(&map_path, map).unwrap();
    (dir, def_path, law_path, map_path)
}

fn run_cli(dir: &Path, def: &Path, law: &Path, map: &Path, extra: &[&str]) -> BinaryRun {
    let mut args = vec![
        "run",
        "--atom-definition",
        def.to_str().unwrap(),
        "--law",
        law.to_str().unwrap(),
        "--archmap",
        map.to_str().unwrap(),
    ];
    args.extend(extra);
    run_binary(dir, &args)
}

fn answer_shigure<'a>(summary: &'a JNode, id: &str) -> &'a JNode {
    let ans = arr(get(summary, "answers"))
        .iter()
        .find(|a| s(get(a, "id")) == id)
        .unwrap_or_else(|| panic!("answer `{id}` not found"));
    get(get(ans, "outputs"), "shigure")
}

fn bool_val(node: &JNode) -> bool {
    match &node.value {
        JValue::Bool(b) => *b,
        other => panic!("expected bool, got {other:?}"),
    }
}

#[test]
fn cli_ch21_e2e_detail_modes_and_jobs_determinism() {
    let law = r#"
  shigure repair_obs AdapCase {
    domain Q;
    origin static_analysis "base";
    adaptive {
      query q_s cost 1 origin runtime_observation "qs";
      query q_1 cost 1 origin runtime_observation "q1";
      query q_2 cost 1 origin runtime_observation "q2";
      candidate c1p output o1p { q_s = s1; q_1 = pass; q_2 = pass; }
      candidate c1f output o1f { q_s = s1; q_1 = fail; q_2 = pass; }
      candidate c2p output o2p { q_s = s2; q_1 = pass; q_2 = pass; }
      candidate c2f output o2f { q_s = s2; q_1 = pass; q_2 = fail; }
    }
  }

  shigure repair_obs ConsIntPareto {
    domain Z;
    origin static_analysis "base";
    conservation {
      finite_exponent 6;
      dim0 3;
      dim1 4;
      dim2 2;
      d0 [[-1, 1, 0], [-1, 1, 0], [0, -1, 1], [0, -1, 1]];
      d1 [[1, -1, 0, 0], [0, 0, 1, -1]];
      always_allowed [0, 1];
      edge b coords [2];
      edge c coords [3];
      scope empty [];
      scope only_b [b];
      scope both [b, c];
    }
    integer_sufficiency {
      num_repair_vars 1;
      num_input_vars 1;
      d_matrix [[2]];
      b_matrix [[1]];
      b0 [observed @snap1/u1.Ch21Cli.Node.coeff];
      query q_ex linear [1] cost 1 origin runtime_observation "qex";
    }
    overwrite_pareto {
      mode fixed_overwrite;
      nucleus_dim 1;
      input_dim 3;
      edge e1 { linear [[1]]; base_translation [0]; input_matrix [[1, 0, 0]]; }
      edge e2 { linear [[1]]; base_translation [0]; input_matrix [[0, 1, 0]]; }
      edge e3 { linear [[1]]; base_translation [0]; input_matrix [[0, 0, 1]]; }
      face f1 { left [e1]; right []; base_comparison [0]; input_matrix [[0, 0, 0]]; }
      face f2 { left [e2]; right []; base_comparison [0]; input_matrix [[0, 0, 0]]; }
      face f3 { left [e3]; right []; base_comparison [0]; input_matrix [[0, 0, 0]]; }
      query q1 linear [1, 0, 0] cost 1 origin runtime_observation "oq1";
      query q2 linear [0, 1, 0] cost 1 origin runtime_observation "oq2";
      query q3 linear [0, 0, 1] cost 1 origin runtime_observation "oq3";
      scope s0 edges [] cost 0;
      scope s1 edges [e1] cost 2;
      scope s_all edges [e1, e2, e3] cost 3;
      weight_query w11 alpha 1 beta 1;
    }
  }
"#;
    let (dir, def, law_p, map) = setup_workspace("ch21-cli-e2e", law);
    let out1 = dir.join("out_j1");
    let out4 = dir.join("out_j4");

    let run1 = run_cli(
        &dir,
        &def,
        &law_p,
        &map,
        &[
            "--detail",
            "full",
            "--jobs",
            "1",
            "--ask",
            "a=shigure_repair_obs(Ch21CliR.AdapCase)",
            "--ask",
            "b=shigure_repair_obs(Ch21CliR.ConsIntPareto)",
            "--out",
            out1.to_str().unwrap(),
        ],
    );
    assert_eq!(run1.code, 0, "stderr={}", run1.stderr);
    let sum1 = parse(run1.stdout.as_bytes()).unwrap();
    let ro_a = get(answer_shigure(&sum1, "a"), "repair_obs");
    let adap = get(ro_a, "adaptive");
    assert!(bool_val(get(adap, "tree_verified")));
    assert_eq!(s(get(adap, "adaptive_optimal_cost")), "2");
    assert_eq!(s(get(adap, "static_optimal_cost")), "3");

    let ro_b = get(answer_shigure(&sum1, "b"), "repair_obs");
    assert!(bool_val(get(
        get(ro_b, "conservation"),
        "complex_condition_verified"
    )));
    assert!(bool_val(get(
        get(ro_b, "integer_sufficiency"),
        "concrete_output_sufficient"
    )));
    let front = arr(get(get(ro_b, "overwrite_pareto"), "pareto_front"));
    assert_eq!(front.len(), 3);
    assert!(!bool_val(get(&front[1], "supported_by_positive_weights")));

    // --jobs 4 とのバイト一致決定性
    let run4 = run_cli(
        &dir,
        &def,
        &law_p,
        &map,
        &[
            "--detail",
            "full",
            "--jobs",
            "4",
            "--ask",
            "a=shigure_repair_obs(Ch21CliR.AdapCase)",
            "--ask",
            "b=shigure_repair_obs(Ch21CliR.ConsIntPareto)",
            "--out",
            out4.to_str().unwrap(),
        ],
    );
    assert_eq!(run4.code, 0);
    assert_eq!(
        run1.stdout.replace("out_j1", "OUT"),
        run4.stdout.replace("out_j4", "OUT")
    );
    assert_eq!(
        std::fs::read(out1.join("result.json")).unwrap(),
        std::fs::read(out4.join("result.json")).unwrap()
    );

    // --detail concise 確認
    let run_c = run_cli(
        &dir,
        &def,
        &law_p,
        &map,
        &[
            "--detail",
            "concise",
            "--ask",
            "a=shigure_repair_obs(Ch21CliR.AdapCase)",
        ],
    );
    assert_eq!(run_c.code, 0);
}

#[test]
fn cli_ch21_needed_limits_applicability_exit2_and_rejections_exit65() {
    let law = r#"
  shigure repair_obs UnobsCase {
    domain Z;
    origin static_analysis "base";
    integer_sufficiency {
      num_repair_vars 1;
      num_input_vars 1;
      d_matrix [[2]];
      b_matrix [[1]];
      b0 [observed @snap1/u1.Ch21Cli.Node.unobserved_val];
      query q1 linear [1] cost 1 origin runtime_observation "q1";
    }
  }

  shigure repair_obs AdapLim {
    domain Q;
    origin static_analysis "base";
    adaptive {
      query q1 cost 1 origin runtime_observation "q1";
      query q2 cost 1 origin runtime_observation "q2";
      candidate c1 output o1 { q1 = a; q2 = x; }
      candidate c2 output o2 { q1 = b; q2 = x; }
      candidate c3 output o3 { q1 = b; q2 = y; }
    }
  }

  shigure repair_obs BadApp {
    domain Q;
    origin static_analysis "base";
    conservation {
      dim0 1; dim1 1; dim2 1;
      d0 [[1]];
      d1 [[1]];
      always_allowed [0];
      scope s [];
    }
  }

  shigure repair_obs BadInvert {
    domain Q;
    origin static_analysis "base";
    overwrite_pareto {
      mode fixed_overwrite;
      nucleus_dim 1;
      input_dim 1;
      edge e1 { linear [[0]]; base_translation [0]; input_matrix [[1]]; }
      empty_family;
      scope s0 edges [] cost 0;
    }
  }

  shigure repair_obs ParetoLim {
    domain Q;
    origin static_analysis "base";
    overwrite_pareto {
      mode fixed_overwrite;
      nucleus_dim 1;
      input_dim 1;
      edge e1 { linear [[1]]; base_translation [0]; input_matrix [[1]]; }
      empty_family;
      scope s0 edges [] cost 0;
      scope s1 edges [e1] cost 1;
    }
  }
"#;
    let (dir, def, law_p, map) = setup_workspace("ch21-cli-silence", law);

    // 1. needed($id) + 未観測スロット (exit 2)
    let r_need = run_cli(
        &dir,
        &def,
        &law_p,
        &map,
        &[
            "--ask",
            "u=shigure_repair_obs(Ch21CliR.UnobsCase)",
            "--ask",
            "n=needed($u)",
        ],
    );
    assert_eq!(r_need.code, 2, "stderr={}", r_need.stderr);
    let sum_need = parse(r_need.stdout.as_bytes()).unwrap();
    assert_eq!(
        s(get(
            get(answer_shigure(&sum_need, "u"), "silence_reason"),
            "code"
        )),
        "unobserved_dependency"
    );

    // 2. --shigure-limit max_adaptive_states=1 & max_pareto_scopes=1 -> exit 2 + resource_limit_exceeded
    let r_lim = run_cli(
        &dir,
        &def,
        &law_p,
        &map,
        &[
            "--shigure-limit",
            "max_adaptive_states=1",
            "--shigure-limit",
            "max_pareto_scopes=1",
            "--ask",
            "al=shigure_repair_obs(Ch21CliR.AdapLim)",
            "--ask",
            "pl=shigure_repair_obs(Ch21CliR.ParetoLim)",
        ],
    );
    assert_eq!(r_lim.code, 2, "stderr={}", r_lim.stderr);
    let sum_lim = parse(r_lim.stdout.as_bytes()).unwrap();
    assert_eq!(
        s(get(
            get(answer_shigure(&sum_lim, "al"), "silence_reason"),
            "code"
        )),
        "resource_limit_exceeded"
    );
    assert_eq!(
        s(get(
            get(answer_shigure(&sum_lim, "pl"), "silence_reason"),
            "code"
        )),
        "resource_limit_exceeded"
    );
    assert_eq!(num(get(&sum_lim, "exit_code")), 2);

    // 3. 適用条件違反 (d1*d0 != 0 および 非可逆 M_e) -> exit 2 + applicability_condition_not_met
    let r_app = run_cli(
        &dir,
        &def,
        &law_p,
        &map,
        &[
            "--ask",
            "ba=shigure_repair_obs(Ch21CliR.BadApp)",
            "--ask",
            "bi=shigure_repair_obs(Ch21CliR.BadInvert)",
        ],
    );
    assert_eq!(r_app.code, 2, "stderr={}", r_app.stderr);
    let sum_app = parse(r_app.stdout.as_bytes()).unwrap();
    assert_eq!(
        s(get(
            get(answer_shigure(&sum_app, "ba"), "silence_reason"),
            "code"
        )),
        "applicability_condition_not_met"
    );
    assert_eq!(
        s(get(
            get(answer_shigure(&sum_app, "bi"), "silence_reason"),
            "code"
        )),
        "applicability_condition_not_met"
    );

    // 4. 結論注入・負コスト・次元不一致・非正重み拒否 -> exit 65
    let defs = check_definitions(&[("def0", CH21_ATOMS_JSON.as_bytes())]).unwrap();
    let d = defs.vocabularies()["Ch21Cli"].digest.clone();
    let rej_cases = [
        (
            "inj.law",
            "x=shigure_repair_obs(BadR.residue_obstruction)",
            "shigure repair_obs residue_obstruction { domain Z; origin static_analysis \"o\"; }",
        ),
        (
            "neg.law",
            "x=shigure_repair_obs(BadR.Neg)",
            "shigure repair_obs Neg { domain Q; origin static_analysis \"o\"; adaptive { query q cost -1 origin runtime_observation \"q\"; candidate c output ok { q = 0; } } }",
        ),
        (
            "dim.law",
            "x=shigure_repair_obs(BadR.Dim)",
            "shigure repair_obs Dim { domain Z; origin static_analysis \"o\"; integer_sufficiency { num_repair_vars 2; num_input_vars 1; d_matrix [[1]]; b_matrix [[1]]; b0 [0]; } }",
        ),
        (
            "weight.law",
            "x=shigure_repair_obs(BadR.Wgt)",
            "shigure repair_obs Wgt { domain Q; origin static_analysis \"o\"; overwrite_pareto { mode fixed_overwrite; nucleus_dim 1; input_dim 1; edge e1 { linear [[1]]; base_translation [0]; input_matrix [[1]]; } scope s edges [] cost 0; weight_query w alpha 0 beta 1; } }",
        ),
    ];
    for (fname, ask_arg, body) in rej_cases {
        let p = dir.join(fname);
        std::fs::write(
            &p,
            format!(
                "law \"archsig.law/2\" semantics \"archsig/0.6.0\";\nreading BadR {{\n  use vocabulary Ch21Cli version \"1\" digest \"{d}\";\n  {body}\n}}\n"
            ),
        )
        .unwrap();
        let r_65 = run_cli(&dir, &def, &p, &map, &["--ask", ask_arg]);
        assert_eq!(r_65.code, 65, "fname={fname} stderr={}", r_65.stderr);
        assert!(r_65.stdout.is_empty());
    }
}

#[test]
fn cli_ch21_example_21_29_parallel_f2_overwrite_costs() {
    let law = r#"
  shigure repair_obs Ex2129F2 {
    domain Fp(2);
    origin static_analysis "base";
    overwrite_pareto {
      mode fixed_overwrite;
      nucleus_dim 1;
      input_dim 1;
      edge f { linear [[fp(1, 2)]]; base_translation [fp(0, 2)]; input_matrix [[fp(1, 2)]]; }
      edge g { linear [[fp(1, 2)]]; base_translation [fp(0, 2)]; input_matrix [[fp(1, 2)]]; }
      face fg_eq { left [f]; right [g]; base_comparison [fp(0, 2)]; input_matrix [[fp(0, 2)]]; }
      query q_v linear [fp(1, 2)] cost 1 origin runtime_observation "qv";
      scope k_empty edges [] cost 0;
      scope k_f edges [f] cost 1;
      scope k_fg edges [f, g] cost 2;
    }
  }
"#;
    let (dir, def, law_p, map) = setup_workspace("ch21-cli-ex2129", law);
    let run = run_cli(
        &dir,
        &def,
        &law_p,
        &map,
        &[
            "--detail",
            "full",
            "--ask",
            "ex=shigure_repair_obs(Ch21CliR.Ex2129F2)",
        ],
    );
    assert_eq!(run.code, 0, "stderr={}", run.stderr);
    let sum = parse(run.stdout.as_bytes()).unwrap();
    let op = get(
        get(answer_shigure(&sum, "ex"), "repair_obs"),
        "overwrite_pareto",
    );
    let scopes = arr(get(op, "scope_evaluations"));
    assert_eq!(scopes.len(), 3);
    assert_eq!(s(get(&scopes[0], "min_observation_cost")), "0");
    assert_eq!(s(get(&scopes[1], "min_observation_cost")), "1");
    assert_eq!(s(get(&scopes[2], "min_observation_cost")), "0");
    for sc in scopes {
        assert_eq!(s(get(sc, "patch_min_observation_cost")), "0");
    }
}
