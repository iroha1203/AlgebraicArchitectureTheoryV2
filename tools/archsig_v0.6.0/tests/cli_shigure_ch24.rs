//! SHIGURE 第24章（`shigure safe_scheme` / `shigure_safe_scheme`）実バイナリ CLI E2E 統合テスト。

use crate::common::cli::{BinaryRun, arr, bin, get, run_binary, s, workdir};
use archsig_common::json::{JNode, JValue, parse};
use archsig_input::definition::check_definitions;
use std::path::{Path, PathBuf};

const CH24_ATOMS_JSON: &str = r#"{
  "format": "archsig.atom-definition/1",
  "semantics": "archsig/0.6.0",
  "vocabularies": [
    {
      "semantics": "archsig/0.6.0",
      "namespace": "Ch24Cli",
      "version": "1",
      "dependencies": [],
      "declarations": [
        {
          "kind": "entity",
          "name": "Ch24Cli.Mod",
          "meaning": "Chapter 24 CLI test entity.",
          "parameters": [],
          "fields": [
            { "name": "coeff", "type": "Q", "meaning": "Observed parameter." },
            { "name": "hidden", "type": "Q", "meaning": "Unobserved slot." }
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

fn nat_val(node: &JNode) -> u64 {
    match &node.value {
        JValue::Num(s) => s.parse::<u64>().expect("valid nat"),
        other => panic!("expected nat, got {other:?}"),
    }
}

fn setup_workspace(name: &str, law_body: &str) -> (PathBuf, PathBuf, PathBuf, PathBuf) {
    let dir = workdir(name);
    let defs = check_definitions(&[("def0", CH24_ATOMS_JSON.as_bytes())]).unwrap();
    let digest = defs.vocabularies()["Ch24Cli"].digest.clone();
    let def_path = dir.join("ch24.atoms.json");
    let law_path = dir.join("ch24.law");
    let map_path = dir.join("ch24.archmap.json");
    std::fs::write(&def_path, CH24_ATOMS_JSON).unwrap();
    let law = format!(
        "law \"archsig.law/2\" semantics \"archsig/0.6.0\";\nreading Ch24R {{\n  use vocabulary Ch24Cli version \"1\" digest \"{digest}\";\n{law_body}\n}}\n"
    );
    std::fs::write(&law_path, law).unwrap();
    let map = format!(
        r#"{{
  "format": "archsig.archmap/2",
  "semantics": "archsig/0.6.0",
  "vocabularies": [{{"namespace":"Ch24Cli","version":"1","digest":"{digest}"}}],
  "sources": [{{"id":"s1","uri":"file://mod.rs","revision":"r1","digest":"sha256:0000000000000000000000000000000000000000000000000000000000000004"}}],
  "origins": [
    {{"id":"o_sa","mode":"observed","method":"ast","kind":"static_analysis","locations":[{{"source":"s1","path":"src/mod.rs","span":[1,10]}}]}},
    {{"id":"o_rt","mode":"observed","method":"probe","kind":"runtime_observation","locations":[{{"source":"s1","path":"src/rt.rs","span":[1,10]}}]}}
  ],
  "snapshots": [{{
    "id": "snap1",
    "origin": "o_sa",
    "subjects": [{{"id":"m1","type":"Ch24Cli.Mod","origin":"o_sa"}}],
    "atoms": [
      {{"id":"a_coeff","subject":"m1","field":"Ch24Cli.Mod.coeff","value":["2","1"],"origin":"o_rt"}}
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
fn cli_shigure_safe_scheme_e2e_examples_and_jobs_determinism() {
    let law_body = r#"
  shigure safe_scheme Ex245Q {
    domain Q;
    origin static_analysis "src/mod.rs";
    coord a observed Ch24Cli.Mod.coeff;
    vars [x];
    law l1: x - 1 = 0;
    operation f { x = a * x - 1; }
    initial_state s_safe { x = 1; }
  }

  shigure safe_scheme Ex245Fp5 {
    domain Fp(5);
    origin static_analysis "src/mod.rs";
    vars [x];
    law l1: x - 1 = 0;
    operation f { x = 2 * x - 1; }
    initial_state s_safe { x = 1; }
  }

  shigure safe_scheme EmptyScheme {
    domain Q;
    origin static_analysis "src/mod.rs";
    vars [x];
    law l1: x = 0;
    operation inc { x = x + 1; }
  }
"#;
    let (dir, def, law, map) = setup_workspace("ch24_ss_e2e", law_body);
    let asks = &[
        "q=shigure_safe_scheme(Ch24R.Ex245Q, snapshot=snap1)",
        "fp=shigure_safe_scheme(Ch24R.Ex245Fp5)",
        "emp=shigure_safe_scheme(Ch24R.EmptyScheme)",
    ];
    let (run1, json1) = run_cli(&dir, &def, &law, &map, asks, &["--jobs", "1"]);
    assert_eq!(run1.code, 0, "stderr: {}", run1.stderr);
    assert_eq!(s(get(&json1, "status")), "complete");

    let sh_q = answer_shigure(&json1, "q");
    assert_eq!(s(get(sh_q, "verdict")), "established");
    let origins_q = arr(get(get(sh_q, "provenance"), "origins"));
    assert!(
        origins_q.iter().any(|o| s(get(o, "origin_id")) == "o_rt"),
        "observed coord origin must appear in provenance.origins"
    );
    let ss_q = get(sh_q, "safe_scheme");
    assert!(nat_val(get(ss_q, "stabilizing_word_length")) <= 1);
    assert!(bool_val(get(get(ss_q, "reevaluation"), "matched")));
    assert!(!bool_val(get(ss_q, "scheme_is_empty")));

    let sh_fp = answer_shigure(&json1, "fp");
    assert_eq!(s(get(sh_fp, "verdict")), "established");

    let sh_emp = answer_shigure(&json1, "emp");
    assert_eq!(s(get(sh_emp, "verdict")), "established");
    let ss_emp = get(sh_emp, "safe_scheme");
    assert!(bool_val(get(ss_emp, "scheme_is_empty")));
    assert!(bool_val(get(get(ss_emp, "empty_witness"), "verified")));

    let (run4, _) = run_cli(&dir, &def, &law, &map, asks, &["--jobs", "4"]);
    assert_eq!(run4.code, 0);
    assert_eq!(run1.stdout, run4.stdout);

    // 既定（concise）モードでは残差件数と省略フィールド一覧が付与されること
    let concise_args = vec![
        "run",
        "--atom-definition",
        def.to_str().unwrap(),
        "--law",
        law.to_str().unwrap(),
        "--archmap",
        map.to_str().unwrap(),
        "--ask",
        "ex=shigure_safe_scheme(Ch24R.Ex245Q)",
    ];
    let concise_run = run_binary(&dir, &concise_args);
    assert_eq!(concise_run.code, 0, "stderr: {}", concise_run.stderr);
    let concise_json = parse(concise_run.stdout.as_bytes()).expect("concise json");
    let sh_c = answer_shigure(&concise_json, "ex");
    assert!(get(sh_c, "omitted_fields").value != JValue::Null);
    assert!(get(sh_c, "safe_scheme").value != JValue::Null);

    // --format human でも安全スキーム概要が出力されること
    let human_args = vec![
        "run",
        "--atom-definition",
        def.to_str().unwrap(),
        "--law",
        law.to_str().unwrap(),
        "--archmap",
        map.to_str().unwrap(),
        "--ask",
        "ex=shigure_safe_scheme(Ch24R.Ex245Q)",
        "--format",
        "human",
    ];
    let human_raw = bin()
        .current_dir(&dir)
        .args(&human_args)
        .output()
        .expect("run archsig --format human");
    assert_eq!(human_raw.status.code(), Some(0));
    let human_stdout = String::from_utf8(human_raw.stdout).expect("utf8 stdout");
    assert!(
        human_stdout.contains("safe_scheme")
            && human_stdout.contains("stabilizing_word_length")
            && human_stdout.contains("established"),
        "unexpected human output: {human_stdout}"
    );
}

#[test]
fn cli_shigure_safe_scheme_refuted_dual_state_limits_needed_and_rejections() {
    let law_body = r#"
  shigure safe_scheme Ex246NonRed {
    domain Z;
    origin static_analysis "src/mod.rs";
    vars [x];
    law sq: pow(x, 2);
    operation nl { x = pow(x, 2) + x; }
    initial_state s_zero { x = 0; }
    dual_state d_eps { x = [0, 1]; }
    dual_state d_one { x = [1, 1]; }
  }

  shigure safe_scheme NonCommCx {
    domain Q;
    origin static_analysis "src/mod.rs";
    vars [x, y];
    law lx: x = 0;
    operation f1 { x = y - 1; y = y; }
    operation f2 { x = x; y = x + 2; }
    initial_state s0 { x = 0; y = 1; }
  }

  shigure safe_scheme Prop247Guard {
    domain Z;
    origin static_analysis "src/mod.rs";
    vars [x, y];
    law ly: y = 0;
    operation step {
      guard "x > 0";
      x = x - 1;
      y = y;
    }
  }

  shigure safe_scheme MissingSlot {
    domain Q;
    origin static_analysis "src/mod.rs";
    vars [x];
    law lx: x = 0;
    operation id { x = x; }
    initial_state s_miss { x = observed Ch24Cli.Mod.hidden; }
  }

  shigure safe_scheme Chain {
    domain Q;
    origin static_analysis "src/mod.rs";
    vars [x, y, z];
    law lx: x = 0;
    operation shift { x = y; y = z; z = z; }
  }

  shigure safe_scheme ZNonPrinc {
    domain Z;
    origin static_analysis "src/mod.rs";
    vars [x, y];
    law l1: 2 * x;
    law l2: y;
    operation mix { x = x; y = x + pow(y, 2); }
  }
"#;
    let (dir, def, law, map) = setup_workspace("ch24_ss_ref_lim", law_body);

    // Ex 24.6 dual state + non-commuting counterexample word -> exit 1 (refuted)
    let (r_ref, j_ref) = run_cli(
        &dir,
        &def,
        &law,
        &map,
        &[
            "ex6=shigure_safe_scheme(Ch24R.Ex246NonRed)",
            "nc=shigure_safe_scheme(Ch24R.NonCommCx)",
        ],
        &[],
    );
    assert_eq!(r_ref.code, 1, "stderr: {}", r_ref.stderr);
    let ss_ex6 = get(answer_shigure(&j_ref, "ex6"), "safe_scheme");
    assert!(bool_val(get(ss_ex6, "non_reduced_preserved")));
    let duals = arr(get(ss_ex6, "dual_state_results"));
    assert_eq!(s(get(&duals[0], "id")), "d_eps");
    assert!(bool_val(get(&duals[0], "safe_for_all_words")));
    assert_eq!(s(get(&duals[1], "id")), "d_one");
    assert!(!bool_val(get(&duals[1], "safe_for_all_words")));

    let ss_nc = get(answer_shigure(&j_ref, "nc"), "safe_scheme");
    let st_nc = &arr(get(ss_nc, "initial_state_results"))[0];
    assert!(bool_val(get(st_nc, "initial_laws_satisfied")));
    assert!(!bool_val(get(st_nc, "safe_for_all_words")));
    let cx_word: Vec<String> = arr(get(st_nc, "counterexample_word"))
        .iter()
        .map(|v| s(v).to_owned())
        .collect();
    assert_eq!(cx_word, vec!["f1", "f2"]);
    assert_eq!(s(get(st_nc, "residual_value")), "1");
    assert!(bool_val(get(st_nc, "verified")));

    // Prop 24.7 guarded operation -> exit 2, applicability_condition_not_met
    let (r_guard, j_guard) = run_cli(
        &dir,
        &def,
        &law,
        &map,
        &["g=shigure_safe_scheme(Ch24R.Prop247Guard)"],
        &[],
    );
    assert_eq!(r_guard.code, 2, "stderr: {}", r_guard.stderr);
    let sh_g = answer_shigure(&j_guard, "g");
    assert_eq!(s(get(sh_g, "verdict")), "undetermined");
    assert_eq!(
        s(get(get(sh_g, "silence_reason"), "code")),
        "applicability_condition_not_met"
    );

    // needed($u) on unobserved initial_state -> exit 2
    let (r_need, j_need) = run_cli(
        &dir,
        &def,
        &law,
        &map,
        &[
            "u=shigure_safe_scheme(Ch24R.MissingSlot, snapshot=snap1)",
            "need=needed($u)",
        ],
        &[],
    );
    assert_eq!(r_need.code, 2, "stderr: {}", r_need.stderr);
    assert_eq!(
        s(get(answer_shigure(&j_need, "u"), "verdict")),
        "undetermined"
    );

    // --shigure-limit max_safe_scheme_word_length=1 -> exit 2, resource_limit_exceeded
    let (r_lim, j_lim) = run_cli(
        &dir,
        &def,
        &law,
        &map,
        &["lim=shigure_safe_scheme(Ch24R.Chain)"],
        &["--shigure-limit", "max_safe_scheme_word_length=1"],
    );
    assert_eq!(r_lim.code, 2, "stderr: {}", r_lim.stderr);
    let sh_lim = answer_shigure(&j_lim, "lim");
    assert_eq!(
        s(get(get(sh_lim, "silence_reason"), "code")),
        "resource_limit_exceeded"
    );
    assert_eq!(
        s(get(get(sh_lim, "silence_reason"), "limit_name")),
        "max_safe_scheme_word_length"
    );

    // Non-principal Z -> exit 2, unsupported_coeff_ring
    let (r_zp, j_zp) = run_cli(
        &dir,
        &def,
        &law,
        &map,
        &["zp=shigure_safe_scheme(Ch24R.ZNonPrinc)"],
        &[],
    );
    assert_eq!(r_zp.code, 2, "stderr: {}", r_zp.stderr);
    assert_eq!(
        s(get(
            get(answer_shigure(&j_zp, "zp"), "silence_reason"),
            "code"
        )),
        "unsupported_coeff_ring"
    );

    // Exit 65 rejections: conclusion injection, unknown var, rat in Z, missing op var
    for (tag, bad_body, ask) in [
        (
            "forbidden_conclusion",
            r#"shigure safe_scheme B1 {
              domain Q;
              origin static_analysis "src/mod.rs";
              vars [x];
              stabilizing_word_length;
            }"#,
            "b=shigure_safe_scheme(Ch24R.B1)",
        ),
        (
            "unknown_var",
            r#"shigure safe_scheme B2 {
              domain Q;
              origin static_analysis "src/mod.rs";
              vars [x];
              law lx: z;
            }"#,
            "b=shigure_safe_scheme(Ch24R.B2)",
        ),
        (
            "rat_in_z",
            r#"shigure safe_scheme B3 {
              domain Z;
              origin static_analysis "src/mod.rs";
              vars [x];
              law lx: rat(1, 2) * x;
            }"#,
            "b=shigure_safe_scheme(Ch24R.B3)",
        ),
        (
            "missing_op_assign",
            r#"shigure safe_scheme B4 {
              domain Q;
              origin static_analysis "src/mod.rs";
              vars [x, y];
              operation f { x = x; }
            }"#,
            "b=shigure_safe_scheme(Ch24R.B4)",
        ),
        (
            "forbidden_var_pulled_back_poly",
            r#"shigure safe_scheme B5 {
              domain Q;
              origin static_analysis "src/mod.rs";
              vars [pulled_back_poly];
            }"#,
            "b=shigure_safe_scheme(Ch24R.B5)",
        ),
        (
            "forbidden_clause_initial_state_results",
            r#"shigure safe_scheme B6 {
              domain Q;
              origin static_analysis "src/mod.rs";
              vars [x];
              initial_state_results;
            }"#,
            "b=shigure_safe_scheme(Ch24R.B6)",
        ),
    ] {
        let (bd, bdef, blaw, bmap) = setup_workspace(&format!("ch24_rej_{tag}"), bad_body);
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
        if tag.starts_with("forbidden") {
            assert!(
                res.stderr.contains("conclusion") || res.stderr.contains("forbidden"),
                "{tag} expected conclusion-injection rejection message, got: {}",
                res.stderr
            );
        }
    }
}
