//! SHIGURE 第16章 §16.12・付録 C（`shigure integer_obstruction` / `shigure_integer_obstruction`）実バイナリ CLI E2E 統合テスト。

use crate::common::cli::{BinaryRun, arr, bin, get, run_binary, s, workdir};
use archsig_common::json::{JNode, JValue, parse};
use archsig_input::definition::check_definitions;
use std::path::{Path, PathBuf};

const CH16_ATOMS_JSON: &str = r#"{
  "format": "archsig.atom-definition/1",
  "semantics": "archsig/0.6.0",
  "vocabularies": [
    {
      "semantics": "archsig/0.6.0",
      "namespace": "Ch16Cli",
      "version": "1",
      "dependencies": [],
      "declarations": [
        {
          "kind": "entity",
          "name": "Ch16Cli.Mod",
          "meaning": "Chapter 16 CLI test entity.",
          "parameters": [],
          "fields": [
            { "name": "coeff", "type": "Z", "meaning": "Observed integer parameter." }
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
    let defs = check_definitions(&[("def0", CH16_ATOMS_JSON.as_bytes())]).unwrap();
    let digest = defs.vocabularies()["Ch16Cli"].digest.clone();
    let def_path = dir.join("ch16.atoms.json");
    let law_path = dir.join("ch16.law");
    let map_path = dir.join("ch16.archmap.json");
    std::fs::write(&def_path, CH16_ATOMS_JSON).unwrap();
    let law = format!(
        "law \"archsig.law/2\" semantics \"archsig/0.6.0\";\nreading Ch16R {{\n  use vocabulary Ch16Cli version \"1\" digest \"{digest}\";\n{law_body}\n}}\n"
    );
    std::fs::write(&law_path, law).unwrap();
    let map = format!(
        r#"{{
  "format": "archsig.archmap/2",
  "semantics": "archsig/0.6.0",
  "vocabularies": [{{"namespace":"Ch16Cli","version":"1","digest":"{digest}"}}],
  "sources": [{{"id":"s1","uri":"file://mod.rs","revision":"r1","digest":"sha256:0000000000000000000000000000000000000000000000000000000000000016"}}],
  "origins": [
    {{"id":"o_sa","mode":"observed","method":"ast","kind":"static_analysis","locations":[{{"source":"s1","path":"src/mod.rs","span":[1,10]}}]}}
  ],
  "snapshots": [{{
    "id": "snap1",
    "origin": "o_sa",
    "subjects": [{{"id":"m1","type":"Ch16Cli.Mod","origin":"o_sa"}}],
    "atoms": [
      {{"id":"a_coeff","subject":"m1","field":"Ch16Cli.Mod.coeff","value":"1","origin":"o_sa"}}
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
fn cli_ch16_ex_16_30_repair_and_zero_reflection_exit_1() {
    let law_body = r#"  shigure integer_obstruction Ex1630 {
    domain Z;
    origin static_analysis "src/mod.rs";
    complex S {
      dims [0, 1, 1];
      diff 1 = [[-2]];
    }
    target_complex T {
      dims [0, 1, 1];
      diff 1 = [[-2]];
    }
    repair_check {
      degree 2;
      cocycle [observed Ch16Cli.Mod.coeff];
    }
    zero_reflection {
      degree 2;
      map 1 = [[2]];
      map 2 = [[2]];
    }
  }"#;
    let (dir, def, law, map) = setup_workspace("ch16_ex_16_30", law_body);
    let (res, json) = run_cli(
        &dir,
        &def,
        &law,
        &map,
        &["io=shigure_integer_obstruction(Ch16R.Ex1630, snapshot=snap1)"],
        &[],
    );
    assert_eq!(res.code, 1, "expected exit 1, stdout={}", res.stdout);
    let shig = first_shigure(&json);
    assert_eq!(s(get(shig, "verdict")), "refuted");
    let rc = path(shig, &["integer_obstruction", "repair_check"]);
    assert_eq!(s(get(rc, "g_n")), "4");
    assert_eq!(s(&arr(get(rc, "rational_repair"))[0]), "-1/2");
    assert!(!bool_val(get(
        &arr(get(rc, "prime_power_checks"))[0],
        "solvable"
    )));
    assert!(!bool_val(get(rc, "snf_solvable")));
    assert!(bool_val(get(rc, "crt_agrees_with_snf")));

    let zr = path(shig, &["integer_obstruction", "zero_reflection"]);
    assert!(!bool_val(get(zr, "zero_reflecting")));
    assert!(bool_val(path(
        zr,
        &["non_reflection_witness", "not_coboundary_verified"]
    )));
}

#[test]
fn cli_ch16_solvable_crt_torsion_free_g2_and_zero_reflecting_exit_0() {
    let law_crt = r#"  shigure integer_obstruction CrtAndZr {
    domain Z;
    origin static_analysis "src/mod.rs";
    complex C {
      dims [2, 2];
      diff 0 = [[2, 0], [0, 3]];
    }
    target_complex D {
      dims [2, 2];
      diff 0 = [[2, 0], [0, 3]];
    }
    repair_check {
      degree 1;
      cocycle [4, -9];
    }
    zero_reflection {
      degree 1;
      map 0 = [[1, 0], [0, 1]];
      map 1 = [[1, 0], [0, 1]];
    }
  }"#;
    let (dir, def, law, map) = setup_workspace("ch16_crt_ok", law_crt);
    let (res, json) = run_cli(
        &dir,
        &def,
        &law,
        &map,
        &["c=shigure_integer_obstruction(Ch16R.CrtAndZr)"],
        &[],
    );
    assert_eq!(res.code, 0, "stdout={}", res.stdout);
    let shig = first_shigure(&json);
    assert_eq!(s(get(shig, "verdict")), "established");
    let rc = path(shig, &["integer_obstruction", "repair_check"]);
    assert_eq!(s(get(rc, "g_n")), "36");
    assert!(bool_val(get(rc, "crt_agrees_with_snf")));
    assert!(bool_val(path(
        shig,
        &["integer_obstruction", "zero_reflection", "zero_reflecting"]
    )));

    // Torsion-free A = (1, 1)^T with g_1 = 2
    let law_tf = r#"  shigure integer_obstruction TorsionFree {
    domain Z;
    origin static_analysis "src/mod.rs";
    complex C {
      dims [1, 2];
      diff 0 = [[1], [1]];
    }
    repair_check {
      degree 1;
      cocycle [3, 3];
    }
  }"#;
    let (dir_t, def_t, law_t, map_t) = setup_workspace("ch16_tf_g2", law_tf);
    let (res_t, json_t) = run_cli(
        &dir_t,
        &def_t,
        &law_t,
        &map_t,
        &["tf=shigure_integer_obstruction(Ch16R.TorsionFree)"],
        &[],
    );
    assert_eq!(res_t.code, 0, "stdout={}", res_t.stdout);
    assert_eq!(
        s(path(
            first_shigure(&json_t),
            &["integer_obstruction", "repair_check", "g_n"]
        )),
        "2"
    );
}

#[test]
fn cli_ch16_ex_c8_and_prop_c9_plus_modes_and_inspect() {
    let law_tri = r#"  shigure integer_obstruction TriangleC8 {
    domain Z;
    origin static_analysis "src/mod.rs";
    complex Tri {
      dims [3, 3];
      diff 0 = [[-1, 1, 0], [0, -1, 1], [1, 0, -1]];
    }
    period_bound {
      degree 1;
      cocycle [observed Ch16Cli.Mod.coeff, 0, 0];
    }
  }"#;
    let (dir, def, law, map) = setup_workspace("ch16_tri_c8", law_tri);
    let (res1, j1) = run_cli(
        &dir,
        &def,
        &law,
        &map,
        &["t=shigure_integer_obstruction(Ch16R.TriangleC8)"],
        &["--jobs", "1"],
    );
    let (res4, j4) = run_cli(
        &dir,
        &def,
        &law,
        &map,
        &["t=shigure_integer_obstruction(Ch16R.TriangleC8)"],
        &["--jobs", "4"],
    );
    assert_eq!(res1.code, 0, "stdout={}", res1.stdout);
    assert_eq!(res4.code, 0);
    assert_eq!(res1.stdout, res4.stdout);
    let pb = path(first_shigure(&j1), &["integer_obstruction", "period_bound"]);
    assert!(bool_val(get(pb, "alternating_product_verified")));
    assert_eq!(s(get(pb, "alternating_product_lhs")), "9");
    assert_eq!(s(get(pb, "period_lower_bound_sq")), "1/3");
    assert_eq!(s(get(pb, "harmonic_norm_sq")), "1/3");
    assert!(bool_val(get(pb, "lower_bound_satisfied")));
    let _ = j4;

    // --detail concise
    let concise = run_binary(
        &dir,
        &[
            "run",
            "--atom-definition",
            def.to_str().unwrap(),
            "--law",
            law.to_str().unwrap(),
            "--archmap",
            map.to_str().unwrap(),
            "--detail",
            "concise",
            "--ask",
            "t=shigure_integer_obstruction(Ch16R.TriangleC8)",
        ],
    );
    assert_eq!(concise.code, 0);

    // --format human
    let human = bin()
        .args([
            "run",
            "--atom-definition",
            def.to_str().unwrap(),
            "--law",
            law.to_str().unwrap(),
            "--archmap",
            map.to_str().unwrap(),
            "--format",
            "human",
            "--ask",
            "t=shigure_integer_obstruction(Ch16R.TriangleC8)",
        ])
        .output()
        .unwrap();
    assert_eq!(human.status.code(), Some(0));
    let human_stdout = String::from_utf8_lossy(&human.stdout);
    assert!(human_stdout.contains("integer_obstruction"));

    // inspect shows integer_obstruction_tasks
    let insp = run_binary(
        &dir,
        &[
            "inspect",
            "--atom-definition",
            def.to_str().unwrap(),
            "--law",
            law.to_str().unwrap(),
            "--archmap",
            map.to_str().unwrap(),
        ],
    );
    assert_eq!(insp.code, 0, "stdout={}", insp.stdout);
    let insp_json = parse(insp.stdout.as_bytes()).unwrap();
    assert_eq!(
        s(path(
            &insp_json,
            &["shigure_declarations", "integer_obstruction_tasks", "0"]
        )),
        "Ch16R.TriangleC8"
    );
}

#[test]
fn cli_ch16_fail_closed_exit_2_and_rejections_exit_65() {
    // 1. Non-Z domain -> exit 2
    let law_q = r#"  shigure integer_obstruction NonZ {
    domain Q;
    origin static_analysis "src/mod.rs";
    complex C { dims [1, 1]; diff 0 = [[2]]; }
    repair_check { degree 1; cocycle [1]; }
  }"#;
    let (dir_q, def_q, law_qp, map_q) = setup_workspace("ch16_non_z", law_q);
    let (res_q, jq) = run_cli(
        &dir_q,
        &def_q,
        &law_qp,
        &map_q,
        &["q=shigure_integer_obstruction(Ch16R.NonZ)"],
        &[],
    );
    assert_eq!(res_q.code, 2, "stdout={}", res_q.stdout);
    assert_eq!(
        s(path(first_shigure(&jq), &["silence_reason", "code"])),
        "unsupported_coeff_ring"
    );

    // 2. Limit exceeded -> exit 2
    let law_lim = r#"  shigure integer_obstruction Lim {
    domain Z;
    origin static_analysis "src/mod.rs";
    complex C { dims [2, 2]; diff 0 = [[2, 0], [0, 3]]; }
    repair_check { degree 1; cocycle [4, -9]; }
  }"#;
    let (dir_l, def_l, law_lp, map_l) = setup_workspace("ch16_lim", law_lim);
    let (res_l, jl) = run_cli(
        &dir_l,
        &def_l,
        &law_lp,
        &map_l,
        &["l=shigure_integer_obstruction(Ch16R.Lim)"],
        &["--shigure-limit", "max_int_obs_dim=1"],
    );
    assert_eq!(res_l.code, 2, "stdout={}", res_l.stdout);
    assert_eq!(
        s(path(first_shigure(&jl), &["silence_reason", "code"])),
        "resource_limit_exceeded"
    );

    // 3. Missing observation + needed($m) -> exit 2
    let dir_m = workdir("ch16_missing_obs");
    let defs = check_definitions(&[("def0", CH16_ATOMS_JSON.as_bytes())]).unwrap();
    let digest = defs.vocabularies()["Ch16Cli"].digest.clone();
    let def_m = dir_m.join("d.json");
    let law_m = dir_m.join("l.law");
    let map_m = dir_m.join("m.json");
    std::fs::write(&def_m, CH16_ATOMS_JSON).unwrap();
    std::fs::write(
        &law_m,
        format!(
            "law \"archsig.law/2\" semantics \"archsig/0.6.0\";\nreading Ch16R {{\n  use vocabulary Ch16Cli version \"1\" digest \"{digest}\";\n  shigure integer_obstruction Miss {{ domain Z; origin static_analysis \"a.rs\"; complex C {{ dims [1, 1]; diff 0 = [[2]]; }} repair_check {{ degree 1; cocycle [observed Ch16Cli.Mod.coeff]; }} }}\n}}\n"
        ),
    )
    .unwrap();
    std::fs::write(
        &map_m,
        format!(
            "{{\"format\":\"archsig.archmap/2\",\"semantics\":\"archsig/0.6.0\",\"vocabularies\":[{{\"namespace\":\"Ch16Cli\",\"version\":\"1\",\"digest\":\"{digest}\"}}],\"sources\":[{{\"id\":\"s1\",\"uri\":\"file://a.rs\",\"revision\":\"r1\",\"digest\":\"sha256:0000000000000000000000000000000000000000000000000000000000000016\"}}],\"origins\":[{{\"id\":\"o_sa\",\"mode\":\"observed\",\"method\":\"ast\",\"kind\":\"static_analysis\",\"locations\":[{{\"source\":\"s1\",\"path\":\"src/a.rs\",\"span\":[1,5]}}]}}],\"snapshots\":[{{\"id\":\"snap1\",\"origin\":\"o_sa\",\"subjects\":[{{\"id\":\"m1\",\"type\":\"Ch16Cli.Mod\",\"origin\":\"o_sa\"}}],\"atoms\":[]}}]}}"
        ),
    )
    .unwrap();
    let (res_m, jm) = run_cli(
        &dir_m,
        &def_m,
        &law_m,
        &map_m,
        &["m=shigure_integer_obstruction(Ch16R.Miss)", "n=needed($m)"],
        &[],
    );
    assert_eq!(res_m.code, 2, "stdout={}", res_m.stdout);
    assert_eq!(
        s(path(first_shigure(&jm), &["silence_reason", "code"])),
        "unobserved_dependency"
    );
    assert!(!bool_val(get(
        &arr(get(first_shigure(&jm), "applicability"))[0],
        "satisfied"
    )));
    assert_eq!(
        arr(path(
            &jm,
            &["answers", "1", "outputs", "plan", "requirements"]
        ))
        .len(),
        1
    );

    // 4. Exit 65 rejections: conclusion injection & non-cochain d^{k+1} d^k != 0
    for (tag, bad_body) in [
        (
            "concl",
            r#"  shigure integer_obstruction B1 { domain Z; origin static_analysis "a.rs"; complex C { dims [1, 1]; diff 0 = [[2]]; } repair_check { degree 1; cocycle [1]; g_n 4; } }"#,
        ),
        (
            "non_cochain",
            r#"  shigure integer_obstruction B1 { domain Z; origin static_analysis "a.rs"; complex C { dims [1, 1, 1]; diff 0 = [[1]]; diff 1 = [[1]]; } repair_check { degree 1; cocycle [1]; } }"#,
        ),
        (
            "target_len",
            r#"  shigure integer_obstruction B1 { domain Z; origin static_analysis "a.rs"; complex C { dims [1, 1]; diff 0 = [[2]]; } target_complex D { dims [1, 1, 1]; diff 0 = [[2]]; diff 1 = [[0]]; } zero_reflection { degree 1; map 0 = [[1]]; map 1 = [[1]]; } }"#,
        ),
    ] {
        let (dir_b, def_b, law_b, map_b) = setup_workspace(&format!("ch16_rej_{tag}"), bad_body);
        let chk = run_binary(
            &dir_b,
            &[
                "check",
                "--atom-definition",
                def_b.to_str().unwrap(),
                "--law",
                law_b.to_str().unwrap(),
                "--archmap",
                map_b.to_str().unwrap(),
            ],
        );
        assert_eq!(chk.code, 65, "check tag={tag}, stdout={}", chk.stdout);
        let rej = run_binary(
            &dir_b,
            &[
                "run",
                "--atom-definition",
                def_b.to_str().unwrap(),
                "--law",
                law_b.to_str().unwrap(),
                "--archmap",
                map_b.to_str().unwrap(),
                "--ask",
                "x=shigure_integer_obstruction(Ch16R.B1)",
            ],
        );
        assert_eq!(rej.code, 65, "tag={tag}, stdout={}", rej.stdout);
    }
    let _ = bin();
}
