//! SHIGURE 第11章 §11.12（`shigure open_repair` / `shigure_open_repair`）実バイナリ CLI E2E 統合テスト。

use crate::common::cli::{BinaryRun, arr, bin, get, run_binary, s, workdir};
use archsig_common::json::{JNode, JValue, parse};
use archsig_input::definition::check_definitions;
use std::path::{Path, PathBuf};

const CH11_ATOMS_JSON: &str = r#"{
  "format": "archsig.atom-definition/1",
  "semantics": "archsig/0.6.0",
  "vocabularies": [
    {
      "semantics": "archsig/0.6.0",
      "namespace": "Ch11Cli",
      "version": "1",
      "dependencies": [],
      "declarations": [
        {
          "kind": "entity",
          "name": "Ch11Cli.Mod",
          "meaning": "Chapter 11 CLI test entity.",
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
    let defs = check_definitions(&[("def0", CH11_ATOMS_JSON.as_bytes())]).unwrap();
    let digest = defs.vocabularies()["Ch11Cli"].digest.clone();
    let def_path = dir.join("ch11.atoms.json");
    let law_path = dir.join("ch11.law");
    let map_path = dir.join("ch11.archmap.json");
    std::fs::write(&def_path, CH11_ATOMS_JSON).unwrap();
    let law = format!(
        "law \"archsig.law/2\" semantics \"archsig/0.6.0\";\nreading Ch11R {{\n  use vocabulary Ch11Cli version \"1\" digest \"{digest}\";\n{law_body}\n}}\n"
    );
    std::fs::write(&law_path, law).unwrap();
    let map = format!(
        r#"{{
  "format": "archsig.archmap/2",
  "semantics": "archsig/0.6.0",
  "vocabularies": [{{"namespace":"Ch11Cli","version":"1","digest":"{digest}"}}],
  "sources": [{{"id":"s1","uri":"file://mod.rs","revision":"r1","digest":"sha256:0000000000000000000000000000000000000000000000000000000000000011"}}],
  "origins": [
    {{"id":"o_sa","mode":"observed","method":"ast","kind":"static_analysis","locations":[{{"source":"s1","path":"src/mod.rs","span":[1,10]}}]}}
  ],
  "snapshots": [{{
    "id": "snap1",
    "origin": "o_sa",
    "subjects": [{{"id":"m1","type":"Ch11Cli.Mod","origin":"o_sa"}}],
    "atoms": [
      {{"id":"a_coeff","subject":"m1","field":"Ch11Cli.Mod.coeff","value":["2","1"],"origin":"o_sa"}}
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
    let json = parse(res.stdout.as_bytes())
        .unwrap_or_else(|e| panic!("invalid JSON ({e:?}): {}", res.stdout));
    (res, json)
}

fn first_shigure(json: &JNode) -> &JNode {
    path(json, &["answers", "0", "outputs", "shigure"])
}

#[test]
fn cli_ch11_closed_impossibility_q_and_f3_with_ambient_pullback() {
    let body_q = r#"  shigure open_repair ImpQ {
    domain Q;
    origin static_analysis "src/mod.rs";
    closed_impossibility {
      kernel_dim 1;
      vertices [u, v, w];
      fixed_vertices [u];
      permission_inclusion = true;
      edge e1: u -> v fixed local_allowed = false ambient_allowed = false;
      edge e2: v -> w candidate local_allowed = false ambient_allowed = false;
      edge e3: u -> w candidate local_allowed = true ambient_allowed = true;
      face f1: [e1, e2] = [e3] defect [0];
      face f2: [e1, e2] = [e3] defect [2];
      ambient_extension {
        extra_vertices [ext_z];
        extra_fixed_vertices [ext_z];
        edge e_ext: w -> ext_z candidate ambient_allowed = true;
        face f_ext: [e1, e2, e_ext] = [e3, e_ext] defect [0];
      }
    }
  }"#;
    let (dir, def, law, map) = setup_workspace("ch11_imp_q", body_q);
    let (res, json) = run_cli(
        &dir,
        &def,
        &law,
        &map,
        &["q1=shigure_open_repair(Ch11R.ImpQ)"],
        &[],
    );
    assert_eq!(res.code, 1, "{}", res.stderr);
    let shig = first_shigure(&json);
    assert_eq!(s(get(shig, "verdict")), "refuted");
    let ci = path(shig, &["open_repair", "closed_impossibility"]);
    assert!(bool_val(get(ci, "impossibility_confirmed")));
    assert_eq!(s(get(ci, "dual_pairing")), "1");
    assert!(bool_val(get(ci, "ambient_pullback_verified")));
    assert!(bool_val(path(ci, &["reevaluation", "matched"])));

    let body_f3 = body_q.replace("domain Q;", "domain Fp(3);");
    let (dir2, def2, law2, map2) = setup_workspace("ch11_imp_f3", &body_f3);
    let (res2, json2) = run_cli(
        &dir2,
        &def2,
        &law2,
        &map2,
        &["q1=shigure_open_repair(Ch11R.ImpQ)"],
        &[],
    );
    assert_eq!(res2.code, 1, "{}", res2.stderr);
    let ci2 = path(
        first_shigure(&json2),
        &["open_repair", "closed_impossibility"],
    );
    assert!(bool_val(get(ci2, "impossibility_confirmed")));
    assert_eq!(s(get(ci2, "dual_pairing")), "1");
    assert!(bool_val(get(ci2, "ambient_pullback_verified")));
}

#[test]
fn cli_ch11_permission_inclusion_leak_boundary_and_nonlinear_return_exit_2() {
    let body_perm = r#"  shigure open_repair PermFail {
    domain Q;
    origin static_analysis "src/mod.rs";
    closed_impossibility {
      kernel_dim 1;
      vertices [u, v];
      fixed_vertices [u];
      edge e1: u -> v candidate local_allowed = false ambient_allowed = true;
      face f1: [e1] = [e1] defect [1];
    }
  }"#;
    let (dir, def, law, map) = setup_workspace("ch11_perm_fail", body_perm);
    let (res, json) = run_cli(
        &dir,
        &def,
        &law,
        &map,
        &["p1=shigure_open_repair(Ch11R.PermFail)"],
        &[],
    );
    assert_eq!(res.code, 2, "{}", res.stderr);
    let shig = first_shigure(&json);
    assert_eq!(s(get(shig, "verdict")), "undetermined");
    assert_eq!(
        s(path(shig, &["silence_reason", "condition"])),
        "permission_inclusion"
    );

    let body_leak = r#"  shigure open_repair LeakXY {
    domain Q;
    origin static_analysis "src/mod.rs";
    internal_replace {
      shared_vars [w];
      external_vars [ext_y];
      before {
        internal_vars [x];
        law l1: x = ext_y;
      }
      after {
        internal_vars [x];
        law l2: x = 0;
      }
    }
  }"#;
    let (dir2, def2, law2, map2) = setup_workspace("ch11_leak_xy", body_leak);
    let (res2, json2) = run_cli(
        &dir2,
        &def2,
        &law2,
        &map2,
        &["k1=shigure_open_repair(Ch11R.LeakXY)"],
        &[],
    );
    assert_eq!(res2.code, 2, "{}", res2.stderr);
    let shig2 = first_shigure(&json2);
    assert_eq!(
        s(path(shig2, &["silence_reason", "condition"])),
        "closed_cover_law_dependency"
    );
    assert!(!bool_val(path(
        shig2,
        &["open_repair", "internal_replace", "closed_cover_valid"]
    )));

    let body_nl = r#"  shigure open_repair NonLin {
    domain Q;
    origin static_analysis "src/mod.rs";
    internal_replace {
      shared_vars [z];
      before {
        internal_vars [y];
        law l1: z = pow(y, 2);
      }
      after {
        internal_vars [y];
        law l2: z = y;
      }
    }
  }"#;
    let (dir3, def3, law3, map3) = setup_workspace("ch11_nonlin", body_nl);
    let (res3, json3) = run_cli(
        &dir3,
        &def3,
        &law3,
        &map3,
        &["n1=shigure_open_repair(Ch11R.NonLin)"],
        &[],
    );
    assert_eq!(res3.code, 2, "{}", res3.stderr);
    assert_eq!(
        s(path(
            first_shigure(&json3),
            &["silence_reason", "condition"]
        )),
        "affine_family_laws"
    );
}

#[test]
fn cli_ch11_replace_f3_subdivision_iso_and_counterexamples() {
    let body = r#"  shigure open_repair F3Eq {
    domain Fp(3);
    origin static_analysis "src/mod.rs";
    internal_replace {
      shared_vars [z];
      before {
        internal_vars [y];
        internal_candidates [y];
        law l1: z = y;
      }
      after {
        internal_vars [y];
        internal_candidates [y];
        law l2: z = 2 * y;
      }
      scope empty { before_allowed []; after_allowed []; }
      scope full { before_allowed [y]; after_allowed [y]; }
    }
  }
  shigure open_repair F3Diff {
    domain Fp(3);
    origin static_analysis "src/mod.rs";
    internal_replace {
      shared_vars [z];
      before {
        internal_vars [y];
        internal_candidates [y];
        law l1: z = y;
      }
      after {
        internal_vars [y];
        internal_candidates [y];
        law l2: z = y - 1;
      }
      scope full { before_allowed []; after_allowed []; }
    }
  }
  shigure open_repair SubOk {
    domain Q;
    origin static_analysis "src/mod.rs";
    internal_replace {
      shared_vars [z];
      before { internal_vars [e]; law l1: z = e; }
      after { internal_vars [e1, e2]; law l2: z = e2 + 2 * e1; }
      subdivision {
        replaced_edge e;
        split_edges [e1, e2];
        transport_factor 2;
        new_vertex_fixed = false;
      }
    }
  }
  shigure open_repair SubFixed {
    domain Q;
    origin static_analysis "src/mod.rs";
    internal_replace {
      shared_vars [z];
      before { internal_vars [e]; law l1: z = e; }
      after { internal_vars [e1, e2]; law l2: z = e2 + 2 * e1; }
      subdivision {
        replaced_edge e;
        split_edges [e1, e2];
        transport_factor 2;
        new_vertex_fixed = true;
      }
    }
  }
  shigure open_repair IsoOk {
    domain Q;
    origin static_analysis "src/mod.rs";
    internal_replace {
      shared_vars [z];
      before { internal_vars [y]; law l1: z = y; }
      after { internal_vars [w]; law l2: z = w + 1; }
      strict_iso {
        forward { w = y - 1; }
        backward { y = w + 1; }
      }
    }
  }"#;
    let (dir, def, law, map) = setup_workspace("ch11_replace_cases", body);

    let (r_f3, j_f3) = run_cli(
        &dir,
        &def,
        &law,
        &map,
        &["a=shigure_open_repair(Ch11R.F3Eq)"],
        &[],
    );
    assert_eq!(r_f3.code, 0, "{}", r_f3.stderr);
    let ir_f3 = path(first_shigure(&j_f3), &["open_repair", "internal_replace"]);
    assert!(bool_val(get(ir_f3, "all_shared_relations_equal")));

    let (r_diff, j_diff) = run_cli(
        &dir,
        &def,
        &law,
        &map,
        &["a=shigure_open_repair(Ch11R.F3Diff)"],
        &[],
    );
    assert_eq!(r_diff.code, 1, "{}", r_diff.stderr);
    let ce = path(
        first_shigure(&j_diff),
        &[
            "open_repair",
            "internal_replace",
            "scope_results",
            "0",
            "pinning_counterexample",
        ],
    );
    assert!(!s(get(ce, "side_realizable")).is_empty());

    let (r_sub, j_sub) = run_cli(
        &dir,
        &def,
        &law,
        &map,
        &["a=shigure_open_repair(Ch11R.SubOk)"],
        &[],
    );
    assert_eq!(r_sub.code, 0, "{}", r_sub.stderr);
    let ir_sub = path(first_shigure(&j_sub), &["open_repair", "internal_replace"]);
    assert!(bool_val(get(ir_sub, "subdivision_verified")));
    assert!(bool_val(get(ir_sub, "groupoid_equivalent")));

    let (r_fix, j_fix) = run_cli(
        &dir,
        &def,
        &law,
        &map,
        &["a=shigure_open_repair(Ch11R.SubFixed)"],
        &[],
    );
    assert_eq!(r_fix.code, 1, "{}", r_fix.stderr);
    let ir_fix = path(first_shigure(&j_fix), &["open_repair", "internal_replace"]);
    assert!(!bool_val(get(ir_fix, "subdivision_verified")));
    assert!(!bool_val(get(ir_fix, "groupoid_equivalent")));

    let (r_iso, j_iso) = run_cli(
        &dir,
        &def,
        &law,
        &map,
        &["a=shigure_open_repair(Ch11R.IsoOk)"],
        &[],
    );
    assert_eq!(r_iso.code, 0, "{}", r_iso.stderr);
    let ir_iso = path(first_shigure(&j_iso), &["open_repair", "internal_replace"]);
    assert!(bool_val(get(ir_iso, "strict_iso_verified")));
    assert!(bool_val(get(ir_iso, "groupoid_equivalent")));
}

#[test]
fn cli_ch11_jobs_determinism_concise_human_inspect_needed_limits_and_exit_65() {
    let body = r#"  shigure open_repair PlanCase {
    domain Q;
    origin static_analysis "src/mod.rs";
    internal_replace {
      shared_vars [z];
      before { internal_vars [e]; law l1: z = e; }
      after { internal_vars [e1, e2]; law l2: z = e2 + 1 * e1; }
      scope s1 { before_allowed []; after_allowed []; }
      scope s2 { before_allowed []; after_allowed []; }
      subdivision {
        replaced_edge e;
        split_edges [e1, e2];
        transport_factor 1;
        new_vertex_fixed = false;
      }
    }
  }"#;
    let (dir, def, law, map) = setup_workspace("ch11_cli_modes", body);

    let (r_j1, _) = run_cli(
        &dir,
        &def,
        &law,
        &map,
        &["u=shigure_open_repair(Ch11R.PlanCase)"],
        &["--jobs", "1"],
    );
    let (r_j4, _) = run_cli(
        &dir,
        &def,
        &law,
        &map,
        &["u=shigure_open_repair(Ch11R.PlanCase)"],
        &["--jobs", "4"],
    );
    assert_eq!(r_j1.code, 0);
    assert_eq!(r_j1.stdout, r_j4.stdout);

    let r_concise = run_binary(
        &dir,
        &[
            "run",
            "--atom-definition",
            def.to_str().unwrap(),
            "--law",
            law.to_str().unwrap(),
            "--archmap",
            map.to_str().unwrap(),
            "--ask",
            "u=shigure_open_repair(Ch11R.PlanCase)",
            "--detail",
            "concise",
        ],
    );
    assert_eq!(r_concise.code, 0);

    let out_human = bin()
        .args([
            "run",
            "--atom-definition",
            def.to_str().unwrap(),
            "--law",
            law.to_str().unwrap(),
            "--archmap",
            map.to_str().unwrap(),
            "--ask",
            "u=shigure_open_repair(Ch11R.PlanCase)",
            "--format",
            "human",
        ])
        .output()
        .unwrap();
    assert_eq!(out_human.status.code(), Some(0));
    let human_stdout = String::from_utf8_lossy(&out_human.stdout);
    assert!(human_stdout.contains("open_repair"), "{human_stdout}");

    let r_needed = run_binary(
        &dir,
        &[
            "run",
            "--atom-definition",
            def.to_str().unwrap(),
            "--law",
            law.to_str().unwrap(),
            "--archmap",
            map.to_str().unwrap(),
            "--ask",
            "u=shigure_open_repair(Ch11R.PlanCase)",
            "--ask",
            "p=needed($u)",
        ],
    );
    assert_eq!(r_needed.code, 0, "{}", r_needed.stderr);

    let r_insp = run_binary(
        &dir,
        &[
            "inspect",
            "--atom-definition",
            def.to_str().unwrap(),
            "--law",
            law.to_str().unwrap(),
        ],
    );
    assert_eq!(r_insp.code, 0);
    let insp_json = parse(r_insp.stdout.as_bytes()).unwrap();
    assert_eq!(
        s(path(
            &insp_json,
            &["shigure_declarations", "open_repair_tasks", "0"]
        )),
        "Ch11R.PlanCase"
    );

    let (r_lim_c, j_lim_c) = run_cli(
        &dir,
        &def,
        &law,
        &map,
        &["u=shigure_open_repair(Ch11R.PlanCase)"],
        &["--shigure-limit", "max_open_repair_cells=1"],
    );
    assert_eq!(r_lim_c.code, 2);
    assert_eq!(
        s(path(first_shigure(&j_lim_c), &["silence_reason", "code"])),
        "resource_limit_exceeded"
    );

    let (r_lim_s, j_lim_s) = run_cli(
        &dir,
        &def,
        &law,
        &map,
        &["u=shigure_open_repair(Ch11R.PlanCase)"],
        &["--shigure-limit", "max_open_repair_scopes=1"],
    );
    assert_eq!(r_lim_s.code, 2);
    assert_eq!(
        s(path(first_shigure(&j_lim_s), &["silence_reason", "code"])),
        "resource_limit_exceeded"
    );

    for (tag, bad_body) in [
        (
            "nonclosed",
            r#"  shigure open_repair B1 { domain Q; origin static_analysis "a.rs"; closed_impossibility { kernel_dim 1; vertices [u, v]; edge e1: u -> v candidate; face f1: [missing_e] = [e1] defect [0]; } }"#,
        ),
        (
            "forbidden",
            r#"  shigure open_repair B2 { domain Q; origin static_analysis "a.rs"; closed_impossibility { kernel_dim 1; vertices [u, v]; dual_pairing = 1; edge e1: u -> v candidate; face f1: [e1] = [e1] defect [0]; } }"#,
        ),
        (
            "dim",
            r#"  shigure open_repair B3 { domain Q; origin static_analysis "a.rs"; closed_impossibility { kernel_dim 2; vertices [u, v]; edge e1: u -> v candidate; face f1: [e1] = [e1] defect [0]; } }"#,
        ),
    ] {
        let (bd, bdef, blaw, bmap) = setup_workspace(&format!("ch11_bad_{tag}"), bad_body);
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
                "x=shigure_open_repair(B1)",
            ],
        );
        assert_eq!(r_bad.code, 65, "tag={tag}: {}", r_bad.stderr);
    }
}
