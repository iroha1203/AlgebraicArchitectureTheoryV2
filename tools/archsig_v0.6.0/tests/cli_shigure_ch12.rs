//! SHIGURE 第12章（`shigure multi_lift` / `shigure_multi_lift`）実バイナリ CLI E2E 統合テスト。

use crate::common::cli::{BinaryRun, arr, bin, get, run_binary, s, workdir};
use archsig_common::json::{JNode, JValue, parse};
use archsig_input::definition::check_definitions;
use std::path::{Path, PathBuf};

const CH12_ATOMS_JSON: &str = r#"{
  "format": "archsig.atom-definition/1",
  "semantics": "archsig/0.6.0",
  "vocabularies": [
    {
      "semantics": "archsig/0.6.0",
      "namespace": "Ch12Cli",
      "version": "1",
      "dependencies": [],
      "declarations": [
        {
          "kind": "entity",
          "name": "Ch12Cli.Mod",
          "meaning": "Chapter 12 CLI test entity.",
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
        JValue::Num(n) => n.parse::<u64>().expect("valid nat"),
        other => panic!("expected nat, got {other:?}"),
    }
}

fn setup_workspace(name: &str, law_body: &str) -> (PathBuf, PathBuf, PathBuf, PathBuf) {
    let dir = workdir(name);
    let defs = check_definitions(&[("def0", CH12_ATOMS_JSON.as_bytes())]).unwrap();
    let digest = defs.vocabularies()["Ch12Cli"].digest.clone();
    let def_path = dir.join("ch12.atoms.json");
    let law_path = dir.join("ch12.law");
    let map_path = dir.join("ch12.archmap.json");
    std::fs::write(&def_path, CH12_ATOMS_JSON).unwrap();
    let law = format!(
        "law \"archsig.law/2\" semantics \"archsig/0.6.0\";\nreading Ch12R {{\n  use vocabulary Ch12Cli version \"1\" digest \"{digest}\";\n{law_body}\n}}\n"
    );
    std::fs::write(&law_path, law).unwrap();
    let map = format!(
        r#"{{
  "format": "archsig.archmap/2",
  "semantics": "archsig/0.6.0",
  "vocabularies": [{{"namespace":"Ch12Cli","version":"1","digest":"{digest}"}}],
  "sources": [{{"id":"s1","uri":"file://mod.rs","revision":"r1","digest":"sha256:0000000000000000000000000000000000000000000000000000000000000012"}}],
  "origins": [
    {{"id":"o_sa","mode":"observed","method":"ast","kind":"static_analysis","locations":[{{"source":"s1","path":"src/mod.rs","span":[1,10]}}]}},
    {{"id":"o_rt","mode":"observed","method":"probe","kind":"runtime_observation","locations":[{{"source":"s1","path":"src/rt.rs","span":[1,10]}}]}}
  ],
  "snapshots": [{{
    "id": "snap1",
    "origin": "o_sa",
    "subjects": [{{"id":"m1","type":"Ch12Cli.Mod","origin":"o_sa"}}],
    "atoms": [
      {{"id":"a_coeff","subject":"m1","field":"Ch12Cli.Mod.coeff","value":["1","1"],"origin":"o_rt"}}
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
    let parsed = parse(out.stdout.as_bytes()).unwrap_or_else(|e| {
        panic!(
            "stdout must be valid json (code={}, stderr={}): {e:?}",
            out.code, out.stderr
        )
    });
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
fn cli_shigure_multi_lift_e2e_triple_future_overlap_and_determinism() {
    let law_body = r#"
  shigure multi_lift Ex1217Q {
    domain Q;
    origin static_analysis "src/mod.rs";
    coord k observed Ch12Cli.Mod.coeff;
    triple_lift {
      vars [x1, x2, x3, y];
      law cubic: k * x1 * x2 * x3 - pow(y, 2) = 0;
      base_point { x1 = 0; x2 = 0; x3 = 0; y = 0; }
      direction v1 { x1 = -1; x2 = 0; x3 = 0; y = 0; }
      direction v2 { x1 = 0; x2 = -1; x3 = 0; y = 0; }
      direction v3 { x1 = 0; x2 = 0; x3 = -1; y = 0; }
    }
  }

  shigure multi_lift Ex1217Fp2 {
    domain Fp(2);
    origin static_analysis "src/mod.rs";
    triple_lift {
      vars [x1, x2, x3, y];
      law cubic: x1 * x2 * x3 - pow(y, 2) = 0;
      base_point { x1 = 0; x2 = 0; x3 = 0; y = 0; }
      direction v1 { x1 = 1; x2 = 0; x3 = 0; y = 0; }
      direction v2 { x1 = 0; x2 = 1; x3 = 0; y = 0; }
      direction v3 { x1 = 0; x2 = 0; x3 = 1; y = 0; }
    }
  }

  shigure multi_lift Ex1217Fp3 {
    domain Fp(3);
    origin static_analysis "src/mod.rs";
    triple_lift {
      vars [x1, x2, x3, y];
      law cubic: x1 * x2 * x3 - pow(y, 2) = 0;
      base_point { x1 = 0; x2 = 0; x3 = 0; y = 0; }
      direction v1 { x1 = 2; x2 = 0; x3 = 0; y = 0; }
      direction v2 { x1 = 0; x2 = 2; x3 = 0; y = 0; }
      direction v3 { x1 = 0; x2 = 0; x3 = 2; y = 0; }
    }
  }

  shigure multi_lift UvShiftR3 {
    domain Q;
    origin static_analysis "src/mod.rs";
    triple_lift {
      vars [x1, x2, x3, x4];
      law rel: x1 * x2 * x3 - x3 * x4 = 0;
      base_point { x1 = 0; x2 = 0; x3 = 0; x4 = 0; }
      direction v1 { x1 = 1; x2 = 0; x3 = 0; x4 = 0; }
      direction v2 { x1 = 0; x2 = 1; x3 = 0; x4 = 0; }
      direction v3 { x1 = 0; x2 = 0; x3 = 1; x4 = 0; }
    }
  }

  shigure multi_lift Char2Square {
    domain Fp(2);
    origin static_analysis "src/mod.rs";
    triple_lift {
      vars [x, y];
      law sq: pow(x, 2) = 0;
      base_point { x = 0; y = 0; }
      direction v_obs { x = 1; y = 0; }
      direction v_free { x = 0; y = 1; }
    }
  }

  shigure multi_lift FutureEx {
    domain Q;
    origin static_analysis "src/mod.rs";
    future_req {
      req_vars [t];
      internal_vars [x, y];
      law nodal: x * y - t = 0;
      base_ring_contrast "Z vs Q: smooth away from origin";
      candidate smooth_pt { t = 0; x = 1; y = 0; }
      candidate sing_pt { t = 0; x = 0; y = 0; }
      requirement tau { t = 1; }
      theory_comparison narrowed { extra_law lock_x: x - 1 = 0; }
    }
  }

  shigure multi_lift S3AndCech {
    domain Q;
    origin static_analysis "src/mod.rs";
    nonabelian_overlap {
      elements [e, r, r2, s, sr, sr2];
      identity e;
      mul_table [
        [e, r, r2, s, sr, sr2],
        [r, r2, e, sr2, s, sr],
        [r2, e, r, sr, sr2, s],
        [s, sr, sr2, e, r, r2],
        [sr, sr2, s, r2, e, r],
        [sr2, s, sr, r, r2, e]
      ];
      patches [U0, U1, U2];
      effective_descent = true;
      transition (U0, U1) = r;
      transition (U0, U2) = s;
      transition (U1, U2) = s;
    }
  }

  shigure multi_lift Z3Cech {
    domain Q;
    origin static_analysis "src/mod.rs";
    nonabelian_overlap {
      elements [e0, g1, g2];
      identity e0;
      mul_table [[e0, g1, g2], [g1, g2, e0], [g2, e0, g1]];
      patches [P0, P1, P2];
      effective_descent = true;
      transition (P0, P1) = g1;
      transition (P0, P2) = g2;
      transition (P1, P2) = g1;
    }
  }
"#;
    let (dir, def, law, map) = setup_workspace("ch12_e2e_ok", law_body);

    // 1. Refuted Ex1217 over Q, Fp(2), Fp(3) -> exit 1
    for (tag, decl) in [
        ("q", "Ch12R.Ex1217Q"),
        ("fp2", "Ch12R.Ex1217Fp2"),
        ("fp3", "Ch12R.Ex1217Fp3"),
    ] {
        let ask = format!("{tag}=shigure_multi_lift({decl}, snapshot=snap1)");
        let (run, json) = run_cli(&dir, &def, &law, &map, &[&ask], &[]);
        assert_eq!(run.code, 1, "stderr: {}", run.stderr);
        let sh = answer_shigure(&json, tag);
        assert_eq!(s(get(sh, "verdict")), "refuted");
        let tl = get(get(sh, "multi_lift"), "triple_lift");
        for p in arr(get(tl, "pair_results")) {
            assert!(bool_val(get(p, "mixed_obstruction_zero")));
            assert!(bool_val(get(p, "verified")));
        }
        let tri = &arr(get(tl, "triple_results"))[0];
        assert!(!bool_val(get(tri, "triple_lift_exists")));
        assert_eq!(nat_val(get(tri, "quotient_obstruction_dim")), 1);
        assert!(bool_val(get(tri, "r3_verified")));
        let clauses = arr(get(get(sh, "provenance"), "clauses"));
        assert!(clauses.iter().any(|c| s(c) == "aat:part4:12.16"));
    }

    // 2. U_v shift + Char2 + S3 + Z3 established, FutureEx refuted (sing_pt fails)
    let (run_uv, j_uv) = run_cli(
        &dir,
        &def,
        &law,
        &map,
        &[
            "uv=shigure_multi_lift(Ch12R.UvShiftR3)",
            "c2=shigure_multi_lift(Ch12R.Char2Square)",
            "s3=shigure_multi_lift(Ch12R.S3AndCech)",
            "z3=shigure_multi_lift(Ch12R.Z3Cech)",
        ],
        &[],
    );
    assert_eq!(run_uv.code, 0, "stderr: {}", run_uv.stderr);
    let tri_uv = &arr(get(
        get(
            get(answer_shigure(&j_uv, "uv"), "multi_lift"),
            "triple_lift",
        ),
        "triple_results",
    ))[0];
    assert!(!bool_val(get(tri_uv, "direct_fixed_pair_liftable")));
    assert!(bool_val(get(tri_uv, "triple_lift_exists")));
    assert_eq!(nat_val(get(tri_uv, "indeterminacy_dim")), 1);
    assert!(bool_val(get(tri_uv, "r3_verified")));

    let c2_ord2 = arr(get(
        get(
            get(answer_shigure(&j_uv, "c2"), "multi_lift"),
            "triple_lift",
        ),
        "single_param_order2",
    ));
    assert!(!bool_val(get(&c2_ord2[0], "order2_liftable")));
    assert!(bool_val(get(&c2_ord2[1], "order2_liftable")));

    let s3_ov = get(
        get(answer_shigure(&j_uv, "s3"), "multi_lift"),
        "nonabelian_overlap",
    );
    assert!(!bool_val(get(s3_ov, "group_is_abelian")));
    assert!(bool_val(get(s3_ov, "gluing_correction_exists")));
    let z3_ov = get(
        get(answer_shigure(&j_uv, "z3"), "multi_lift"),
        "nonabelian_overlap",
    );
    assert!(bool_val(get(z3_ov, "group_is_abelian")));
    assert!(bool_val(get(z3_ov, "abelian_cech_coincides")));

    let (run_fut, j_fut) = run_cli(
        &dir,
        &def,
        &law,
        &map,
        &["fr=shigure_multi_lift(Ch12R.FutureEx)"],
        &[],
    );
    assert_eq!(run_fut.code, 1);
    let fr = get(
        get(answer_shigure(&j_fut, "fr"), "multi_lift"),
        "future_req",
    );
    assert_eq!(
        s(get(fr, "base_ring_contrast")),
        "Z vs Q: smooth away from origin"
    );
    let cands = arr(get(fr, "candidates"));
    assert!(bool_val(get(&cands[0], "smooth_chart_exists")));
    let rl0 = &arr(get(&cands[0], "requirement_lifts"))[0];
    assert!(!arr(get(rl0, "jt_tau_vector")).is_empty());
    assert!(!arr(get(rl0, "solution_u")).is_empty());
    let minor0 = &arr(get(&cands[0], "nonzero_minors"))[0];
    assert_eq!(arr(get(minor0, "eq_indices")).len(), 1);
    assert!(!bool_val(get(&cands[1], "smooth_chart_exists")));
    let tc = &arr(get(&cands[0], "theory_comparisons"))[0];
    assert!(!bool_val(get(tc, "first_order_invariants_match")));
    assert!(!bool_val(get(tc, "ideals_globally_equal")));
    assert!(!bool_val(get(tc, "presentation_equivalent")));
    assert!(!arr(get(tc, "lost_tangent_directions")).is_empty());

    // 3. --jobs 1 vs --jobs 4 determinism + --detail concise + --format human
    let (r_j1, _) = run_cli(
        &dir,
        &def,
        &law,
        &map,
        &["uv=shigure_multi_lift(Ch12R.UvShiftR3)"],
        &["--jobs", "1"],
    );
    let (r_j4, _) = run_cli(
        &dir,
        &def,
        &law,
        &map,
        &["uv=shigure_multi_lift(Ch12R.UvShiftR3)"],
        &["--jobs", "4"],
    );
    assert_eq!(r_j1.stdout, r_j4.stdout);

    let (r_con, j_con) = run_binary(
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
            "uv=shigure_multi_lift(Ch12R.UvShiftR3)",
            "--detail",
            "concise",
        ],
    )
    .into_tuple();
    assert_eq!(r_con, 0);
    let sh_c = answer_shigure(&j_con, "uv");
    assert!(get(sh_c, "multi_lift").value != JValue::Null);

    let human = bin()
        .current_dir(&dir)
        .args([
            "run",
            "--atom-definition",
            def.to_str().unwrap(),
            "--law",
            law.to_str().unwrap(),
            "--archmap",
            map.to_str().unwrap(),
            "--ask",
            "uv=shigure_multi_lift(Ch12R.UvShiftR3)",
            "--format",
            "human",
        ])
        .output()
        .expect("human run");
    assert_eq!(human.status.code(), Some(0));
    let h_str = String::from_utf8(human.stdout).unwrap();
    assert!(h_str.contains("multi_lift") && h_str.contains("established"));
}

trait BinaryRunExt {
    fn into_tuple(self) -> (i32, JNode);
}
impl BinaryRunExt for BinaryRun {
    fn into_tuple(self) -> (i32, JNode) {
        let code = self.code;
        let json = parse(self.stdout.as_bytes()).expect("valid json");
        (code, json)
    }
}

#[test]
fn cli_shigure_multi_lift_limits_needed_descent_and_rejections() {
    let law_body = r#"
  shigure multi_lift Ex1219NoDescent {
    domain Q;
    origin static_analysis "src/mod.rs";
    nonabelian_overlap {
      elements [e, g];
      identity e;
      mul_table [[e, g], [g, e]];
      patches [U0, U1, U2];
      effective_descent = false;
      transition (U0, U1) = e;
      transition (U0, U2) = e;
      transition (U1, U2) = e;
    }
  }

  shigure multi_lift OverlapLimitTest {
    domain Q;
    origin static_analysis "src/mod.rs";
    nonabelian_overlap {
      elements [e, g];
      identity e;
      mul_table [[e, g], [g, e]];
      patches [U0, U1, U2];
      effective_descent = true;
      transition (U0, U1) = e;
      transition (U0, U2) = e;
      transition (U1, U2) = e;
    }
  }

  shigure multi_lift FittingLimitTest {
    domain Q;
    origin static_analysis "src/mod.rs";
    future_req {
      req_vars [t];
      internal_vars [x1, x2, x3, x4];
      law l1: x1 * x2 - t = 0;
      law l2: x3 * x4 - t = 0;
      candidate c0 { t = 0; x1 = 1; x2 = 0; x3 = 1; x4 = 0; }
    }
  }

  shigure multi_lift MissingSlot {
    domain Q;
    origin static_analysis "src/mod.rs";
    triple_lift {
      vars [x];
      law l1: x = 0;
      base_point { x = observed Ch12Cli.Mod.hidden; }
      direction v1 { x = 1; }
      direction v2 { x = 0; }
    }
  }
"#;
    let (dir, def, law, map) = setup_workspace("ch12_e2e_limits", law_body);

    // Ex 12.19 + needed($u) -> exit 2
    let (r_nd, j_nd) = run_cli(
        &dir,
        &def,
        &law,
        &map,
        &["nd=shigure_multi_lift(Ch12R.Ex1219NoDescent)"],
        &[],
    );
    assert_eq!(r_nd.code, 2);
    assert_eq!(
        s(get(
            get(answer_shigure(&j_nd, "nd"), "silence_reason"),
            "code"
        )),
        "applicability_condition_not_met"
    );

    let (r_need, j_need) = run_cli(
        &dir,
        &def,
        &law,
        &map,
        &[
            "u=shigure_multi_lift(Ch12R.MissingSlot, snapshot=snap1)",
            "n=needed($u)",
        ],
        &[],
    );
    assert_eq!(r_need.code, 2);
    assert_eq!(
        s(get(
            get(answer_shigure(&j_need, "u"), "silence_reason"),
            "code"
        )),
        "unobserved_dependency"
    );
    let n_ans = arr(get(&j_need, "answers"))
        .iter()
        .find(|a| s(get(a, "id")) == "n")
        .expect("missing needed($u) answer `n`");
    assert_eq!(s(get(n_ans, "status")), "established");
    let plan = get(get(n_ans, "outputs"), "plan");
    let reqs = arr(get(plan, "requirements"));
    assert!(!reqs.is_empty(), "needed($u) must list missing requirement");
    assert!(
        reqs.iter()
            .any(|r| format!("{r:?}").contains("Ch12Cli.Mod.hidden")),
        "needed($u) plan must identify Ch12Cli.Mod.hidden: {reqs:?}"
    );

    // --shigure-limit max_nonabelian_group_search=1 and max_fitting_minors=1 -> exit 2
    let (r_ov_lim, j_ov_lim) = run_cli(
        &dir,
        &def,
        &law,
        &map,
        &["ov=shigure_multi_lift(Ch12R.OverlapLimitTest)"],
        &["--shigure-limit", "max_nonabelian_group_search=1"],
    );
    assert_eq!(r_ov_lim.code, 2);
    assert_eq!(
        s(get(
            get(answer_shigure(&j_ov_lim, "ov"), "silence_reason"),
            "limit_name"
        )),
        "max_nonabelian_group_search"
    );

    let (r_ft_lim, j_ft_lim) = run_cli(
        &dir,
        &def,
        &law,
        &map,
        &["ft=shigure_multi_lift(Ch12R.FittingLimitTest)"],
        &["--shigure-limit", "max_fitting_minors=1"],
    );
    assert_eq!(r_ft_lim.code, 2);
    assert_eq!(
        s(get(
            get(answer_shigure(&j_ft_lim, "ft"), "silence_reason"),
            "limit_name"
        )),
        "max_fitting_minors"
    );

    // Exit 65 rejections: conclusion injection and invalid group table
    for (tag, bad_decl) in [
        (
            "forbidden_kw",
            r#"shigure multi_lift B1 {
              domain Q;
              origin static_analysis "src/mod.rs";
              triple_lift {
                vars [x];
                law l: x = 0;
                base_point { x = 0; }
                direction v1 { x = 1; }
                mixed_obstruction;
              }
            }"#,
        ),
        (
            "bad_group_table",
            r#"shigure multi_lift B2 {
              domain Q;
              origin static_analysis "src/mod.rs";
              nonabelian_overlap {
                elements [e, g];
                identity e;
                mul_table [[e, e], [e, e]];
                patches [U0, U1, U2];
              }
            }"#,
        ),
    ] {
        let (bd, bdef, blaw, bmap) = setup_workspace(&format!("ch12_bad_{tag}"), bad_decl);
        let out = run_binary(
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
                if tag == "forbidden_kw" {
                    "b=shigure_multi_lift(Ch12R.B1)"
                } else {
                    "b=shigure_multi_lift(Ch12R.B2)"
                },
            ],
        );
        assert_eq!(
            out.code, 65,
            "expected exit 65 for {tag}, got {}: {}",
            out.code, out.stderr
        );
    }
}
