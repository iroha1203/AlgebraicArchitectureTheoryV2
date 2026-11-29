//! AC4 エッジケース E2E テスト（delta snapshot、`--source` / `--project`、2-param 結合、
//! fail-closed、`unified.rs` 混在実行、`--max-file-bytes`、未観測座標・部分 cost 拒否）。

use crate::cli_ac4_repo_ops::{
    AC4_DEFS, ac4_law, def_digest, jarr, jbool, jget, jget_opt, jnat, jstr, run_cli,
};
use crate::common;
use archsig_common::canonical::sha256_digest;
use archsig_common::json::parse;
use archsig_input::definition::check_definitions;
use common::cli::workdir;

#[test]
fn evidence_all_expands_delta_snapshots_honors_source_project_and_unreferenced_uri() {
    let dir = workdir("ac4-evidence-delta-project");
    let repo = dir.join("repo");
    std::fs::create_dir_all(repo.join("src")).unwrap();

    let mod_a_text = "fn a() -> i32 { 4 }\n";
    let mod_b_text = "fn b() -> i32 { 6 }\n";
    std::fs::write(repo.join("src/a.rs"), mod_a_text).unwrap();
    std::fs::write(repo.join("src/b.rs"), mod_b_text).unwrap();
    let override_b = dir.join("override_b.rs");
    std::fs::write(&override_b, mod_b_text).unwrap();

    let digest_a = sha256_digest(mod_a_text.as_bytes());
    let digest_b = sha256_digest(mod_b_text.as_bytes());
    let voc_digest = def_digest();

    let defs_path = dir.join("defs.json");
    let law_path = dir.join("repo.law");
    let map_path = dir.join("delta.archmap.json");
    let project_path = dir.join("archsig.project.json");
    std::fs::write(&defs_path, AC4_DEFS).unwrap();
    std::fs::write(&law_path, ac4_law(&voc_digest)).unwrap();

    let map = format!(
        r#"{{
  "format": "archsig.archmap/2",
  "semantics": "archsig/0.6.0",
  "vocabularies": [{{"namespace": "Repo", "version": "1", "digest": "{voc_digest}"}}],
  "sources": [
    {{"id": "src_a", "uri": "file://src/a.rs", "revision": "r1", "digest": "{digest_a}"}},
    {{"id": "src_b", "uri": "file://src/b.rs", "revision": "r1", "digest": "{digest_b}"}},
    {{"id": "ext_spec", "uri": "https://example.invalid/spec", "revision": "r1", "digest": "{digest_a}"}}
  ],
  "origins": [
    {{"id": "orig_a", "mode": "observed", "method": "static", "locations": [{{"source": "src_a", "path": "src/a.rs", "span": [0, 19]}}]}},
    {{"id": "orig_b", "mode": "observed", "method": "static", "locations": [{{"source": "src_b", "path": "src/b.rs", "span": [0, 19]}}]}}
  ],
  "snapshots": [
    {{
      "id": "v1",
      "origin": "orig_a",
      "subjects": [{{"id": "m", "type": "Repo.Module", "origin": "orig_a"}}],
      "atoms": [
        {{"id": "aa", "subject": "m", "field": "Repo.Module.a", "value": "4", "origin": "orig_a"}},
        {{"id": "ab", "subject": "m", "field": "Repo.Module.b", "value": "6", "origin": "orig_b"}}
      ]
    }},
    {{
      "id": "v2",
      "origin": "orig_b",
      "base": "v1",
      "atoms": {{"remove": ["ab"]}}
    }}
  ]
}}"#
    );
    std::fs::write(&map_path, map).unwrap();
    std::fs::write(
        &project_path,
        format!(
            r#"{{"format":"archsig.project/1","semantics":"archsig/0.6.0","atom_definitions":["{}"],"law":"{}","archmap":"{}"}}"#,
            defs_path.display(),
            law_path.display(),
            map_path.display()
        ),
    )
    .unwrap();

    // Fresh delta + --project + --source override + unreferenced https:// URI -> exit 0
    let (code, stdout, stderr) = run_cli(
        &dir,
        &[
            "evidence",
            "--project",
            project_path.to_str().unwrap(),
            "--root",
            repo.to_str().unwrap(),
            "--all",
            "--source",
            &format!("src_b={}", override_b.display()),
        ],
    );
    assert_eq!(code, 0, "stderr: {stderr}\nstdout: {stdout}");
    let doc = parse(stdout.trim().as_bytes()).unwrap();
    assert!(jbool(jget(&doc, "all_fresh")));
    // v1 has aa+ab (2), v2 inherits aa only (1) => 3 observed atoms
    assert_eq!(jarr(jget(&doc, "observed_atoms")).len(), 3);
    let ext = jarr(jget(&doc, "sources"))
        .iter()
        .find(|s| jstr(jget(s, "id")) == "ext_spec")
        .unwrap();
    assert_eq!(jstr(jget(ext, "status")), "unreferenced");

    // Mutate src/a.rs -> inherited aa in v2 ALSO becomes stale
    std::fs::write(repo.join("src/a.rs"), "fn a() -> i32 { 9 }\n").unwrap();
    let (code, stdout, _) = run_cli(
        &dir,
        &[
            "evidence",
            "--archmap",
            map_path.to_str().unwrap(),
            "--root",
            repo.to_str().unwrap(),
            "--all",
        ],
    );
    assert_eq!(code, 1);
    let doc = parse(stdout.trim().as_bytes()).unwrap();
    let stale_snaps: Vec<&str> = jarr(jget(&doc, "stale_atoms"))
        .iter()
        .map(|a| jstr(jget(a, "snapshot")))
        .collect();
    assert_eq!(stale_snaps, vec!["v1", "v2"]);
}

#[test]
fn impact_handles_two_param_coupling_shigure_revision_and_complex_fail_closed() {
    let dir = workdir("ac4-impact-complex");
    let repo = dir.join("repo");
    std::fs::create_dir_all(repo.join("src")).unwrap();
    let f1 = "fn m1() -> i32 { 1 }\n";
    let f2 = "fn m2() -> i32 { 2 }\n";
    std::fs::write(repo.join("src/m1.rs"), f1).unwrap();
    std::fs::write(repo.join("src/m2.rs"), f2).unwrap();
    let d1 = sha256_digest(f1.as_bytes());
    let d2 = sha256_digest(f2.as_bytes());
    let voc_digest = def_digest();

    let law = format!(
        r#"law "archsig.law/2" semantics "archsig/0.6.0";
reading Ops {{
  use vocabulary Repo version "1" digest "{voc_digest}";
  law required same_a(x: Module, y: Module): x.a = y.a;
  law required nonlin(m: Module): m.d * m.c = 4;
  shigure revision RevSymb {{
    kind = span;
    domain Z;
    origin static_analysis "symb_rev";
    coord z in [0, 1];
    before {{ assign z = 0; }}
    after {{ assign z = 0; }}
  }}
}}
"#
    );
    let map = format!(
        r#"{{
  "format": "archsig.archmap/2",
  "semantics": "archsig/0.6.0",
  "vocabularies": [{{"namespace": "Repo", "version": "1", "digest": "{voc_digest}"}}],
  "sources": [
    {{"id": "s1", "uri": "file://src/m1.rs", "revision": "r1", "digest": "{d1}"}},
    {{"id": "s2", "uri": "file://src/m2.rs", "revision": "r1", "digest": "{d2}"}}
  ],
  "origins": [
    {{"id": "o1", "mode": "observed", "method": "static", "locations": [{{"source": "s1", "path": "src/m1.rs", "span": [0, 20]}}]}},
    {{"id": "o2", "mode": "observed", "method": "static", "locations": [{{"source": "s2", "path": "src/m2.rs", "span": [0, 20]}}]}}
  ],
  "snapshots": [{{
    "id": "v1",
    "origin": "o1",
    "subjects": [
      {{"id": "m1", "type": "Repo.Module", "origin": "o1"}},
      {{"id": "m2", "type": "Repo.Module", "origin": "o2"}}
    ],
    "atoms": [
      {{"id": "a1", "subject": "m1", "field": "Repo.Module.a", "value": "1", "origin": "o1"}},
      {{"id": "a2", "subject": "m2", "field": "Repo.Module.a", "value": "1", "origin": "o2"}}
    ]
  }}]
}}"#
    );
    let defs_p = dir.join("defs.json");
    let law_p = dir.join("ops.law");
    let map_p = dir.join("ops.archmap.json");
    std::fs::write(&defs_p, AC4_DEFS).unwrap();
    std::fs::write(&law_p, law).unwrap();
    std::fs::write(&map_p, map).unwrap();

    // Fresh: fail-closed items stay unaffected while has_impact == false
    let (code, stdout, stderr) = run_cli(
        &dir,
        &[
            "impact",
            "--atom-definition",
            defs_p.to_str().unwrap(),
            "--law",
            law_p.to_str().unwrap(),
            "--archmap",
            map_p.to_str().unwrap(),
            "--root",
            repo.to_str().unwrap(),
            "--ask",
            "q_rev=shigure_revision(Ops.RevSymb)",
        ],
    );
    assert_eq!(code, 0, "stderr: {stderr}");
    let fresh_doc = parse(stdout.trim().as_bytes()).unwrap();
    assert!(!jbool(jget(&fresh_doc, "has_impact")));
    assert!(jarr(jget(jget(&fresh_doc, "affected"), "questions")).is_empty());

    // Mutate m1.rs -> m2.a enters Cone(Delta) via 2-param same_a, and nonlin + RevSymb fail closed!
    std::fs::write(repo.join("src/m1.rs"), "fn m1() -> i32 { 9 }\n").unwrap();
    let (code, stdout, stderr) = run_cli(
        &dir,
        &[
            "impact",
            "--atom-definition",
            defs_p.to_str().unwrap(),
            "--law",
            law_p.to_str().unwrap(),
            "--archmap",
            map_p.to_str().unwrap(),
            "--root",
            repo.to_str().unwrap(),
            "--ask",
            "q_rev=shigure_revision(Ops.RevSymb)",
        ],
    );
    assert_eq!(code, 0, "stderr: {stderr}");
    let doc = parse(stdout.trim().as_bytes()).unwrap();
    let cone: Vec<&str> = jarr(jget(&doc, "invalidation_cone"))
        .iter()
        .map(jstr)
        .collect();
    assert!(cone.contains(&"v1:m1:Repo.Module.a"), "cone: {cone:?}");
    assert!(cone.contains(&"v1:m2:Repo.Module.a"), "cone: {cone:?}");
    let aff_laws: Vec<&str> = jarr(jget(jget(&doc, "affected"), "laws"))
        .iter()
        .map(|l| jstr(jget(l, "name")))
        .collect();
    assert!(aff_laws.contains(&"Ops.nonlin"));
    assert!(aff_laws.contains(&"Ops.RevSymb"));
    let aff_q: Vec<&str> = jarr(jget(jget(&doc, "affected"), "questions"))
        .iter()
        .map(|q| jstr(jget(q, "id")))
        .collect();
    assert_eq!(aff_q, vec!["q_rev"]);
}

#[test]
fn run_unified_and_multisource_edge_cases_work_end_to_end() {
    let dir = workdir("ac4-unified-edge");
    let repo = dir.join("repo");
    std::fs::create_dir_all(repo.join("src")).unwrap();
    let src_text = format!("// L1\nlet c = cand();\n// {}\n", "pad".repeat(900));
    std::fs::write(repo.join("src/cand.rs"), &src_text).unwrap();
    let s0 = src_text.find("let c").unwrap();
    let s1 = s0 + "let c = cand();".len();

    let defs = check_definitions(&[("defs.json", AC4_DEFS.as_bytes())]).unwrap();
    let voc_digest = defs.vocabularies()["Repo"].digest.clone();
    let src_digest = sha256_digest(src_text.as_bytes());

    let defs_p = dir.join("defs.json");
    let law_p = dir.join("ops.law");
    std::fs::write(&defs_p, AC4_DEFS).unwrap();
    std::fs::write(&law_p, ac4_law(&voc_digest)).unwrap();

    let make_map = |atoms_extra: &str, cands_extra: &str| {
        format!(
            r#"{{
  "format": "archsig.archmap/2",
  "semantics": "archsig/0.6.0",
  "vocabularies": [{{"namespace": "Repo", "version": "1", "digest": "{voc_digest}"}}],
  "sources": [{{"id": "sc", "uri": "file://src/cand.rs", "revision": "r1", "digest": "{src_digest}"}}],
  "origins": [
    {{"id": "obs", "mode": "observed", "method": "static", "locations": [{{"source": "sc", "path": "src/cand.rs", "span": [{s0}, {s1}]}}]}},
    {{"id": "llm", "mode": "proposed", "method": "llm", "kind": "llm_candidate",
      "locations": [{{"source": "sc", "path": "src/cand.rs", "span": [{s0}, {s1}]}}], "note": "g"}}
  ],
  "snapshots": [{{
    "id": "v1",
    "origin": "obs",
    "subjects": [{{"id": "m", "type": "Repo.Module", "origin": "obs"}}],
    "atoms": [
      {{"id": "aa", "subject": "m", "field": "Repo.Module.a", "value": "2", "origin": "obs"}},
      {{"id": "ad", "subject": "m", "field": "Repo.Module.d", "value": "7", "origin": "obs"}}
      {atoms_extra}
    ]
    {cands_extra}
  }}]
}}"#
        )
    };

    // 1. Mixed observed + SHIGURE run (--root) in unified.rs -> line_start/line_end populated
    let unified_map = dir.join("unified.archmap.json");
    std::fs::write(
        &unified_map,
        make_map(
            r#", {"id": "ab", "subject": "m", "field": "Repo.Module.b", "value": "3", "origin": "obs"}"#,
            r#", "candidates": [
              {"id": "c_bad", "subject": "m", "field": "Repo.Module.c", "value": "99", "origin": "llm", "cost": "1"},
              {"id": "c_ok", "subject": "m", "field": "Repo.Module.c", "value": "5", "origin": "obs", "cost": "10"}
            ]"#,
        ),
    )
    .unwrap();
    let (code, stdout, stderr) = run_cli(
        &dir,
        &[
            "run",
            "--atom-definition",
            defs_p.to_str().unwrap(),
            "--law",
            law_p.to_str().unwrap(),
            "--archmap",
            unified_map.to_str().unwrap(),
            "--root",
            repo.to_str().unwrap(),
            "--ask",
            "obs_q=evaluate(DisjointCheck.read_d,m=@v1/m)",
            "--ask",
            "ms_q=shigure_multisource(MultiOps)",
        ],
    );
    assert_eq!(code, 1, "stderr: {stderr}");
    let sum = parse(stdout.trim().as_bytes()).unwrap();
    let ms_ans = jarr(jget(&sum, "answers"))
        .iter()
        .find(|a| jstr(jget(a, "id")) == "ms_q")
        .unwrap();
    let ms = jget(jget(jget(ms_ans, "outputs"), "shigure"), "multisource");
    let loc = &jarr(jget(&jarr(jget(ms, "triage_items"))[0], "locations"))[0];
    assert_eq!(jnat(jget(loc, "line_start")), 2);
    assert_eq!(jnat(jget(loc, "line_end")), 2);

    // Tight --max-file-bytes 2048 allows reading inputs (<= 1.2KB) while bounding out src/cand.rs (> 2.7KB)
    let (code_lim, stdout_lim, stderr_lim) = run_cli(
        &dir,
        &[
            "run",
            "--atom-definition",
            defs_p.to_str().unwrap(),
            "--law",
            law_p.to_str().unwrap(),
            "--archmap",
            unified_map.to_str().unwrap(),
            "--root",
            repo.to_str().unwrap(),
            "--max-file-bytes",
            "2048",
            "--ask",
            "ms_q=shigure_multisource(MultiOps)",
        ],
    );
    assert_eq!(code_lim, 1, "stderr: {stderr_lim}");
    let sum_lim = parse(stdout_lim.trim().as_bytes()).unwrap();
    let ms_lim = jget(
        jget(
            jget(&jarr(jget(&sum_lim, "answers"))[0], "outputs"),
            "shigure",
        ),
        "multisource",
    );
    let loc_lim = &jarr(jget(&jarr(jget(ms_lim, "triage_items"))[0], "locations"))[0];
    assert!(jget_opt(loc_lim, "line_start").is_none());

    // 2. Unobserved referenced field -> verdict: "undetermined" (unobserved_dependency)
    let missing_map = dir.join("missing.archmap.json");
    std::fs::write(&missing_map, make_map("", "")).unwrap();
    let (code, stdout, stderr) = run_cli(
        &dir,
        &[
            "run",
            "--atom-definition",
            defs_p.to_str().unwrap(),
            "--law",
            law_p.to_str().unwrap(),
            "--archmap",
            missing_map.to_str().unwrap(),
            "--ask",
            "ms_q=shigure_multisource(MultiOps)",
        ],
    );
    assert_eq!(code, 2, "stderr: {stderr}");
    let sum = parse(stdout.trim().as_bytes()).unwrap();
    let ans = &jarr(jget(&sum, "answers"))[0];
    assert_eq!(jstr(jget(ans, "status")), "undetermined");
    assert_eq!(
        jstr(jget(jget(jget(ans, "outputs"), "shigure"), "verdict")),
        "undetermined"
    );
    assert_eq!(
        jstr(jget(
            jget(&jarr(jget(ans, "reasons"))[0], "details"),
            "code"
        )),
        "unobserved_dependency"
    );

    // 3. Partial cost -> error (exit 65); non-canonical cost ("-0") -> invalid syntax (exit 65)
    let partial_map = dir.join("partial.archmap.json");
    std::fs::write(
        &partial_map,
        make_map(
            r#", {"id": "ab", "subject": "m", "field": "Repo.Module.b", "value": "3", "origin": "obs"}"#,
            r#", "candidates": [
              {"id": "c1", "subject": "m", "field": "Repo.Module.c", "value": "5", "origin": "obs", "cost": "1"},
              {"id": "c2", "subject": "m", "field": "Repo.Module.c", "value": "9", "origin": "llm"}
            ]"#,
        ),
    )
    .unwrap();
    let (code, _, _) = run_cli(
        &dir,
        &[
            "run",
            "--atom-definition",
            defs_p.to_str().unwrap(),
            "--law",
            law_p.to_str().unwrap(),
            "--archmap",
            partial_map.to_str().unwrap(),
            "--ask",
            "ms_q=shigure_multisource(MultiOps)",
        ],
    );
    assert_eq!(code, 65);

    let bad_cost_map = dir.join("badcost.archmap.json");
    std::fs::write(
        &bad_cost_map,
        make_map(
            "",
            r#", "candidates": [{"id": "c1", "subject": "m", "field": "Repo.Module.c", "value": "5", "origin": "obs", "cost": "-0"}]"#,
        ),
    )
    .unwrap();
    let (code, _, _) = run_cli(
        &dir,
        &[
            "check",
            "--atom-definition",
            defs_p.to_str().unwrap(),
            "--law",
            law_p.to_str().unwrap(),
            "--archmap",
            bad_cost_map.to_str().unwrap(),
        ],
    );
    assert_eq!(code, 65);
}
