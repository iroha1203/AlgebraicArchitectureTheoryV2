//! AC4: リポジトリ一括鮮度検証 (`evidence --root --all`)、無効化錐差分影響分析 (`impact`)、
//! 候補統合 + 優先度付き多源トリアージ (`Snapshot.candidates` + `shigure_multisource` + `run --root`) の E2E テスト。

use crate::common;
use archsig_common::canonical::sha256_digest;
use archsig_common::json::{JNode, JValue, parse};
use archsig_input::archmap::check_archmap;
use archsig_input::definition::check_definitions;
use common::cli::{bin, workdir};
use std::path::Path;
use std::process::Stdio;

pub(super) fn run_cli(dir: &Path, args: &[&str]) -> (i32, String, String) {
    let out = bin()
        .current_dir(dir)
        .args(args)
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .output()
        .unwrap();
    (
        out.status.code().unwrap_or(-1),
        String::from_utf8(out.stdout).unwrap(),
        String::from_utf8(out.stderr).unwrap(),
    )
}

pub(super) fn jget<'a>(node: &'a JNode, key: &str) -> &'a JNode {
    match &node.value {
        JValue::Obj(entries) => entries
            .iter()
            .find(|(k, _)| k == key)
            .map(|(_, v)| v)
            .unwrap_or_else(|| panic!("missing JSON key `{key}`")),
        _ => panic!("expected JSON object when looking up `{key}`"),
    }
}

pub(super) fn jget_opt<'a>(node: &'a JNode, key: &str) -> Option<&'a JNode> {
    match &node.value {
        JValue::Obj(entries) => entries.iter().find(|(k, _)| k == key).map(|(_, v)| v),
        _ => None,
    }
}

pub(super) fn jarr(node: &JNode) -> &[JNode] {
    match &node.value {
        JValue::Arr(items) => items,
        _ => panic!("expected JSON array"),
    }
}

pub(super) fn jstr(node: &JNode) -> &str {
    match &node.value {
        JValue::Str(s) => s.as_str(),
        _ => panic!("expected JSON string"),
    }
}

pub(super) fn jbool(node: &JNode) -> bool {
    match node.value {
        JValue::Bool(b) => b,
        _ => panic!("expected JSON bool"),
    }
}

pub(super) fn jnat(node: &JNode) -> u64 {
    match &node.value {
        JValue::Num(s) => s.parse::<u64>().unwrap(),
        _ => panic!("expected JSON nat"),
    }
}

pub(super) const AC4_DEFS: &str = r#"{
  "format": "archsig.atom-definition/1",
  "semantics": "archsig/0.6.0",
  "vocabularies": [{
    "semantics": "archsig/0.6.0",
    "namespace": "Repo",
    "version": "1",
    "dependencies": [],
    "declarations": [{
      "kind": "entity",
      "name": "Repo.Module",
      "meaning": "coupled pair plus isolated subsystem",
      "parameters": [],
      "fields": [
        {"name": "a", "type": "Z", "meaning": "coupled field a"},
        {"name": "b", "type": "Z", "meaning": "coupled field b"},
        {"name": "c", "type": "Z", "meaning": "target or independent field c"},
        {"name": "d", "type": "Z", "meaning": "disjoint field d"}
      ],
      "alignments": []
    }]
  }]
}"#;

pub(super) fn def_digest() -> String {
    let checked = check_definitions(&[("defs.json", AC4_DEFS.as_bytes())]).unwrap();
    checked.vocabularies()["Repo"].digest.clone()
}

pub(super) fn ac4_law(digest: &str) -> String {
    format!(
        r#"law "archsig.law/2" semantics "archsig/0.6.0";
reading CoupledOps {{
  use vocabulary Repo version "1" digest "{digest}";
  view sum_ab(m: Module): Z = m.a + m.b;
  view only_d(m: Module): Z = m.d;
  law required pair_balance(m: Module): m.a + m.b = 10;
  law required iso_fixed(m: Module): m.d = 7;
}}
reading DisjointCheck {{
  use vocabulary Repo version "1" digest "{digest}";
  view read_d(m: Module): Z = m.d;
  law required keep_d(m: Module): m.d = 7;
}}
reading MultiOps {{
  use vocabulary Repo version "1" digest "{digest}";
  law required balance(m: Module): m.a + m.b = m.c;
}}
"#
    )
}

#[test]
fn evidence_all_checks_repo_freshness_lines_and_failure_statuses() {
    let dir = workdir("ac4-evidence-all");
    let repo = dir.join("repo");
    std::fs::create_dir_all(repo.join("src")).unwrap();

    let mod_a_text = "line1\nfn a() -> i32 { 4 }\nline3\n";
    let mod_d_text = "// header\nfn d() -> i32 { 7 }\n";
    std::fs::write(repo.join("src/mod_a.rs"), mod_a_text).unwrap();
    std::fs::write(repo.join("src/mod_d.rs"), mod_d_text).unwrap();

    let span_a_start = mod_a_text.find("fn a()").unwrap();
    let span_a_end = span_a_start + "fn a() -> i32 { 4 }".len();
    let span_d_start = mod_d_text.find("fn d()").unwrap();
    let span_d_end = span_d_start + "fn d() -> i32 { 7 }".len();

    let digest_a = sha256_digest(mod_a_text.as_bytes());
    let digest_d = sha256_digest(mod_d_text.as_bytes());
    let voc_digest = def_digest();

    let map = format!(
        r#"{{
  "format": "archsig.archmap/2",
  "semantics": "archsig/0.6.0",
  "vocabularies": [{{"namespace": "Repo", "version": "1", "digest": "{voc_digest}"}}],
  "sources": [
    {{"id": "src_a", "uri": "file://src/mod_a.rs", "revision": "r1", "digest": "{digest_a}"}},
    {{"id": "src_d", "uri": "file://src/mod_d.rs", "revision": "r1", "digest": "{digest_d}"}}
  ],
  "origins": [
    {{"id": "orig_a", "mode": "observed", "method": "static", "kind": "static_analysis",
      "locations": [{{"source": "src_a", "path": "src/mod_a.rs", "span": [{span_a_start}, {span_a_end}]}}]}},
    {{"id": "orig_d", "mode": "observed", "method": "static", "kind": "static_analysis",
      "locations": [{{"source": "src_d", "path": "src/mod_d.rs", "span": [{span_d_start}, {span_d_end}]}}]}}
  ],
  "snapshots": [{{
    "id": "v1",
    "origin": "orig_a",
    "subjects": [{{"id": "m", "type": "Repo.Module", "origin": "orig_a"}}],
    "atoms": [
      {{"id": "aa", "subject": "m", "field": "Repo.Module.a", "value": "4", "origin": "orig_a"}},
      {{"id": "ad", "subject": "m", "field": "Repo.Module.d", "value": "7", "origin": "orig_d"}}
    ]
  }}]
}}"#
    );
    let map_path = dir.join("repo.archmap.json");
    std::fs::write(&map_path, map).unwrap();

    // 1. Fresh state -> exit 0, all_fresh == true, 1-based line_start/line_end == 2
    let (code, stdout, stderr) = run_cli(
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
    assert_eq!(code, 0, "stderr: {stderr}\nstdout: {stdout}");
    assert!(stderr.is_empty());
    let doc = parse(stdout.trim().as_bytes()).unwrap();
    assert_eq!(jstr(jget(&doc, "format")), "archsig.evidence.report/1");
    assert!(jbool(jget(&doc, "all_fresh")));
    let atoms = jarr(jget(&doc, "observed_atoms"));
    assert_eq!(atoms.len(), 2);
    for atom in atoms {
        assert_eq!(jstr(jget(atom, "status")), "matched");
        let loc = &jarr(jget(atom, "locations"))[0];
        assert_eq!(jnat(jget(loc, "line_start")), 2);
        assert_eq!(jnat(jget(loc, "line_end")), 2);
    }

    // Human output succeeds and summarizes freshness
    let (hcode, hstdout, hstderr) = run_cli(
        &dir,
        &[
            "evidence",
            "--archmap",
            map_path.to_str().unwrap(),
            "--root",
            repo.to_str().unwrap(),
            "--all",
            "--format",
            "human",
        ],
    );
    assert_eq!(hcode, 0, "stderr: {hstderr}");
    assert!(hstdout.contains("Evidence Freshness"));

    // 2. Modified file -> digest_mismatch & exit 1
    std::fs::write(repo.join("src/mod_a.rs"), "line1\nfn a() -> i32 { 99 }\n").unwrap();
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
    assert!(!jbool(jget(&doc, "all_fresh")));
    assert_eq!(jnat(jget(jget(&doc, "counts"), "digest_mismatch")), 1);

    // 3. Deleted file -> missing_file & exit 1
    std::fs::remove_file(repo.join("src/mod_a.rs")).unwrap();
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
    assert_eq!(jnat(jget(jget(&doc, "counts"), "missing_file")), 1);

    // 4. File matching length mismatch / span_out_of_bounds when digest updated on truncated bytes
    let truncated = "hi";
    let trunc_digest = sha256_digest(truncated.as_bytes());
    std::fs::write(repo.join("src/mod_a.rs"), truncated).unwrap();
    let map_oob = std::fs::read_to_string(&map_path)
        .unwrap()
        .replace(&digest_a, &trunc_digest);
    let map_oob_path = dir.join("repo-oob.archmap.json");
    std::fs::write(&map_oob_path, map_oob).unwrap();
    let (code, stdout, _) = run_cli(
        &dir,
        &[
            "evidence",
            "--archmap",
            map_oob_path.to_str().unwrap(),
            "--root",
            repo.to_str().unwrap(),
            "--all",
        ],
    );
    assert_eq!(code, 1);
    let doc = parse(stdout.trim().as_bytes()).unwrap();
    assert_eq!(jnat(jget(jget(&doc, "counts"), "span_out_of_bounds")), 1);
}

#[test]
fn impact_computes_invalidation_cone_and_separates_affected_and_unaffected() {
    let dir = workdir("ac4-impact");
    let repo = dir.join("repo");
    std::fs::create_dir_all(repo.join("src")).unwrap();

    let file_a = "fn a() -> i32 { 4 }\n";
    let file_d = "fn d() -> i32 { 7 }\n";
    std::fs::write(repo.join("src/a.rs"), file_a).unwrap();
    std::fs::write(repo.join("src/d.rs"), file_d).unwrap();

    let voc_digest = def_digest();
    let defs_path = dir.join("defs.json");
    let law_path = dir.join("repo.law");
    let map_path = dir.join("repo.archmap.json");
    std::fs::write(&defs_path, AC4_DEFS).unwrap();
    std::fs::write(&law_path, ac4_law(&voc_digest)).unwrap();

    let digest_a = sha256_digest(file_a.as_bytes());
    let digest_d = sha256_digest(file_d.as_bytes());
    let map = format!(
        r#"{{
  "format": "archsig.archmap/2",
  "semantics": "archsig/0.6.0",
  "vocabularies": [{{"namespace": "Repo", "version": "1", "digest": "{voc_digest}"}}],
  "sources": [
    {{"id": "src_a", "uri": "file://src/a.rs", "revision": "r1", "digest": "{digest_a}"}},
    {{"id": "src_d", "uri": "file://src/d.rs", "revision": "r1", "digest": "{digest_d}"}}
  ],
  "origins": [
    {{"id": "orig_a", "mode": "observed", "method": "static", "kind": "static_analysis",
      "locations": [{{"source": "src_a", "path": "src/a.rs", "span": [0, 19]}}]}},
    {{"id": "orig_d", "mode": "observed", "method": "static", "kind": "static_analysis",
      "locations": [{{"source": "src_d", "path": "src/d.rs", "span": [0, 19]}}]}}
  ],
  "snapshots": [{{
    "id": "v1",
    "origin": "orig_a",
    "subjects": [{{"id": "m", "type": "Repo.Module", "origin": "orig_a"}}],
    "atoms": [
      {{"id": "aa", "subject": "m", "field": "Repo.Module.a", "value": "4", "origin": "orig_a"}},
      {{"id": "ab", "subject": "m", "field": "Repo.Module.b", "value": "6", "origin": "orig_d"}},
      {{"id": "ad", "subject": "m", "field": "Repo.Module.d", "value": "7", "origin": "orig_d"}}
    ]
  }}]
}}"#
    );
    std::fs::write(&map_path, map).unwrap();

    // Modify only src/a.rs -> aa (Repo.Module.a) is directly stale; pair_balance couples a + b -> b enters Cone(Delta)!
    // Meanwhile d (Repo.Module.d) and DisjointCheck.* are outside Cone(Delta)!
    std::fs::write(repo.join("src/a.rs"), "fn a() -> i32 { 5 }\n").unwrap();

    let (code, stdout, stderr) = run_cli(
        &dir,
        &[
            "impact",
            "--atom-definition",
            defs_path.to_str().unwrap(),
            "--law",
            law_path.to_str().unwrap(),
            "--archmap",
            map_path.to_str().unwrap(),
            "--root",
            repo.to_str().unwrap(),
            "--ask",
            "q_aff=evaluate(CoupledOps.sum_ab,m=@v1/m)",
            "--ask",
            "q_dep=needed($q_aff)",
            "--ask",
            "q_unaff=evaluate(DisjointCheck.read_d,m=@v1/m)",
        ],
    );
    assert_eq!(code, 0, "stderr: {stderr}\nstdout: {stdout}");
    let doc = parse(stdout.trim().as_bytes()).unwrap();
    assert_eq!(jstr(jget(&doc, "format")), "archsig.impact/1");

    let cone: Vec<&str> = jarr(jget(&doc, "invalidation_cone"))
        .iter()
        .map(|v| jstr(v))
        .collect();
    assert!(cone.contains(&"v1:m:Repo.Module.a"), "cone: {cone:?}");
    assert!(cone.contains(&"v1:m:Repo.Module.b"), "cone: {cone:?}");
    assert!(!cone.contains(&"v1:m:Repo.Module.d"), "cone: {cone:?}");

    let aff_laws: Vec<&str> = jarr(jget(jget(&doc, "affected"), "laws"))
        .iter()
        .map(|l| jstr(jget(l, "name")))
        .collect();
    let unaff_laws: Vec<&str> = jarr(jget(jget(&doc, "unaffected"), "laws"))
        .iter()
        .map(|l| jstr(jget(l, "name")))
        .collect();
    assert!(aff_laws.contains(&"CoupledOps.pair_balance"));
    assert!(aff_laws.contains(&"CoupledOps.sum_ab"));
    assert!(unaff_laws.contains(&"DisjointCheck.keep_d"));
    assert!(unaff_laws.contains(&"DisjointCheck.read_d"));

    let aff_q: Vec<&str> = jarr(jget(jget(&doc, "affected"), "questions"))
        .iter()
        .map(|q| jstr(jget(q, "id")))
        .collect();
    let unaff_q: Vec<&str> = jarr(jget(jget(&doc, "unaffected"), "questions"))
        .iter()
        .map(|q| jstr(jget(q, "id")))
        .collect();
    assert!(aff_q.contains(&"q_aff"));
    assert!(aff_q.contains(&"q_dep"));
    assert_eq!(unaff_q, vec!["q_unaff"]);
    assert!(jbool(jget(&doc, "has_impact")));
    assert_eq!(jnat(jget(jget(&doc, "freshness"), "sources")), 2);
    assert!(
        jget_opt(jget(&doc, "provenance"), "outside_projection_equal").is_none(),
        "single-snapshot structural impact should omit outside_projection_equal"
    );

    let (hcode, hstdout, _) = run_cli(
        &dir,
        &[
            "impact",
            "--atom-definition",
            defs_path.to_str().unwrap(),
            "--law",
            law_path.to_str().unwrap(),
            "--archmap",
            map_path.to_str().unwrap(),
            "--root",
            repo.to_str().unwrap(),
            "--format",
            "human",
        ],
    );
    assert_eq!(hcode, 0);
    assert!(hstdout.contains("Impact Cone Analysis"));
}

#[test]
fn candidates_preserve_model_digest_and_multisource_triages_llm_with_lines() {
    let dir = workdir("ac4-multisource-candidates");
    let repo = dir.join("repo");
    std::fs::create_dir_all(repo.join("src")).unwrap();
    let src_text = "// comment line 1\n// line 2\nlet c = estimate();\n";
    std::fs::write(repo.join("src/cand.rs"), src_text).unwrap();
    let span_start = src_text.find("let c").unwrap();
    let span_end = span_start + "let c = estimate();".len();

    let defs = check_definitions(&[("defs.json", AC4_DEFS.as_bytes())]).unwrap();
    let voc_digest = defs.vocabularies()["Repo"].digest.clone();
    let src_digest = sha256_digest(src_text.as_bytes());

    let make_map = |cands_extra: &str| {
        format!(
            r#"{{
  "format": "archsig.archmap/2",
  "semantics": "archsig/0.6.0",
  "vocabularies": [{{"namespace": "Repo", "version": "1", "digest": "{voc_digest}"}}],
  "sources": [
    {{"id": "src_c", "uri": "file://src/cand.rs", "revision": "r1", "digest": "{src_digest}"}}
  ],
  "origins": [
    {{"id": "obs_static", "mode": "observed", "method": "static", "kind": "static_analysis",
      "locations": [{{"source": "src_c", "path": "src/cand.rs", "span": [{span_start}, {span_end}]}}]}},
    {{"id": "llm_cand", "mode": "proposed", "method": "llm", "kind": "llm_candidate",
      "locations": [{{"source": "src_c", "path": "src/cand.rs", "span": [{span_start}, {span_end}]}}],
      "note": "llm guess"}}
  ],
  "snapshots": [{{
    "id": "v1",
    "origin": "obs_static",
    "subjects": [{{"id": "m", "type": "Repo.Module", "origin": "obs_static"}}],
    "atoms": [
      {{"id": "aa", "subject": "m", "field": "Repo.Module.a", "value": "2", "origin": "obs_static"}},
      {{"id": "ab", "subject": "m", "field": "Repo.Module.b", "value": "3", "origin": "obs_static"}}
    ]
    {cands_extra}
  }}]
}}"#
        )
    };

    // Backward-compat: model_digest unchanged when candidates omitted vs []
    let no_cands = check_archmap(make_map("").as_bytes(), &defs).unwrap();
    let empty_cands = check_archmap(make_map(r#", "candidates": []"#).as_bytes(), &defs).unwrap();
    assert_eq!(no_cands.model_digest(), empty_cands.model_digest());

    let defs_path = dir.join("defs.json");
    let law_path = dir.join("repo.law");
    let map_path = dir.join("repo.archmap.json");
    std::fs::write(&defs_path, AC4_DEFS).unwrap();
    std::fs::write(&law_path, ac4_law(&voc_digest)).unwrap();
    std::fs::write(
        &map_path,
        make_map(
            r#", "candidates": [
      {"id": "c_llm_bad", "subject": "m", "field": "Repo.Module.c", "value": "99", "origin": "llm_cand", "cost": "1"},
      {"id": "c_obs_ok", "subject": "m", "field": "Repo.Module.c", "value": "5", "origin": "obs_static", "cost": "10"}
    ]"#,
        ),
    )
    .unwrap();

    let (code, stdout, stderr) = run_cli(
        &dir,
        &[
            "run",
            "--atom-definition",
            defs_path.to_str().unwrap(),
            "--law",
            law_path.to_str().unwrap(),
            "--archmap",
            map_path.to_str().unwrap(),
            "--root",
            repo.to_str().unwrap(),
            "--ask",
            "ms=shigure_multisource(MultiOps)",
        ],
    );
    // Refuted overall because conflict exists (`llm_cand` contradicts balance law), exit 1
    assert_eq!(code, 1, "stderr: {stderr}\nstdout: {stdout}");
    let summary = parse(stdout.trim().as_bytes()).unwrap();
    let ans = &jarr(jget(&summary, "answers"))[0];
    let shig = jget(jget(ans, "outputs"), "shigure");
    let ms = jget(shig, "multisource");

    assert!(!jbool(jget(ms, "all_sources_consistent")));
    let sg = jget(ms, "support_goal");
    let supports = jarr(jget(sg, "minimal_supports"));
    assert_eq!(supports.len(), 1);
    let sup_ids: Vec<&str> = jarr(jget(&supports[0], "support"))
        .iter()
        .map(|s| jstr(s))
        .collect();
    assert_eq!(sup_ids, vec!["c_obs_ok"]);

    let triage = jarr(jget(ms, "triage_items"));
    assert!(!triage.is_empty());
    let first = &triage[0];
    assert_eq!(jstr(jget(first, "priority")), "high_llm_candidate");
    let kinds: Vec<&str> = jarr(jget(first, "origin_kinds"))
        .iter()
        .map(|k| jstr(k))
        .collect();
    assert!(kinds.contains(&"llm_candidate"));
    let loc = &jarr(jget(first, "locations"))[0];
    assert_eq!(jstr(jget(loc, "path")), "src/cand.rs");
    assert_eq!(jnat(jget(loc, "line_start")), 3);
    assert_eq!(jnat(jget(loc, "line_end")), 3);
}

#[test]
fn multisource_detects_pairwise_consistent_three_way_conflict_with_triage() {
    let dir = workdir("ac4-three-way-conflict");
    let repo = dir.join("repo");
    std::fs::create_dir_all(repo.join("src")).unwrap();
    let src_text = "// header\n// line 2\nlet edge = conflict_edge();\n";
    std::fs::write(repo.join("src/edge.rs"), src_text).unwrap();
    let span_start = src_text.find("let edge").unwrap();
    let span_end = span_start + "let edge = conflict_edge();".len();

    let defs = check_definitions(&[("defs.json", AC4_DEFS.as_bytes())]).unwrap();
    let voc_digest = defs.vocabularies()["Repo"].digest.clone();
    let src_digest = sha256_digest(src_text.as_bytes());

    let law_src = format!(
        r#"law "archsig.law/2" semantics "archsig/0.6.0";
reading Tri {{
  use vocabulary Repo version "1" digest "{voc_digest}";
  shigure multisource ThreeWay {{
    domain Z;
    origin static_analysis "obs_static";
    coord a in [0, 1];
    coord b in [0, 1];
    coord c in [0, 1];
    source s_ab {{
      origin static_analysis "obs_static";
      constraint eq_ab support [a, b] : eq(a, b);
    }}
    source s_bc {{
      origin runtime_observation "obs_static";
      constraint eq_bc support [b, c] : eq(b, c);
    }}
    source s_ac {{
      origin llm_candidate "llm_cand";
      constraint neq_ac support [a, c] : allowed_tuples([a, c], [[0, 1], [1, 0]]);
    }}
    max_steps = 128;
  }}
}}
"#
    );
    let map_src = format!(
        r#"{{
  "format": "archsig.archmap/2",
  "semantics": "archsig/0.6.0",
  "vocabularies": [{{"namespace": "Repo", "version": "1", "digest": "{voc_digest}"}}],
  "sources": [
    {{"id": "src_e", "uri": "file://src/edge.rs", "revision": "r1", "digest": "{src_digest}"}}
  ],
  "origins": [
    {{"id": "obs_static", "mode": "observed", "method": "static", "kind": "static_analysis",
      "locations": [{{"source": "src_e", "path": "src/edge.rs", "span": [0, 9]}}]}},
    {{"id": "llm_cand", "mode": "proposed", "method": "llm", "kind": "llm_candidate",
      "locations": [{{"source": "src_e", "path": "src/edge.rs", "span": [{span_start}, {span_end}]}}],
      "note": "edge guess"}}
  ],
  "snapshots": []
}}"#
    );
    let defs_path = dir.join("defs.json");
    let law_path = dir.join("tri.law");
    let map_path = dir.join("tri.archmap.json");
    std::fs::write(&defs_path, AC4_DEFS).unwrap();
    std::fs::write(&law_path, law_src).unwrap();
    std::fs::write(&map_path, map_src).unwrap();

    let (code, stdout, stderr) = run_cli(
        &dir,
        &[
            "run",
            "--atom-definition",
            defs_path.to_str().unwrap(),
            "--law",
            law_path.to_str().unwrap(),
            "--archmap",
            map_path.to_str().unwrap(),
            "--root",
            repo.to_str().unwrap(),
            "--ask",
            "ms=shigure_multisource(Tri.ThreeWay)",
        ],
    );
    assert_eq!(code, 1, "stderr: {stderr}\nstdout: {stdout}");
    let summary = parse(stdout.trim().as_bytes()).unwrap();
    let ans = &jarr(jget(&summary, "answers"))[0];
    let ms = jget(jget(jget(ans, "outputs"), "shigure"), "multisource");

    assert!(jbool(jget(ms, "pairwise_consistent")));
    assert!(!jbool(jget(ms, "all_sources_consistent")));
    let conflicts = jarr(jget(ms, "minimal_conflict_sets"));
    assert_eq!(conflicts.len(), 1);
    let cset: Vec<&str> = jarr(&conflicts[0]).iter().map(|s| jstr(s)).collect();
    assert_eq!(cset, vec!["s_ab", "s_ac", "s_bc"]);

    let triage = jarr(jget(ms, "triage_items"));
    assert_eq!(triage.len(), 1);
    assert_eq!(jstr(jget(&triage[0], "priority")), "high_llm_candidate");
    let locs = jarr(jget(&triage[0], "locations"));
    assert!(
        locs.iter().any(|l| {
            jstr(jget(l, "path")) == "src/edge.rs"
                && jnat(jget(l, "line_start")) == 3
                && jnat(jget(l, "line_end")) == 3
        }),
        "expected line 3 location in {locs:?}"
    );
}
