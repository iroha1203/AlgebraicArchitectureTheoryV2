//! 大規模入力での全称 check・reobserve・impact の線形スケーリングと `--jobs` 決定性検証。

use crate::common;
use archsig_common::canonical::sha256_digest;
use archsig_common::json::parse;
use archsig_input::definition::check_definitions;
use common::cli::{arr, get, run_binary, s, workdir};

#[test]
fn scale_universal_check_reobserve_and_impact_stay_linear_and_jobs_deterministic() {
    let dir = workdir("scale-6829-regression");
    let repo = dir.join("repo");
    std::fs::create_dir_all(repo.join("src")).unwrap();

    let defs_json = r#"{
  "format": "archsig.atom-definition/1",
  "semantics": "archsig/0.6.0",
  "vocabularies": [{
    "semantics": "archsig/0.6.0",
    "namespace": "Scale",
    "version": "1",
    "dependencies": [],
    "declarations": [
      {
        "kind": "entity",
        "name": "Scale.Account",
        "meaning": "Account",
        "parameters": [],
        "fields": [
          {"name": "a", "type": "Z", "meaning": "a"},
          {"name": "b", "type": "Z", "meaning": "b"},
          {"name": "c", "type": "Z", "meaning": "c"},
          {"name": "x", "type": "Z", "meaning": "x"},
          {"name": "y", "type": "Z", "meaning": "y"},
          {"name": "cap", "type": "Z", "meaning": "cap"}
        ],
        "alignments": []
      },
      {
        "kind": "entity",
        "name": "Scale.Tag",
        "meaning": "Independent tag",
        "parameters": [],
        "fields": [
          {"name": "ok", "type": "Bool", "meaning": "ok"}
        ],
        "alignments": []
      }
    ]
  }]
}"#;
    let checked = check_definitions(&[("def0", defs_json.as_bytes())]).unwrap();
    let vdig = &checked.vocabularies()["Scale"].digest;
    let digest = format!("sha256:{}", vdig.strip_prefix("sha256:").unwrap_or(vdig));
    let law_src = format!(
        r#"law "archsig.law/2" semantics "archsig/0.6.0";
reading S {{
  use vocabulary Scale version "1" digest "{digest}";
  law required balanced(a: Account): a.a + a.b = a.c;
  law required capOk(a: Account): a.x * a.y = a.cap;
  law required tagOk(t: Tag): t.ok;
}}
"#
    );

    let count = 80usize;
    let files = 16usize;
    let mut sources_json = Vec::with_capacity(files + 1);
    let mut origins_json = Vec::with_capacity(files + 1);
    for f in 0..files {
        let rel = format!("src/f{f:03}.rs");
        let content = format!("// file {f:03} padding\npub const V: i64 = 10;\n");
        std::fs::write(repo.join(&rel), content.as_bytes()).unwrap();
        let d = sha256_digest(content.as_bytes());
        sources_json.push(format!(
            r#"{{"id":"s_{f}","uri":"file://{rel}","revision":"r1","digest":"{d}"}}"#
        ));
        origins_json.push(format!(
            r#"{{"id":"o_{f}","mode":"observed","kind":"static_analysis","method":"static","locations":[{{"source":"s_{f}","path":"{rel}","span":[0,10]}}]}}"#
        ));
    }
    let tag_rel = "src/tag.rs";
    let tag_content = "// tag\npub const OK: bool = true;\n";
    std::fs::write(repo.join(tag_rel), tag_content.as_bytes()).unwrap();
    let tag_d = sha256_digest(tag_content.as_bytes());
    sources_json.push(format!(
        r#"{{"id":"s_tag","uri":"file://{tag_rel}","revision":"r1","digest":"{tag_d}"}}"#
    ));
    origins_json.push(format!(
        r#"{{"id":"o_tag","mode":"observed","kind":"static_analysis","method":"static","locations":[{{"source":"s_tag","path":"{tag_rel}","span":[0,6]}}]}}"#
    ));

    let build_map = |refute_last: bool| -> String {
        let mut subjects = Vec::with_capacity(count + 1);
        let mut atoms = Vec::with_capacity(count * 6 + 1);
        subjects.push(r#"{"id":"tag0","type":"Scale.Tag","origin":"o_tag"}"#.to_owned());
        atoms.push(
            r#"{"id":"at_tag","subject":"tag0","field":"Scale.Tag.ok","value":true,"origin":"o_tag"}"#
                .to_owned(),
        );
        for i in 0..count {
            let f = i / (count / files);
            let c_val = if refute_last && i == count - 1 {
                "999"
            } else {
                "10"
            };
            subjects.push(format!(
                r#"{{"id":"acc_{i:04}","type":"Scale.Account","origin":"o_{f}"}}"#
            ));
            for (fname, val) in [
                ("a", "4"),
                ("b", "6"),
                ("c", c_val),
                ("x", "3"),
                ("y", "5"),
                ("cap", "15"),
            ] {
                atoms.push(format!(
                    r#"{{"id":"at_{i}_{fname}","subject":"acc_{i:04}","field":"Scale.Account.{fname}","value":"{val}","origin":"o_{f}"}}"#
                ));
            }
        }
        format!(
            r#"{{"format":"archsig.archmap/2","semantics":"archsig/0.6.0","vocabularies":[{{"namespace":"Scale","version":"1","digest":"{digest}"}}],"sources":[{}],"origins":[{}],"snapshots":[{{"id":"v1","origin":"o_0","subjects":[{}],"atoms":[{}]}}]}}"#,
            sources_json.join(","),
            origins_json.join(","),
            subjects.join(","),
            atoms.join(",")
        )
    };

    std::fs::write(dir.join("def.json"), defs_json).unwrap();
    std::fs::write(dir.join("law.law"), &law_src).unwrap();
    std::fs::write(dir.join("ok.json"), build_map(false)).unwrap();
    std::fs::write(dir.join("refuted.json"), build_map(true)).unwrap();

    // 1. `run` established + refuted, and `--jobs 1` vs `--jobs 4` byte-for-byte parity
    let run_j1 = run_binary(
        &dir,
        &[
            "run",
            "--atom-definition",
            "def.json",
            "--law",
            "law.law",
            "--archmap",
            "ok.json",
            "--jobs",
            "1",
            "--ask",
            "q_bal=check(S.balanced)",
            "--ask",
            "q_cap=check(S.capOk)",
            "--ask",
            "q_tag=check(S.tagOk)",
        ],
    );
    let run_j4 = run_binary(
        &dir,
        &[
            "run",
            "--atom-definition",
            "def.json",
            "--law",
            "law.law",
            "--archmap",
            "ok.json",
            "--jobs",
            "4",
            "--ask",
            "q_bal=check(S.balanced)",
            "--ask",
            "q_cap=check(S.capOk)",
            "--ask",
            "q_tag=check(S.tagOk)",
        ],
    );
    assert_eq!(run_j1.code, 0, "stderr: {}", run_j1.stderr);
    assert_eq!(run_j4.code, 0, "stderr: {}", run_j4.stderr);
    assert_eq!(
        sha256_digest(run_j1.stdout.as_bytes()),
        sha256_digest(run_j4.stdout.as_bytes())
    );

    let ref_j1 = run_binary(
        &dir,
        &[
            "run",
            "--atom-definition",
            "def.json",
            "--law",
            "law.law",
            "--archmap",
            "refuted.json",
            "--jobs",
            "1",
            "--ask",
            "q_bal=check(S.balanced)",
            "--ask",
            "q_cap=check(S.capOk)",
        ],
    );
    assert_eq!(ref_j1.code, 1, "stderr: {}", ref_j1.stderr);
    let ref_doc = parse(ref_j1.stdout.as_bytes()).unwrap();
    let ref_answers = arr(get(&ref_doc, "answers"));
    assert_eq!(s(get(&ref_answers[0], "status")), "refuted");
    assert_eq!(s(get(&ref_answers[1], "status")), "established");

    // 2. `reobserve` with `--jobs 1` vs `--jobs 4` parity
    let reobs_j1 = run_binary(
        &dir,
        &[
            "reobserve",
            "--before-archmap",
            "ok.json",
            "--before-ask",
            "q_bal=check(S.balanced)",
            "--before-ask",
            "q_cap=check(S.capOk)",
            "--atom-definition",
            "def.json",
            "--law",
            "law.law",
            "--archmap",
            "refuted.json",
            "--ask",
            "q_bal=check(S.balanced)",
            "--ask",
            "q_cap=check(S.capOk)",
            "--jobs",
            "1",
        ],
    );
    let reobs_j4 = run_binary(
        &dir,
        &[
            "reobserve",
            "--before-archmap",
            "ok.json",
            "--before-ask",
            "q_bal=check(S.balanced)",
            "--before-ask",
            "q_cap=check(S.capOk)",
            "--atom-definition",
            "def.json",
            "--law",
            "law.law",
            "--archmap",
            "refuted.json",
            "--ask",
            "q_bal=check(S.balanced)",
            "--ask",
            "q_cap=check(S.capOk)",
            "--jobs",
            "4",
        ],
    );
    assert_eq!(reobs_j1.code, 1, "stderr: {}", reobs_j1.stderr);
    assert_eq!(reobs_j4.code, 1, "stderr: {}", reobs_j4.stderr);
    assert_eq!(
        sha256_digest(reobs_j1.stdout.as_bytes()),
        sha256_digest(reobs_j4.stdout.as_bytes())
    );

    // 3. `impact` on 1-file 1-byte change: linear reasons + zero false negatives + jobs parity
    std::fs::write(
        repo.join("src/f000.rs"),
        "// file 000 padding\npub const V: i64 = 11;\n",
    )
    .unwrap();
    let imp_j1 = run_binary(
        &dir,
        &[
            "impact",
            "--atom-definition",
            "def.json",
            "--law",
            "law.law",
            "--archmap",
            "ok.json",
            "--root",
            "repo",
            "--jobs",
            "1",
            "--ask",
            "q_bal=check(S.balanced)",
            "--ask",
            "q_cap=check(S.capOk)",
            "--ask",
            "q_tag=check(S.tagOk)",
        ],
    );
    let imp_j4 = run_binary(
        &dir,
        &[
            "impact",
            "--atom-definition",
            "def.json",
            "--law",
            "law.law",
            "--archmap",
            "ok.json",
            "--root",
            "repo",
            "--jobs",
            "4",
            "--ask",
            "q_bal=check(S.balanced)",
            "--ask",
            "q_cap=check(S.capOk)",
            "--ask",
            "q_tag=check(S.tagOk)",
        ],
    );
    assert_eq!(imp_j1.code, 0, "stderr: {}", imp_j1.stderr);
    assert_eq!(imp_j4.code, 0, "stderr: {}", imp_j4.stderr);
    assert_eq!(
        sha256_digest(imp_j1.stdout.as_bytes()),
        sha256_digest(imp_j4.stdout.as_bytes())
    );
    let imp_doc = parse(imp_j1.stdout.as_bytes()).unwrap();
    let aff = get(&imp_doc, "affected");
    let aff_atoms = arr(get(aff, "atoms"));
    assert!(!aff_atoms.is_empty());
    let max_reasons = aff_atoms
        .iter()
        .map(|a| arr(get(a, "reasons")).len())
        .max()
        .unwrap_or(0);
    assert!(
        max_reasons <= 4,
        "expected linear bounded reasons per atom, got max {max_reasons}"
    );
    let aff_laws: Vec<&str> = arr(get(aff, "laws"))
        .iter()
        .map(|l| s(get(l, "name")))
        .collect();
    assert!(aff_laws.contains(&"S.balanced"), "{aff_laws:?}");
    assert!(aff_laws.contains(&"S.capOk"), "{aff_laws:?}");
    let unaff_laws: Vec<&str> = arr(get(get(&imp_doc, "unaffected"), "laws"))
        .iter()
        .map(|l| s(get(l, "name")))
        .collect();
    assert_eq!(unaff_laws, vec!["S.tagOk"]);
    let aff_q: Vec<&str> = arr(get(aff, "questions"))
        .iter()
        .map(|q| s(get(q, "id")))
        .collect();
    let unaff_q: Vec<&str> = arr(get(get(&imp_doc, "unaffected"), "questions"))
        .iter()
        .map(|q| s(get(q, "id")))
        .collect();
    assert_eq!(aff_q, vec!["q_bal", "q_cap"]);
    assert_eq!(unaff_q, vec!["q_tag"]);
}
