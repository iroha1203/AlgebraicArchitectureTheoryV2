//! Issue #6727: `archsig tla export` / `archsig tla ingest` 双方向連携と fail-closed の統合テスト。
//!
//! 文書・同梱 SKILL から独立した自己完結フィクスチャで、Java / TLC 未導入環境でも往復動作を検証する。

use crate::common;
use archsig_common::canonical::sha256_digest;
use archsig_common::json::{JNode, JValue};
use archsig_input::definition::check_definitions;
use common::cli::*;
use std::path::Path;
use std::process::Stdio;

const CLAIM_DEF: &str = r#"{
  "format": "archsig.atom-definition/1",
  "semantics": "archsig/0.6.0",
  "vocabularies": [{
    "semantics": "archsig/0.6.0",
    "namespace": "Claim",
    "version": "1",
    "dependencies": [],
    "declarations": [
      {
        "kind": "entity",
        "name": "Claim.State",
        "meaning": "Concurrent claim state.",
        "parameters": [],
        "fields": [
          {"name": "w1", "type": "Z", "meaning": "Worker 1 phase"},
          {"name": "w2", "type": "Z", "meaning": "Worker 2 phase"},
          {"name": "claimed", "type": "Z", "meaning": "Active claims"},
          {"name": "cap", "type": "Z", "meaning": "Capacity"}
        ],
        "alignments": []
      },
      {
        "kind": "entity",
        "name": "Claim.TlaRecord",
        "meaning": "Raw TLC execution metrics and bounded variable count.",
        "parameters": [],
        "fields": [
          {"name": "states_generated", "type": "Z", "meaning": "Total states"},
          {"name": "distinct_states", "type": "Z", "meaning": "Distinct states"},
          {"name": "depth", "type": "Z", "meaning": "Search depth"},
          {"name": "counterexample_length", "type": "Z", "meaning": "Trace length"},
          {"name": "deadlock_found", "type": "Bool", "meaning": "Deadlock flag"},
          {"name": "type_ok_violated", "type": "Bool", "meaning": "TypeOK bound-exceeded flag"},
          {"name": "bounded_variable_count", "type": "Z", "meaning": "Count of bounded Z vars/params"}
        ],
        "alignments": []
      },
      {
        "kind": "entity",
        "name": "Claim.BoolToggle",
        "meaning": "Pure boolean entity for exact finite domain test.",
        "parameters": [],
        "fields": [{"name": "locked", "type": "Bool", "meaning": "Lock bit"}],
        "alignments": []
      },
      {
        "kind": "entity",
        "name": "Claim.ParamState",
        "meaning": "Entity with reserved/shadowing names and parameterized change.",
        "parameters": [],
        "fields": [
          {"name": "val", "type": "Z", "meaning": "Counter"},
          {"name": "vars", "type": "Z", "meaning": "Collides with TLA+ vars"},
          {"name": "Spec", "type": "Bool", "meaning": "Collides with TLA+ Spec"}
        ],
        "alignments": []
      }
    ]
  }]
}"#;

fn make_claim_law(vdig: &str) -> String {
    format!(
        r#"law "archsig.law/2" semantics "archsig/0.6.0";

reading NonAtomic {{
  use vocabulary Claim version "1" digest "{vdig}";
  change w1Check(s: State) when s.w1 = 0 and s.claimed < s.cap = s with {{ w1 = 1 }};
  change w1Commit(s: State) when s.w1 = 1 = s with {{ w1 = 2, claimed = s.claimed + 1 }};
  change w2Check(s: State) when s.w2 = 0 and s.claimed < s.cap = s with {{ w2 = 1 }};
  change w2Commit(s: State) when s.w2 = 1 = s with {{ w2 = 2, claimed = s.claimed + 1 }};
  law required withinCap(s: State): s.claimed <= s.cap;
  law optional preferIdle(s: State): s.w1 = 0;
  law optional otherEntityOptional(r: TlaRecord): r.distinct_states >= 0;
}}

reading Atomic {{
  use vocabulary Claim version "1" digest "{vdig}";
  change w1Claim(s: State) when s.w1 = 0 and s.claimed < s.cap = s with {{ w1 = 2, claimed = s.claimed + 1 }};
  change w2Claim(s: State) when s.w2 = 0 and s.claimed < s.cap = s with {{ w2 = 2, claimed = s.claimed + 1 }};
  law required withinCap(s: State): s.claimed <= s.cap;
}}

reading Selection {{
  use vocabulary Claim version "1" digest "{vdig}";
  law required survivesBounded(r: TlaRecord):
    r.distinct_states > 0 and r.counterexample_length = 0 and not r.deadlock_found and not r.type_ok_violated;
  law required unboundedExhausted(r: TlaRecord):
    r.distinct_states > 0 and r.counterexample_length = 0 and not r.deadlock_found and not r.type_ok_violated and r.bounded_variable_count = 0;
}}

reading ExactBool {{
  use vocabulary Claim version "1" digest "{vdig}";
  change toggle(b: BoolToggle) when not b.locked = b with {{ locked = true }};
  law required trivialBool(b: BoolToggle): b.locked or not b.locked;
}}

reading ParamAndCollision {{
  use vocabulary Claim version "1" digest "{vdig}";
  change add(s: ParamState, val: Z, IN: Bool) when s.val < 3 =
    s with {{
      val = if IN then s.val + val else s.val - val,
      vars = s.vars,
      Spec = not s.Spec
    }};
  law required guardedBound(s: ParamState) when s.Spec: s.val >= -5;
}}
"#
    )
}

fn def_digest(def_json: &str) -> String {
    let checked = check_definitions(&[("fixture.atoms.json", def_json.as_bytes())])
        .expect("fixture def must check");
    checked.vocabularies().values().next().unwrap().digest.clone()
}

fn parse(text: &str) -> JNode {
    archsig_common::json::parse(text.as_bytes()).expect("valid JSON stdout")
}

fn b(node: &JNode) -> bool {
    match &node.value {
        JValue::Bool(v) => *v,
        other => panic!("expected bool, got {other:?}"),
    }
}

fn answer_state<'a>(run_json: &'a JNode, id: &str) -> &'a str {
    arr(get(run_json, "answers"))
        .iter()
        .find(|item| s(get(item, "id")) == id)
        .map(|item| s(get(item, "status")))
        .unwrap_or_else(|| panic!("answer `{id}` not found"))
}

fn write_text(path: &Path, content: &str) {
    if let Some(parent) = path.parent() {
        std::fs::create_dir_all(parent).unwrap();
    }
    std::fs::write(path, content).unwrap();
}

fn run_raw(cwd: &Path, args: &[&str]) -> (i32, String, String) {
    let out = bin()
        .current_dir(cwd)
        .args(args)
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .output()
        .expect("archsig binary must run");
    (
        out.status.code().unwrap_or(-1),
        String::from_utf8_lossy(&out.stdout).into_owned(),
        String::from_utf8_lossy(&out.stderr).into_owned(),
    )
}

fn make_base_archmap(dir: &Path, vocab_digest: &str) -> String {
    let src_text = "w1=0 w2=0 claimed=0 cap=1\n";
    write_text(&dir.join("proto.txt"), src_text);
    let src_digest = sha256_digest(src_text.as_bytes());
    format!(
        r#"{{
  "format": "archsig.archmap/2",
  "semantics": "archsig/0.6.0",
  "vocabularies": [{{ "namespace": "Claim", "version": "1", "digest": "{vocab_digest}" }}],
  "sources": [{{ "id": "src_proto", "uri": "file://proto.txt", "revision": "r1", "digest": "{src_digest}" }}],
  "origins": [
    {{
      "id": "o_cand", "mode": "proposed", "method": "Design candidate initial state", "kind": "human_adopted",
      "locations": [{{ "source": "src_proto", "path": "proto.txt", "span": [0, 25] }}],
      "note": "Initial state of concurrent claim design candidates"
    }},
    {{
      "id": "o_spec", "mode": "specification", "method": "Synthetic exact boolean model", "kind": "human_adopted",
      "locations": [], "note": "Synthetic specification example"
    }},
    {{
      "id": "o_obs", "mode": "observed", "method": "Observed snapshot fixture", "kind": "static_analysis",
      "locations": [{{ "source": "src_proto", "path": "proto.txt", "span": [0, 25] }}]
    }}
  ],
  "snapshots": [
    {{
      "id": "cand_a", "origin": "o_cand",
      "subjects": [{{ "id": "st_a", "type": "Claim.State", "origin": "o_cand" }}],
      "atoms": [
        {{ "id": "a1", "subject": "st_a", "field": "Claim.State.w1", "value": "0", "origin": "o_cand" }},
        {{ "id": "a2", "subject": "st_a", "field": "Claim.State.w2", "value": "0", "origin": "o_cand" }},
        {{ "id": "a3", "subject": "st_a", "field": "Claim.State.claimed", "value": "0", "origin": "o_cand" }},
        {{ "id": "a4", "subject": "st_a", "field": "Claim.State.cap", "value": "1", "origin": "o_cand" }}
      ]
    }},
    {{
      "id": "cand_b", "origin": "o_cand",
      "subjects": [{{ "id": "st_b", "type": "Claim.State", "origin": "o_cand" }}],
      "atoms": [
        {{ "id": "b1", "subject": "st_b", "field": "Claim.State.w1", "value": "0", "origin": "o_cand" }},
        {{ "id": "b2", "subject": "st_b", "field": "Claim.State.w2", "value": "0", "origin": "o_cand" }},
        {{ "id": "b3", "subject": "st_b", "field": "Claim.State.claimed", "value": "0", "origin": "o_cand" }},
        {{ "id": "b4", "subject": "st_b", "field": "Claim.State.cap", "value": "1", "origin": "o_cand" }}
      ]
    }},
    {{
      "id": "bool_snap", "origin": "o_spec",
      "subjects": [{{ "id": "toggle1", "type": "Claim.BoolToggle", "origin": "o_spec" }}],
      "atoms": [{{ "id": "t1", "subject": "toggle1", "field": "Claim.BoolToggle.locked", "value": false, "origin": "o_spec" }}]
    }},
    {{
      "id": "param_snap", "origin": "o_cand",
      "subjects": [{{ "id": "ps1", "type": "Claim.ParamState", "origin": "o_cand" }}],
      "atoms": [
        {{ "id": "p1", "subject": "ps1", "field": "Claim.ParamState.val", "value": "0", "origin": "o_cand" }},
        {{ "id": "p2", "subject": "ps1", "field": "Claim.ParamState.vars", "value": "0", "origin": "o_cand" }},
        {{ "id": "p3", "subject": "ps1", "field": "Claim.ParamState.Spec", "value": true, "origin": "o_cand" }}
      ]
    }},
    {{
      "id": "obs_snap", "origin": "o_obs",
      "subjects": [{{ "id": "obs_st", "type": "Claim.State", "origin": "o_obs" }}],
      "atoms": [
        {{ "id": "o1", "subject": "obs_st", "field": "Claim.State.w1", "value": "0", "origin": "o_obs" }},
        {{ "id": "o2", "subject": "obs_st", "field": "Claim.State.w2", "value": "0", "origin": "o_obs" }},
        {{ "id": "o3", "subject": "obs_st", "field": "Claim.State.claimed", "value": "0", "origin": "o_obs" }},
        {{ "id": "o4", "subject": "obs_st", "field": "Claim.State.cap", "value": "1", "origin": "o_obs" }}
      ]
    }}
  ]
}}"#
    )
}

#[test]
fn tla_roundtrip_counterexample_bounded_pass_and_overgeneralization_refutation() {
    let dir = workdir("tla_roundtrip");
    let vdig = def_digest(CLAIM_DEF);
    write_text(&dir.join("claim.atoms.json"), CLAIM_DEF);
    write_text(&dir.join("claim.law"), &make_claim_law(&vdig));
    write_text(&dir.join("claim.archmap.json"), &make_base_archmap(&dir, &vdig));

    // 1. Export Candidate A (law optional on another entity must NOT break export)
    let (code, stdout, stderr) = run_raw(
        &dir,
        &[
            "tla", "export", "--atom-definition", "claim.atoms.json", "--law", "claim.law",
            "--archmap", "claim.archmap.json", "--reading", "NonAtomic", "--snapshot", "cand_a",
            "--module", "ClaimNonAtomic", "--bound", "w1=0..2", "--bound", "w2=0..2",
            "--bound", "claimed=0..2", "--bound", "cap=1..1", "--out", "out_a",
        ],
    );
    assert_eq!(code, 0, "export A failed: {stderr}");
    let exp_a = parse(&stdout);
    assert_eq!(s(get(&exp_a, "format")), "archsig.tla-export/1");
    assert_eq!(s(get(&exp_a, "correspondence_kind")), "finite_model_bounded");
    assert_eq!(s(get(&exp_a, "source_origin_mode")), "proposed");
    assert_eq!(num(get(&exp_a, "bounded_variable_count")), 4);
    assert_eq!(num(get(get(&exp_a, "counts"), "excluded_optional_laws")), 2);

    let cfg_a = std::fs::read_to_string(dir.join("out_a/ClaimNonAtomic.cfg")).unwrap();
    assert!(cfg_a.contains("INVARIANT TypeOK"));
    assert!(cfg_a.contains("INVARIANT Inv_withinCap"));

    // 2. Export Candidate B via --project
    write_text(
        &dir.join("archsig.project.json"),
        r#"{"format":"archsig.project/1","semantics":"archsig/0.6.0","atom_definitions":["claim.atoms.json"],"law":"claim.law","archmap":"claim.archmap.json"}"#,
    );
    let (code, stdout, stderr) = run_raw(
        &dir,
        &[
            "tla", "export", "--project", "archsig.project.json", "--reading", "Atomic",
            "--snapshot", "cand_b", "--module", "ClaimAtomic", "--bound", "w1=0..2",
            "--bound", "w2=0..2", "--bound", "claimed=0..2", "--bound", "cap=1..1", "--out", "out_b",
        ],
    );
    assert_eq!(code, 0, "export B via --project failed: {stderr}");
    assert_eq!(s(get(&parse(&stdout), "module")), "ClaimAtomic");

    // 3. Ingest Candidate A counterexample log
    write_text(
        &dir.join("out_a/tlc.log"),
        "\
TLC2 Version 2026.12.01
Parsing file ClaimNonAtomic.tla
Semantic processing of module Integers
Semantic processing of module ClaimNonAtomic
Error: Invariant Inv_withinCap is violated.
Error: The behavior up to this point is:
State 1: <Initial predicate>
/\\ w1 = 0
/\\ w2 = 0
/\\ claimed = 0
/\\ cap = 1

State 5: <Action_w2Commit>
/\\ w1 = 2
/\\ w2 = 2
/\\ claimed = 2
/\\ cap = 1

13 states generated, 9 distinct states found, 1 states left on queue.
The depth of the complete state graph search is 5.
",
    );
    let (code, stdout, stderr) = run_raw(
        &dir,
        &[
            "tla", "ingest", "--mapping", "out_a/tla-mapping.json", "--tlc-log", "out_a/tlc.log",
            "--archmap", "claim.archmap.json", "--root", ".", "--snapshot-id", "tla_cand_a",
            "--record-entity", "Claim.TlaRecord", "--record-subject", "rec_a", "--out", "map_step1.json",
        ],
    );
    assert_eq!(code, 0, "ingest A failed: {stderr}");
    let ing_a = parse(&stdout);
    assert_eq!(s(get(&ing_a, "verdict")), "counterexample_found");
    assert_eq!(s(get(&ing_a, "correspondence_kind")), "counterexample_refutation");
    assert_eq!(s(get(&ing_a, "ingested_origin_mode")), "proposed");
    assert_eq!(s(get(&ing_a, "violated_law")), "NonAtomic.withinCap");
    assert_eq!(num(get(&ing_a, "depth")), 5);

    // 4. Ingest Candidate B bounded pass log
    write_text(
        &dir.join("out_b/tlc.log"),
        "\
TLC2 Version 2026.12.01
Parsing file ClaimAtomic.tla
Semantic processing of module Integers
Semantic processing of module ClaimAtomic
Model checking completed. No error has been found.
5 states generated, 3 distinct states found, 0 states left on queue.
The depth of the complete state graph search is 2.
",
    );
    let (code, stdout, stderr) = run_raw(
        &dir,
        &[
            "tla", "ingest", "--mapping", "out_b/tla-mapping.json", "--tlc-log", "out_b/tlc.log",
            "--archmap", "map_step1.json", "--root", ".", "--snapshot-id", "tla_cand_b",
            "--record-entity", "Claim.TlaRecord", "--record-subject", "rec_b", "--out", "map_final.json",
        ],
    );
    assert_eq!(code, 0, "ingest B failed: {stderr}");
    let ing_b = parse(&stdout);
    assert_eq!(s(get(&ing_b, "verdict")), "bounded_pass");
    assert_eq!(s(get(&ing_b, "correspondence_kind")), "finite_model_bounded");
    assert_eq!(s(get(&ing_b, "ingested_origin_mode")), "proposed");
    assert_eq!(num(get(&ing_b, "bounded_variable_count")), 4);

    // 5. Verify freshness of all sources[]
    let (code, stdout, stderr) = run_raw(
        &dir,
        &["evidence", "--archmap", "map_final.json", "--root", ".", "--all"],
    );
    assert_eq!(code, 0, "evidence --all failed: {stderr}");
    assert!(b(get(&parse(&stdout), "all_fresh")));

    // 6. Re-evaluate with ArchSig: original law refutes CE, candidate B survives bounded check,
    //    AND unboundedExhausted is REFUTED directly from raw bounded_variable_count=4!
    let (code, stdout, stderr) = run_raw(
        &dir,
        &[
            "run", "--atom-definition", "claim.atoms.json", "--law", "claim.law",
            "--archmap", "map_final.json",
            "--ask", "init_a=check(NonAtomic.withinCap,bind.s=@cand_a/st_a)",
            "--ask", "ce_a=check(NonAtomic.withinCap,bind.s=@tla_cand_a/st_a_ce)",
            "--ask", "sel_a=check(Selection.survivesBounded,bind.r=@tla_cand_a/rec_a)",
            "--ask", "sel_b=check(Selection.survivesBounded,bind.r=@tla_cand_b/rec_b)",
            "--ask", "unbounded_b=check(Selection.unboundedExhausted,bind.r=@tla_cand_b/rec_b)",
        ],
    );
    assert_eq!(code, 1, "archsig run with refuted answers must exit 1: {stderr}");
    let run_json = parse(&stdout);
    assert_eq!(answer_state(&run_json, "init_a"), "established");
    assert_eq!(answer_state(&run_json, "ce_a"), "refuted");
    assert_eq!(answer_state(&run_json, "sel_a"), "refuted");
    assert_eq!(answer_state(&run_json, "sel_b"), "established");
    assert_eq!(answer_state(&run_json, "unbounded_b"), "refuted");
}

#[test]
fn tla_typeok_bound_exceeded_deadlock_initial_violation_and_exact_finite_domain() {
    let dir = workdir("tla_outcomes_and_exact");
    let vdig = def_digest(CLAIM_DEF);
    write_text(&dir.join("claim.atoms.json"), CLAIM_DEF);
    write_text(&dir.join("claim.law"), &make_claim_law(&vdig));
    write_text(&dir.join("claim.archmap.json"), &make_base_archmap(&dir, &vdig));

    // A. Exact finite Bool-only model -> source_origin_mode="specification", bounded_variable_count=0
    let (code, stdout, stderr) = run_raw(
        &dir,
        &[
            "tla", "export", "--atom-definition", "claim.atoms.json", "--law", "claim.law",
            "--archmap", "claim.archmap.json", "--reading", "ExactBool", "--snapshot", "bool_snap",
            "--module", "BoolMod", "--out", "out_bool",
        ],
    );
    assert_eq!(code, 0, "exact bool export failed: {stderr}");
    assert_eq!(s(get(&parse(&stdout), "correspondence_kind")), "exact_finite_domain");
    assert_eq!(num(get(&parse(&stdout), "bounded_variable_count")), 0);

    // A1. Exact finite pass -> unboundedExhausted is ESTABLISHED, mode preserved as specification
    write_text(
        &dir.join("out_bool/pass.log"),
        "Parsing file BoolMod.tla\nSemantic processing of module BoolMod\nModel checking completed. No error has been found.\n2 states generated, 2 distinct states found, 0 states left on queue.\nThe depth of the complete state graph search is 2.\n",
    );
    let (code, stdout, stderr) = run_raw(
        &dir,
        &[
            "tla", "ingest", "--mapping", "out_bool/tla-mapping.json", "--tlc-log", "out_bool/pass.log",
            "--archmap", "claim.archmap.json", "--root", ".", "--snapshot-id", "tla_bool_pass",
            "--record-entity", "Claim.TlaRecord", "--out", "m1.json",
        ],
    );
    assert_eq!(code, 0, "exact pass ingest failed: {stderr}");
    let p = parse(&stdout);
    assert_eq!(s(get(&p, "verdict")), "exact_finite_pass");
    assert_eq!(s(get(&p, "correspondence_kind")), "exact_finite_domain");
    assert_eq!(s(get(&p, "ingested_origin_mode")), "specification");

    let (code, stdout, stderr) = run_raw(
        &dir,
        &[
            "run", "--atom-definition", "claim.atoms.json", "--law", "claim.law",
            "--archmap", "m1.json",
            "--ask", "exact_ok=check(Selection.unboundedExhausted,bind.r=@tla_bool_pass/rec_tla_bool_pass)",
        ],
    );
    assert_eq!(code, 0, "exact run failed: {stderr}");
    assert_eq!(answer_state(&parse(&stdout), "exact_ok"), "established");

    // A2. Deadlock -> verdict=deadlock_found, correspondence_kind=deadlock_counterexample
    write_text(
        &dir.join("out_bool/deadlock.log"),
        "Parsing file BoolMod.tla\nSemantic processing of module BoolMod\nError: Deadlock reached.\nError: The behavior up to this point is:\nState 1: <Initial predicate>\n/\\ locked = FALSE\n\nState 2: <Action_toggle>\n/\\ locked = TRUE\n\n2 states generated, 2 distinct states found, 0 states left on queue.\nThe depth of the complete state graph search is 2.\n",
    );
    let (code, stdout, stderr) = run_raw(
        &dir,
        &[
            "tla", "ingest", "--mapping", "out_bool/tla-mapping.json", "--tlc-log", "out_bool/deadlock.log",
            "--archmap", "m1.json", "--root", ".", "--snapshot-id", "tla_bool_dl",
            "--record-entity", "Claim.TlaRecord", "--out", "m2.json",
        ],
    );
    assert_eq!(code, 0, "deadlock ingest failed: {stderr}");
    let dl = parse(&stdout);
    assert_eq!(s(get(&dl, "verdict")), "deadlock_found");
    assert_eq!(s(get(&dl, "correspondence_kind")), "deadlock_counterexample");
    assert!(b(get(&dl, "deadlock")));

    // B. TypeOK violation -> verdict=bound_exceeded, correspondence_kind=bound_exceeded (NOT counterexample_refutation!)
    let (code, _, stderr) = run_raw(
        &dir,
        &[
            "tla", "export", "--atom-definition", "claim.atoms.json", "--law", "claim.law",
            "--archmap", "claim.archmap.json", "--reading", "Atomic", "--snapshot", "cand_b",
            "--module", "AtomicMod", "--bound", "w1=0..2", "--bound", "w2=0..2",
            "--bound", "claimed=0..1", "--bound", "cap=1..1", "--out", "out_atomic",
        ],
    );
    assert_eq!(code, 0, "atomic export failed: {stderr}");

    write_text(
        &dir.join("out_atomic/typeok.log"),
        "Parsing file AtomicMod.tla\nSemantic processing of module AtomicMod\nError: Invariant TypeOK is violated.\nError: The behavior up to this point is:\nState 1: <Initial predicate>\n/\\ w1 = 0\n/\\ w2 = 0\n/\\ claimed = 0\n/\\ cap = 1\n\nState 2: <Action_w1Claim>\n/\\ w1 = 2\n/\\ w2 = 0\n/\\ claimed = 2\n/\\ cap = 1\n\n3 states generated, 2 distinct states found, 0 states left on queue.\nThe depth of the complete state graph search is 2.\n",
    );
    let (code, stdout, stderr) = run_raw(
        &dir,
        &[
            "tla", "ingest", "--mapping", "out_atomic/tla-mapping.json", "--tlc-log", "out_atomic/typeok.log",
            "--archmap", "m2.json", "--root", ".", "--snapshot-id", "tla_typeok",
            "--record-entity", "Claim.TlaRecord", "--out", "m3.json",
        ],
    );
    assert_eq!(code, 0, "TypeOK ingest failed: {stderr}");
    let tok = parse(&stdout);
    assert_eq!(s(get(&tok, "verdict")), "bound_exceeded");
    assert_eq!(s(get(&tok, "correspondence_kind")), "bound_exceeded");
    assert!(b(get(&tok, "type_ok_violated")));

    // C. Initial-state invariant violation (`is violated by the initial state:`)
    write_text(
        &dir.join("out_atomic/init_viol.log"),
        "Parsing file AtomicMod.tla\nSemantic processing of module AtomicMod\nError: Invariant Inv_withinCap is violated by the initial state:\n/\\ w1 = 0\n/\\ w2 = 0\n/\\ claimed = 2\n/\\ cap = 1\n1 states generated, 1 distinct states found, 0 states left on queue.\n",
    );
    let (code, stdout, stderr) = run_raw(
        &dir,
        &[
            "tla", "ingest", "--mapping", "out_atomic/tla-mapping.json", "--tlc-log", "out_atomic/init_viol.log",
            "--archmap", "m3.json", "--root", ".", "--snapshot-id", "tla_init_viol", "--out", "m4.json",
        ],
    );
    assert_eq!(code, 0, "initial violation ingest failed: {stderr}");
    let iv = parse(&stdout);
    assert_eq!(s(get(&iv, "verdict")), "counterexample_found");
    assert_eq!(num(get(&iv, "counterexample_length")), 1);
    assert_eq!(s(get(&iv, "violated_law")), "Atomic.withinCap");

    // C2. --record-subject colliding with <subject>_ce must fail closed (exit 65)
    let (code, _, _) = run_raw(
        &dir,
        &[
            "tla", "ingest", "--mapping", "out_atomic/tla-mapping.json", "--tlc-log", "out_atomic/init_viol.log",
            "--archmap", "m3.json", "--root", ".", "--snapshot-id", "tla_ce_collide",
            "--record-entity", "Claim.TlaRecord", "--record-subject", "st_b_ce", "--out", "m_col.json",
        ],
    );
    assert_eq!(code, 65, "--record-subject colliding with <subject>_ce must fail closed");

    // D. Observed snapshot export -> ingest MUST demote Origin.mode to "proposed" (never "observed")
    let (code, stdout, stderr) = run_raw(
        &dir,
        &[
            "tla", "export", "--atom-definition", "claim.atoms.json", "--law", "claim.law",
            "--archmap", "claim.archmap.json", "--reading", "Atomic", "--snapshot", "obs_snap",
            "--module", "ObsAtomic", "--bound", "w1=0..2", "--bound", "w2=0..2",
            "--bound", "claimed=0..2", "--bound", "cap=1..1", "--out", "out_obs",
        ],
    );
    assert_eq!(code, 0, "observed export failed: {stderr}");
    assert_eq!(s(get(&parse(&stdout), "source_origin_mode")), "observed");
    write_text(
        &dir.join("out_obs/pass.log"),
        "Parsing file ObsAtomic.tla\nSemantic processing of module ObsAtomic\nModel checking completed. No error has been found.\n5 states generated, 3 distinct states found, 0 states left on queue.\nThe depth of the complete state graph search is 2.\n",
    );
    let (code, stdout, stderr) = run_raw(
        &dir,
        &[
            "tla", "ingest", "--mapping", "out_obs/tla-mapping.json", "--tlc-log", "out_obs/pass.log",
            "--archmap", "claim.archmap.json", "--root", ".", "--snapshot-id", "tla_from_obs",
            "--out", "m_obs.json",
        ],
    );
    assert_eq!(code, 0, "ingest from observed failed: {stderr}");
    assert_eq!(s(get(&parse(&stdout), "ingested_origin_mode")), "proposed");
    let m_obs_txt = std::fs::read_to_string(dir.join("m_obs.json")).unwrap();
    assert!(m_obs_txt.contains("\"id\": \"o_tlc_verdict_tla_from_obs\""));
    let (code, _, stderr) = run_raw(
        &dir,
        &["check", "--atom-definition", "claim.atoms.json", "--law", "claim.law", "--archmap", "m_obs.json"],
    );
    assert_eq!(code, 0, "ingested ArchMap from observed snapshot must pass check: {stderr}");
}

#[test]
fn tla_param_shadowing_reserved_vars_and_fail_closed_checks() {
    let dir = workdir("tla_param_and_fail_closed");
    let vdig = def_digest(CLAIM_DEF);
    write_text(&dir.join("claim.atoms.json"), CLAIM_DEF);
    write_text(&dir.join("claim.law"), &make_claim_law(&vdig));
    write_text(&dir.join("claim.archmap.json"), &make_base_archmap(&dir, &vdig));

    // 1. --param export with reserved entity fields (`vars`, `Spec`), shadowing param (`val`),
    //    reserved param (`IN`), `if/then/else`, negative bounds, and guarded law (`when`)
    let base_param_args = [
        "tla", "export", "--atom-definition", "claim.atoms.json", "--law", "claim.law",
        "--archmap", "claim.archmap.json", "--reading", "ParamAndCollision", "--snapshot", "param_snap",
        "--module", "ParamMod", "--bound", "val=-5..5", "--bound", "vars=-1..1", "--param", "add.val=-2..2",
    ];
    let mut args1 = base_param_args.to_vec();
    args1.extend(["--create-parents", "--out", "nested/param_out"]);
    let (code, stdout, stderr) = run_raw(&dir, &args1);
    assert_eq!(code, 0, "param export failed: {stderr}");
    assert_eq!(num(get(&parse(&stdout), "bounded_variable_count")), 3);
    let tla_src = std::fs::read_to_string(dir.join("nested/param_out/ParamMod.tla")).unwrap();
    assert!(tla_src.contains("VARIABLES val, v_vars, v_Spec"), "tla:\n{tla_src}");
    assert!(tla_src.contains("\\E val_1 \\in -2..2, p_IN \\in BOOLEAN :"), "tla:\n{tla_src}");
    assert!(tla_src.contains("(IF p_IN THEN (val + val_1) ELSE (val - val_1))"), "tla:\n{tla_src}");
    assert!(tla_src.contains("(v_Spec => (val >= (-(5))))"), "tla:\n{tla_src}");

    // 2. Existing --out without --overwrite -> exit 64; with --overwrite -> exit 0
    let mut args_exist = base_param_args.to_vec();
    args_exist.extend(["--out", "nested/param_out"]);
    assert_eq!(run_raw(&dir, &args_exist).0, 64);

    let mut args_over = base_param_args.to_vec();
    args_over.extend(["--overwrite", "--out", "nested/param_out"]);
    let (code, _, stderr) = run_raw(&dir, &args_over);
    assert_eq!(code, 0, "--overwrite must succeed: {stderr}");

    // 3. Unused/conflicting --bound, Bool --bound/--param, unused --param, out-of-range init, stdlib --module
    let mut args_unused = base_param_args.to_vec();
    args_unused.extend(["--bound", "nonexistent=0..1", "--out", "out_unused_bound"]);
    assert_eq!(run_raw(&dir, &args_unused).0, 65);

    let mut args_conflict = base_param_args.to_vec();
    args_conflict.extend(["--bound", "Claim.ParamState.val=-1..1", "--out", "out_conflict_bound"]);
    assert_eq!(run_raw(&dir, &args_conflict).0, 65);

    let mut args_bool_bound = base_param_args.to_vec();
    args_bool_bound.extend(["--bound", "Spec=0..1", "--out", "out_bool_bound"]);
    assert_eq!(run_raw(&dir, &args_bool_bound).0, 65);

    let mut args_bool_param = base_param_args.to_vec();
    args_bool_param.extend(["--param", "add.IN=0..1", "--out", "out_bool_param"]);
    assert_eq!(run_raw(&dir, &args_bool_param).0, 65);

    let mut args_unused_param = base_param_args.to_vec();
    args_unused_param.extend(["--param", "add.ghost=0..1", "--out", "out_unused_param"]);
    assert_eq!(run_raw(&dir, &args_unused_param).0, 65);

    let (code, _, _) = run_raw(
        &dir,
        &[
            "tla", "export", "--atom-definition", "claim.atoms.json", "--law", "claim.law",
            "--archmap", "claim.archmap.json", "--reading", "ParamAndCollision", "--snapshot", "param_snap",
            "--module", "Integers", "--bound", "val=-5..5", "--bound", "vars=-1..1", "--param", "add.val=-2..2",
            "--out", "out_stdlib_mod",
        ],
    );
    assert_eq!(code, 65, "--module Integers must be rejected");

    let (code, _, _) = run_raw(
        &dir,
        &[
            "tla", "export", "--atom-definition", "claim.atoms.json", "--law", "claim.law",
            "--archmap", "claim.archmap.json", "--reading", "ParamAndCollision", "--snapshot", "param_snap",
            "--bound", "val=1..5", "--bound", "vars=-1..1", "--param", "add.val=-2..2",
            "--out", "out_init_oor",
        ],
    );
    assert_eq!(code, 65, "initial value 0 outside 1..5 must be rejected");

    // 4. Module mismatch log swap must fail closed (exit 65)
    write_text(
        &dir.join("nested/param_out/wrong_mod.log"),
        "Parsing file DifferentMod.tla\nSemantic processing of module DifferentMod\nModel checking completed. No error has been found.\n2 states generated, 2 distinct states found, 0 states left on queue.\nThe depth of the complete state graph search is 2.\n",
    );
    let (code, _, _) = run_raw(
        &dir,
        &[
            "tla", "ingest", "--mapping", "nested/param_out/tla-mapping.json",
            "--tlc-log", "nested/param_out/wrong_mod.log", "--archmap", "claim.archmap.json",
            "--root", ".", "--out", "bad_swap.json",
        ],
    );
    assert_eq!(code, 65, "cross-model log swap must fail closed");

    // 5. --root escape, duplicate --snapshot-id, and trailing slash --out must fail closed
    write_text(
        &dir.join("nested/param_out/ok.log"),
        "Parsing file ParamMod.tla\nSemantic processing of module ParamMod\nModel checking completed. No error has been found.\n2 states generated, 2 distinct states found, 0 states left on queue.\nThe depth of the complete state graph search is 2.\n",
    );
    let (code, _, _) = run_raw(
        &dir,
        &[
            "tla", "ingest", "--mapping", "nested/param_out/tla-mapping.json",
            "--tlc-log", "nested/param_out/ok.log", "--archmap", "claim.archmap.json",
            "--root", ".", "--out", "trailing_slash/",
        ],
    );
    assert_eq!(code, 64, "trailing slash on file --out must be usage 64");
    std::fs::create_dir_all(dir.join("subroot")).unwrap();
    let (code, _, _) = run_raw(
        &dir,
        &[
            "tla", "ingest", "--mapping", "nested/param_out/tla-mapping.json",
            "--tlc-log", "nested/param_out/ok.log", "--archmap", "claim.archmap.json",
            "--root", "subroot", "--out", "bad_root.json",
        ],
    );
    assert_eq!(code, 65, "file outside --root must fail closed");

    let (code, _, _) = run_raw(
        &dir,
        &[
            "tla", "ingest", "--mapping", "nested/param_out/tla-mapping.json",
            "--tlc-log", "nested/param_out/ok.log", "--archmap", "claim.archmap.json",
            "--root", ".", "--snapshot-id", "cand_a", "--out", "bad_dup_snap.json",
        ],
    );
    assert_eq!(code, 65, "duplicate snapshot id must fail closed");

    // 6. Symlink overwrite refusal (Unix)
    #[cfg(unix)]
    {
        write_text(&dir.join("real_target.json"), "keep");
        std::os::unix::fs::symlink(dir.join("real_target.json"), dir.join("sym_out.json")).unwrap();
        let (code, _, _) = run_raw(
            &dir,
            &[
                "tla", "ingest", "--mapping", "nested/param_out/tla-mapping.json",
                "--tlc-log", "nested/param_out/ok.log", "--archmap", "claim.archmap.json",
                "--root", ".", "--overwrite", "--out", "sym_out.json",
            ],
        );
        assert_eq!(code, 64, "symlink --out must be refused even with --overwrite");
        assert_eq!(std::fs::read_to_string(dir.join("real_target.json")).unwrap(), "keep");
    }

    // 7. Unsupported forall & Text field type -> exit 69, unobserved field -> exit 65, truncated log -> exit 65
    write_text(
        &dir.join("unsup.law"),
        &format!(
            "law \"archsig.law/2\" semantics \"archsig/0.6.0\";\nreading BadQuant {{\n  use vocabulary Claim version \"1\" digest \"{vdig}\";\n  change nop(s: State) = s with {{ w1 = s.w1 }};\n  law required badQ(s: State): forall b: Bool . (b or not b);\n}}\n"
        ),
    );
    let (code, _, _) = run_raw(
        &dir,
        &[
            "tla", "export", "--atom-definition", "claim.atoms.json", "--law", "unsup.law",
            "--archmap", "claim.archmap.json", "--reading", "BadQuant", "--snapshot", "cand_a",
            "--bound", "w1=0..2", "--bound", "w2=0..2", "--bound", "claimed=0..2", "--bound", "cap=1..1",
            "--out", "out_bad_q",
        ],
    );
    assert_eq!(code, 69, "forall must fail closed with exit 69");

    let text_def = r#"{"format":"archsig.atom-definition/1","semantics":"archsig/0.6.0","vocabularies":[{"semantics":"archsig/0.6.0","namespace":"BadT","version":"1","dependencies":[],"declarations":[{"kind":"entity","name":"BadT.E","meaning":"Entity with Text field.","parameters":[],"fields":[{"name":"x","type":"Z","meaning":"Int"},{"name":"label","type":"Text","meaning":"Unsupported Text"}],"alignments":[]}]}]}"#;
    let tdig = def_digest(text_def);
    write_text(&dir.join("bad_t.atoms.json"), text_def);
    write_text(
        &dir.join("bad_t.law"),
        &format!(
            "law \"archsig.law/2\" semantics \"archsig/0.6.0\";\nreading R {{\n  use vocabulary BadT version \"1\" digest \"{tdig}\";\n  change c(s: E) = s with {{ x = s.x }};\n}}\n"
        ),
    );
    write_text(
        &dir.join("bad_t.archmap.json"),
        &format!(
            r#"{{"format":"archsig.archmap/2","semantics":"archsig/0.6.0","vocabularies":[{{"namespace":"BadT","version":"1","digest":"{tdig}"}}],"sources":[],"origins":[{{"id":"o1","mode":"proposed","method":"m","kind":"human_adopted","locations":[],"note":"n"}}],"snapshots":[{{"id":"s1","origin":"o1","subjects":[{{"id":"e1","type":"BadT.E","origin":"o1"}}],"atoms":[{{"id":"a1","subject":"e1","field":"BadT.E.label","value":"hi","origin":"o1"}}]}}]}}"#
        ),
    );
    let (code, _, _) = run_raw(
        &dir,
        &[
            "tla", "export", "--atom-definition", "bad_t.atoms.json", "--law", "bad_t.law",
            "--archmap", "bad_t.archmap.json", "--reading", "R", "--bound", "x=0..1", "--out", "out_bad_text",
        ],
    );
    assert_eq!(code, 69, "Text field type must fail closed with exit 69");

    write_text(
        &dir.join("unobs.archmap.json"),
        &format!(
            r#"{{"format":"archsig.archmap/2","semantics":"archsig/0.6.0","vocabularies":[{{"namespace":"Claim","version":"1","digest":"{vdig}"}}],"sources":[],"origins":[{{"id":"o1","mode":"proposed","method":"m","kind":"human_adopted","locations":[],"note":"n"}}],"snapshots":[{{"id":"s1","origin":"o1","subjects":[{{"id":"e1","type":"Claim.State","origin":"o1"}}],"atoms":[{{"id":"a1","subject":"e1","field":"Claim.State.w1","value":"0","origin":"o1"}}]}}]}}"#
        ),
    );
    let (code, _, _) = run_raw(
        &dir,
        &[
            "tla", "export", "--atom-definition", "claim.atoms.json", "--law", "claim.law",
            "--archmap", "unobs.archmap.json", "--reading", "Atomic",
            "--bound", "w1=0..2", "--bound", "w2=0..2", "--bound", "claimed=0..2", "--bound", "cap=1..1",
            "--out", "out_unobs",
        ],
    );
    assert_eq!(code, 65, "unobserved field must fail closed with exit 65");

    write_text(&dir.join("nested/param_out/trunc.log"), "TLC2 Version 2026\nStarting...\n");
    let (code, _, _) = run_raw(
        &dir,
        &[
            "tla", "ingest", "--mapping", "nested/param_out/tla-mapping.json",
            "--tlc-log", "nested/param_out/trunc.log", "--archmap", "claim.archmap.json",
            "--root", ".", "--out", "out_trunc.json",
        ],
    );
    assert_eq!(code, 65, "truncated TLC log must fail closed with exit 65");

    // 8. Unsupported format/semantics -> exit 69 (checked before schema/null conversion), empty State block -> exit 65
    write_text(
        &dir.join("future.archmap.json"),
        r#"{"format":"archsig.archmap/3","semantics":"archsig/0.7.0","future_null":null}"#,
    );
    let (code, _, stderr) = run_raw(
        &dir,
        &[
            "tla", "ingest", "--mapping", "nested/param_out/tla-mapping.json",
            "--tlc-log", "nested/param_out/ok.log", "--archmap", "future.archmap.json",
            "--root", ".", "--out", "out_future_archmap.json",
        ],
    );
    assert_eq!(code, 69, "unsupported ArchMap version with null must fail with exit 69: {stderr}");
    assert!(stderr.contains("unsupported_version"));

    write_text(
        &dir.join("future.mapping.json"),
        r#"{"format":"archsig.tla-mapping/2","semantics":"archsig/0.6.0","future_null":null}"#,
    );
    let (code, _, stderr) = run_raw(
        &dir,
        &[
            "tla", "ingest", "--mapping", "future.mapping.json",
            "--tlc-log", "nested/param_out/ok.log", "--archmap", "claim.archmap.json",
            "--root", ".", "--out", "out_future_mapping.json",
        ],
    );
    assert_eq!(code, 69, "unsupported tla-mapping version must fail with exit 69: {stderr}");
    assert!(stderr.contains("unsupported_version"));

    write_text(
        &dir.join("nested/param_out/empty_state.log"),
        "Parsing file ParamMod.tla\nError: Invariant Inv_bounded is violated.\nError: The behavior up to this point is:\nState 1: <Initial predicate>\n/\\ val = 0\n/\\ v_vars = 0\n\nState 2: <Action_add>\n\n2 states generated, 2 distinct states found, 0 states left on queue.\n",
    );
    let (code, _, _) = run_raw(
        &dir,
        &[
            "tla", "ingest", "--mapping", "nested/param_out/tla-mapping.json",
            "--tlc-log", "nested/param_out/empty_state.log", "--archmap", "claim.archmap.json",
            "--root", ".", "--out", "out_empty_state.json",
        ],
    );
    assert_eq!(code, 65, "empty trailing State block must fail closed with exit 65");

    let (code, stdout, _) = run_raw(&dir, &["help", "tla"]);
    assert_eq!(code, 0);
    assert!(stdout.contains("--no-fsync"));
    assert!(stdout.contains("--jobs"));
    assert!(stdout.contains("69 unsupported format/semantics/construct"));
}
