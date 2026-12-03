//! Issue #6727: `archsig tla export` / `archsig tla ingest` 双方向連携と fail-closed の統合テスト。
//!
//! 文書・同梱 SKILL から独立した自己完結フィクスチャで、Java / TLC 未導入環境でも往復動作を検証する。

use crate::common;
use archsig_common::canonical::sha256_digest;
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
        "meaning": "Raw TLC check metrics.",
        "parameters": [],
        "fields": [
          {"name": "states_generated", "type": "Z", "meaning": "Total states"},
          {"name": "distinct_states", "type": "Z", "meaning": "Distinct states"},
          {"name": "counterexample_length", "type": "Z", "meaning": "CE trace length"},
          {"name": "is_bounded_scope", "type": "Bool", "meaning": "Bounded scope flag"},
          {"name": "universal_proof_claimed", "type": "Bool", "meaning": "Universal proof flag"},
          {"name": "correspondence_kind", "type": "Text", "meaning": "Correspondence kind"}
        ],
        "alignments": []
      },
      {
        "kind": "entity",
        "name": "Claim.BoolToggle",
        "meaning": "Pure boolean entity for exact finite domain test.",
        "parameters": [],
        "fields": [
          {"name": "locked", "type": "Bool", "meaning": "Lock bit"}
        ],
        "alignments": []
      }
    ]
  }]
}"#;

fn claim_digest() -> String {
    let checked = check_definitions(&[("def0", CLAIM_DEF.as_bytes())]).unwrap();
    checked
        .vocabularies()
        .values()
        .next()
        .unwrap()
        .digest
        .clone()
}

fn run_cli(dir: &Path, args: &[&str]) -> (i32, String, String) {
    let out = bin()
        .current_dir(dir)
        .args(args)
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .output()
        .expect("spawn archsig");
    (
        out.status.code().unwrap_or(-1),
        String::from_utf8_lossy(&out.stdout).into_owned(),
        String::from_utf8_lossy(&out.stderr).into_owned(),
    )
}

fn write_text(dir: &Path, name: &str, text: &str) {
    let p = dir.join(name);
    if let Some(parent) = p.parent() {
        std::fs::create_dir_all(parent).unwrap();
    }
    std::fs::write(p, text).unwrap();
}

fn write_claim_bundle(dir: &Path) -> (String, String, String) {
    let dig = claim_digest();
    let src_bytes = b"w1=0 w2=0 claimed=0 cap=1\n";
    let src_digest = sha256_digest(src_bytes);
    write_text(dir, "proto.txt", std::str::from_utf8(src_bytes).unwrap());
    write_text(dir, "claim.atoms.json", CLAIM_DEF);

    let law = format!(
        r#"law "archsig.law/2" semantics "archsig/0.6.0";
reading NonAtomic {{
  use vocabulary Claim version "1" digest "{dig}";
  law required withinCap(s: State): s.claimed <= s.cap;
  law optional tight(s: State): s.claimed = 0;
  change w1Check(s: State) when s.w1 = 0 and s.claimed < s.cap = s with {{ w1 = 1 }};
  change w1Commit(s: State) when s.w1 = 1 = s with {{ w1 = 2, claimed = s.claimed + 1 }};
  change w2Check(s: State) when s.w2 = 0 and s.claimed < s.cap = s with {{ w2 = 1 }};
  change w2Commit(s: State) when s.w2 = 1 = s with {{ w2 = 2, claimed = s.claimed + 1 }};
}}
reading Atomic {{
  use vocabulary Claim version "1" digest "{dig}";
  law required withinCap(s: State): s.claimed <= s.cap;
  change w1Claim(s: State) when s.w1 = 0 and s.claimed < s.cap = s with {{ w1 = 2, claimed = s.claimed + 1 }};
  change w1Release(s: State) when s.w1 = 2 = s with {{ w1 = 0, claimed = s.claimed - 1 }};
}}
reading Selection {{
  use vocabulary Claim version "1" digest "{dig}";
  law required survives(r: TlaRecord): r.distinct_states > 0 and r.counterexample_length = 0;
  law required boundedGuard(r: TlaRecord): r.is_bounded_scope implies not r.universal_proof_claimed;
}}
reading UnsupportedQuant {{
  use vocabulary Claim version "1" digest "{dig}";
  law required q(s: State): forall b: Bool . (b or not b);
  change id(s: State) = s with {{ claimed = s.claimed }};
}}
reading UnsupportedType {{
  use vocabulary Claim version "1" digest "{dig}";
  law required ok(r: TlaRecord): r.distinct_states >= 0;
  change touch(r: TlaRecord) = r with {{ distinct_states = r.distinct_states }};
}}
reading ExactBool {{
  use vocabulary Claim version "1" digest "{dig}";
  law required ok(t: BoolToggle): t.locked or not t.locked;
  change flip(t: BoolToggle) = t with {{ locked = not t.locked }};
}}
"#
    );
    write_text(dir, "claim.law", &law);

    let archmap = format!(
        r#"{{
  "format": "archsig.archmap/2",
  "semantics": "archsig/0.6.0",
  "vocabularies": [{{"namespace": "Claim", "version": "1", "digest": "{dig}"}}],
  "sources": [{{"id": "src0", "uri": "file://proto.txt", "revision": "r1", "digest": "{src_digest}"}}],
  "origins": [{{"id": "o0", "mode": "observed", "method": "test fixture", "kind": "human_adopted", "locations": [{{"source": "src0", "path": "proto.txt", "span": [0, 26]}}]}}],
  "snapshots": [
    {{
      "id": "init",
      "origin": "o0",
      "subjects": [
        {{"id": "st", "type": "Claim.State", "origin": "o0"}},
        {{"id": "st_missing", "type": "Claim.State", "origin": "o0"}},
        {{"id": "bt", "type": "Claim.BoolToggle", "origin": "o0"}},
        {{"id": "tr_text", "type": "Claim.TlaRecord", "origin": "o0"}}
      ],
      "atoms": [
        {{"id": "a1", "subject": "st", "field": "Claim.State.w1", "value": "0", "origin": "o0"}},
        {{"id": "a2", "subject": "st", "field": "Claim.State.w2", "value": "0", "origin": "o0"}},
        {{"id": "a3", "subject": "st", "field": "Claim.State.claimed", "value": "0", "origin": "o0"}},
        {{"id": "a4", "subject": "st", "field": "Claim.State.cap", "value": "1", "origin": "o0"}},
        {{"id": "m1", "subject": "st_missing", "field": "Claim.State.w1", "value": "0", "origin": "o0"}},
        {{"id": "b1", "subject": "bt", "field": "Claim.BoolToggle.locked", "value": false, "origin": "o0"}}
      ]
    }}
  ]
}}"#
    );
    write_text(dir, "claim.archmap.json", &archmap);
    (
        "claim.atoms.json".to_owned(),
        "claim.law".to_owned(),
        "claim.archmap.json".to_owned(),
    )
}

#[test]
fn tla_export_and_ingest_roundtrip_counterexample_and_bounded_pass() {
    let dir = workdir("tla_roundtrip");
    let (def, law, map) = write_claim_bundle(&dir);

    let (rc_a, out_a, err_a) = run_cli(
        &dir,
        &[
            "tla",
            "export",
            "--atom-definition",
            &def,
            "--law",
            &law,
            "--archmap",
            &map,
            "--reading",
            "NonAtomic",
            "--snapshot",
            "init",
            "--subject",
            "st",
            "--module",
            "NonAtomicMod",
            "--bound",
            "w1=0..2",
            "--bound",
            "w2=0..2",
            "--bound",
            "claimed=0..2",
            "--bound",
            "cap=1..1",
            "--out",
            "exp-a",
        ],
    );
    assert_eq!(rc_a, 0, "stderr: {err_a}");
    assert!(out_a.contains("\"format\":\"archsig.tla-export/1\""));
    assert!(out_a.contains("\"correspondence_kind\":\"finite_model_bounded\""));
    assert!(out_a.contains("\"excluded_optional_laws\":1"));

    let tla_a = std::fs::read_to_string(dir.join("exp-a/NonAtomicMod.tla")).unwrap();
    assert!(tla_a.contains("---- MODULE NonAtomicMod ----"));
    assert!(tla_a.contains("Inv_withinCap =="));
    assert!(tla_a.contains("Action_w1Check =="));

    let (rc_b, out_b, err_b) = run_cli(
        &dir,
        &[
            "tla",
            "export",
            "--atom-definition",
            &def,
            "--law",
            &law,
            "--archmap",
            &map,
            "--reading",
            "Atomic",
            "--snapshot",
            "init",
            "--subject",
            "st",
            "--module",
            "AtomicMod",
            "--bound",
            "w1=0..2",
            "--bound",
            "w2=0..2",
            "--bound",
            "claimed=0..2",
            "--bound",
            "cap=1..1",
            "--out",
            "exp-b",
        ],
    );
    assert_eq!(rc_b, 0, "stderr: {err_b}");
    assert!(out_b.contains("\"correspondence_kind\":\"finite_model_bounded\""));

    // Authentic TLC2 log fixtures (counterexample vs bounded pass)
    write_text(
        &dir,
        "exp-a/tlc.log",
        "TLC2 Version 2026.12.01\n\
Error: Invariant Inv_withinCap is violated.\n\
Error: The behavior up to this point is:\n\
State 1: <Initial predicate>\n\
/\\ w1 = 0\n\
/\\ w2 = 0\n\
/\\ claimed = 0\n\
/\\ cap = 1\n\
\n\
State 2: <Action_w2Commit>\n\
/\\ w1 = 2\n\
/\\ w2 = 2\n\
/\\ claimed = 2\n\
/\\ cap = 1\n\
\n\
13 states generated, 9 distinct states found, 1 states left on queue.\n",
    );
    write_text(
        &dir,
        "exp-b/tlc.log",
        "TLC2 Version 2026.12.01\n\
Model checking completed. No error has been found.\n\
5 states generated, 3 distinct states found, 0 states left on queue.\n",
    );

    let (rc_ia, out_ia, err_ia) = run_cli(
        &dir,
        &[
            "tla",
            "ingest",
            "--mapping",
            "exp-a/tla-mapping.json",
            "--tlc-log",
            "exp-a/tlc.log",
            "--archmap",
            &map,
            "--root",
            ".",
            "--snapshot-id",
            "tla_a",
            "--record-entity",
            "Claim.TlaRecord",
            "--record-subject",
            "rec_a",
            "--out",
            "after-a.archmap.json",
        ],
    );
    assert_eq!(rc_ia, 0, "stderr: {err_ia}");
    assert!(out_ia.contains("\"verdict\":\"counterexample_found\""));
    assert!(out_ia.contains("\"violated_law\":\"NonAtomic.withinCap\""));
    assert!(out_ia.contains("\"universal_proof_claimed\":false"));

    let (rc_ib, out_ib, err_ib) = run_cli(
        &dir,
        &[
            "tla",
            "ingest",
            "--mapping",
            "exp-b/tla-mapping.json",
            "--tlc-log",
            "exp-b/tlc.log",
            "--archmap",
            "after-a.archmap.json",
            "--root",
            ".",
            "--snapshot-id",
            "tla_b",
            "--record-entity",
            "Claim.TlaRecord",
            "--record-subject",
            "rec_b",
            "--out",
            "after-both.archmap.json",
        ],
    );
    assert_eq!(rc_ib, 0, "stderr: {err_ib}");
    assert!(out_ib.contains("\"verdict\":\"bounded_pass\""));
    assert!(out_ib.contains("\"is_bounded_scope\":true"));
    assert!(out_ib.contains("\"universal_proof_claimed\":false"));

    let (rc_ev, out_ev, err_ev) = run_cli(
        &dir,
        &[
            "evidence",
            "--archmap",
            "after-both.archmap.json",
            "--root",
            ".",
            "--all",
        ],
    );
    assert_eq!(rc_ev, 0, "stderr: {err_ev}");
    assert!(out_ev.contains("\"all_fresh\":true"));

    let (rc_run, out_run, err_run) = run_cli(
        &dir,
        &[
            "run",
            "--atom-definition",
            &def,
            "--law",
            &law,
            "--archmap",
            "after-both.archmap.json",
            "--ask",
            "ce=check(NonAtomic.withinCap,bind.s=@tla_a/st_ce)",
            "--ask",
            "sel_a=check(Selection.survives,bind.r=@tla_a/rec_a)",
            "--ask",
            "sel_b=check(Selection.survives,bind.r=@tla_b/rec_b)",
            "--ask",
            "guard_b=check(Selection.boundedGuard,bind.r=@tla_b/rec_b)",
        ],
    );
    assert_eq!(rc_run, 1, "stderr: {err_run}");
    assert!(
        out_run
            .contains("\"id\":\"ce\",\"outputs\":{},\"question\":\"check\",\"status\":\"refuted\"")
    );
    assert!(
        out_run.contains(
            "\"id\":\"sel_a\",\"outputs\":{},\"question\":\"check\",\"status\":\"refuted\""
        )
    );
    assert!(out_run.contains(
        "\"id\":\"sel_b\",\"outputs\":{},\"question\":\"check\",\"status\":\"established\""
    ));
    assert!(out_run.contains(
        "\"id\":\"guard_b\",\"outputs\":{},\"question\":\"check\",\"status\":\"established\""
    ));
}

#[test]
fn tla_exact_finite_domain_and_deadlock_ingest() {
    let dir = workdir("tla_exact_deadlock");
    let (def, law, map) = write_claim_bundle(&dir);

    let (rc_e, out_e, err_e) = run_cli(
        &dir,
        &[
            "tla",
            "export",
            "--atom-definition",
            &def,
            "--law",
            &law,
            "--archmap",
            &map,
            "--reading",
            "ExactBool",
            "--snapshot",
            "init",
            "--subject",
            "bt",
            "--out",
            "exp-bool",
        ],
    );
    assert_eq!(rc_e, 0, "stderr: {err_e}");
    assert!(out_e.contains("\"correspondence_kind\":\"exact_finite_domain\""));

    write_text(
        &dir,
        "exp-bool/deadlock.log",
        "TLC2 Version 2026.12.01\n\
Error: Deadlock reached.\n\
Error: The behavior up to this point is:\n\
State 1: <Initial predicate>\n\
locked = TRUE\n\
\n\
2 states generated, 1 distinct states found, 0 states left on queue.\n",
    );
    let (rc_i, out_i, err_i) = run_cli(
        &dir,
        &[
            "tla",
            "ingest",
            "--mapping",
            "exp-bool/tla-mapping.json",
            "--tlc-log",
            "exp-bool/deadlock.log",
            "--archmap",
            &map,
            "--root",
            ".",
            "--out",
            "after-dl.archmap.json",
        ],
    );
    assert_eq!(rc_i, 0, "stderr: {err_i}");
    assert!(out_i.contains("\"deadlock\":true"));
    assert!(out_i.contains("\"verdict\":\"counterexample_found\""));
}

#[test]
fn tla_export_and_ingest_fail_closed_on_missing_prereqs_unsupported_and_truncated_log() {
    let dir = workdir("tla_fail_closed");
    let (def, law, map) = write_claim_bundle(&dir);

    // 1. Missing --bound for Z field -> exit 65
    let (rc_nb, _, err_nb) = run_cli(
        &dir,
        &[
            "tla",
            "export",
            "--atom-definition",
            &def,
            "--law",
            &law,
            "--archmap",
            &map,
            "--reading",
            "Atomic",
            "--snapshot",
            "init",
            "--subject",
            "st",
            "--out",
            "out-nb",
        ],
    );
    assert_eq!(rc_nb, 65);
    assert!(err_nb.contains("missing explicit finite bound"));

    // 2. Unobserved field -> exit 65
    let (rc_unobs, _, err_unobs) = run_cli(
        &dir,
        &[
            "tla",
            "export",
            "--atom-definition",
            &def,
            "--law",
            &law,
            "--archmap",
            &map,
            "--reading",
            "Atomic",
            "--snapshot",
            "init",
            "--subject",
            "st_missing",
            "--bound",
            "w1=0..2",
            "--bound",
            "w2=0..2",
            "--bound",
            "claimed=0..2",
            "--bound",
            "cap=1..1",
            "--out",
            "out-unobs",
        ],
    );
    assert_eq!(rc_unobs, 65);
    assert!(err_unobs.contains("unobserved field"));

    // 3. Unsupported expression (forall) -> exit 69
    let (rc_q, _, err_q) = run_cli(
        &dir,
        &[
            "tla",
            "export",
            "--atom-definition",
            &def,
            "--law",
            &law,
            "--archmap",
            &map,
            "--reading",
            "UnsupportedQuant",
            "--snapshot",
            "init",
            "--subject",
            "st",
            "--bound",
            "w1=0..2",
            "--bound",
            "w2=0..2",
            "--bound",
            "claimed=0..2",
            "--bound",
            "cap=1..1",
            "--out",
            "out-q",
        ],
    );
    assert_eq!(rc_q, 69);
    assert!(err_q.contains("quantifier(forall/exists)"));

    // 4. Unsupported field type (Text) -> exit 69
    let (rc_ty, _, err_ty) = run_cli(
        &dir,
        &[
            "tla",
            "export",
            "--atom-definition",
            &def,
            "--law",
            &law,
            "--archmap",
            &map,
            "--reading",
            "UnsupportedType",
            "--snapshot",
            "init",
            "--subject",
            "tr_text",
            "--out",
            "out-ty",
        ],
    );
    assert_eq!(rc_ty, 69);
    assert!(err_ty.contains("unsupported field type"));

    // 5. Truncated TLC log -> exit 65
    let (rc_ok, _, _) = run_cli(
        &dir,
        &[
            "tla",
            "export",
            "--atom-definition",
            &def,
            "--law",
            &law,
            "--archmap",
            &map,
            "--reading",
            "ExactBool",
            "--snapshot",
            "init",
            "--subject",
            "bt",
            "--out",
            "exp-ok",
        ],
    );
    assert_eq!(rc_ok, 0);
    write_text(&dir, "exp-ok/trunc.log", "TLC2 Version 2026\nStarting...\n");
    let (rc_tr, _, err_tr) = run_cli(
        &dir,
        &[
            "tla",
            "ingest",
            "--mapping",
            "exp-ok/tla-mapping.json",
            "--tlc-log",
            "exp-ok/trunc.log",
            "--archmap",
            &map,
            "--root",
            ".",
            "--out",
            "bad.archmap.json",
        ],
    );
    assert_eq!(rc_tr, 65);
    assert!(err_tr.contains("unrecognized or aborted TLC log"));

    // 6. Help exits 0
    let (rc_h, out_h, _) = run_cli(&dir, &["help", "tla"]);
    assert_eq!(rc_h, 0);
    assert!(out_h.contains("archsig tla export"));
    assert!(out_h.contains("archsig tla ingest"));
}
