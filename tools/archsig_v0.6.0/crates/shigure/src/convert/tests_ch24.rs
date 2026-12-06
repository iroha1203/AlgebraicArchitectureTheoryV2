//! AAT 第24章（`shigure safe_scheme`）入力層→変換層→ソルバラウンドトリップおよび負例テスト。

use super::*;
use crate::ir::result::{SilenceReason, Verdict};
use crate::solver::solve_safe_scheme_task;
use archsig_common::control::Control;
use archsig_input::definition::check_definitions;
use archsig_input::input::{CheckedInputs, InputSources, check_inputs};

const ATOMS_JSON: &str = r#"{
  "format": "archsig.atom-definition/1",
  "semantics": "archsig/0.6.0",
  "vocabularies": [
    {
      "semantics": "archsig/0.6.0",
      "namespace": "Ch24Vocab",
      "version": "1",
      "dependencies": [],
      "declarations": [
        {
          "kind": "entity",
          "name": "Ch24Vocab.Mod",
          "meaning": "Chapter 24 test entity.",
          "parameters": [],
          "fields": [
            { "name": "coeff", "type": "Q", "meaning": "Observed parameter." },
            { "name": "hidden", "type": "Q", "meaning": "Unobserved parameter." }
          ],
          "alignments": []
        }
      ]
    }
  ]
}"#;

fn check_ch24(law_body: &str, atoms_block: &str) -> CheckedInputs {
    let defs = check_definitions(&[("def0", ATOMS_JSON.as_bytes())]).unwrap();
    let digest = defs.vocabularies()["Ch24Vocab"].digest.clone();
    let law = format!(
        "law \"archsig.law/2\" semantics \"archsig/0.6.0\";\nreading Ch24R {{\n  use vocabulary Ch24Vocab version \"1\" digest \"{digest}\";\n{law_body}\n}}\n"
    );
    let map = format!(
        r#"{{
  "format": "archsig.archmap/2",
  "semantics": "archsig/0.6.0",
  "vocabularies": [{{"namespace":"Ch24Vocab","version":"1","digest":"{digest}"}}],
  "sources": [{{"id":"s1","uri":"file://m.rs","revision":"r1","digest":"sha256:0000000000000000000000000000000000000000000000000000000000000001"}}],
  "origins": [
    {{"id":"o_sa","mode":"observed","method":"ast","kind":"static_analysis","locations":[{{"source":"s1","path":"src/m.rs","span":[1,10]}}]}},
    {{"id":"o_rt","mode":"observed","method":"probe","kind":"runtime_observation","locations":[{{"source":"s1","path":"src/rt.rs","span":[1,10]}}]}}
  ],
  "snapshots": [{{
    "id": "snap1",
    "origin": "o_sa",
    "subjects": [{{"id":"m1","type":"Ch24Vocab.Mod","origin":"o_sa"}}],
    "atoms": [{atoms_block}]
  }}]
}}"#
    );
    check_inputs(
        InputSources::from_bytes(
            vec![ATOMS_JSON.as_bytes().to_vec()],
            law.into_bytes(),
            map.into_bytes(),
        ),
        &Control::unlimited(),
    )
    .expect("valid ch24 inputs")
}

#[test]
fn convert_and_solve_ch24_observed_param_and_missing_slot() {
    let inputs = check_ch24(
        r#"
  shigure safe_scheme ObsParam {
    domain Q;
    origin static_analysis "src/m.rs";
    coord c observed Ch24Vocab.Mod.coeff;
    vars [x];
    law l1: x - 1 = 0;
    operation f { x = c * x + 1; }
    initial_state s_obs { x = observed Ch24Vocab.Mod.coeff; }
  }

  shigure safe_scheme MissingSlot {
    domain Q;
    origin static_analysis "src/m.rs";
    vars [x];
    law l1: x = 0;
    operation f { x = x; }
    initial_state s_miss { x = observed Ch24Vocab.Mod.hidden; }
  }
"#,
        r#"{"id":"a1","subject":"m1","field":"Ch24Vocab.Mod.coeff","value":["2","1"],"origin":"o_rt"}"#,
    );
    let listed = list_shigure_safe_scheme_tasks(&inputs);
    assert_eq!(
        listed,
        vec!["Ch24R.MissingSlot".to_owned(), "Ch24R.ObsParam".to_owned()]
    );

    let conv_ok = ShigureConverter::for_task("Ch24R.ObsParam").with_snapshot("snap1");
    let task_ok = conv_ok.convert_safe_scheme(&inputs).unwrap();
    let out_ok = solve_safe_scheme_task(&task_ok);
    // x = 2 で初期値 l1 (x - 1 = 0) すら不成立 → Refuted かつ len 0 反例語、o_rt 由来保持
    assert_eq!(out_ok.verdict, Verdict::Refuted);
    assert!(
        out_ok
            .provenance
            .origins
            .iter()
            .any(|o| o.origin_id == "o_rt")
    );

    let conv_miss = ShigureConverter::for_task("Ch24R.MissingSlot").with_snapshot("snap1");
    let task_miss = conv_miss.convert_safe_scheme(&inputs).unwrap();
    let out_miss = solve_safe_scheme_task(&task_miss);
    assert!(matches!(
        out_miss.verdict,
        Verdict::Undetermined(SilenceReason::UnobservedDependency { ref slots })
            if !slots.is_empty()
    ));
}
