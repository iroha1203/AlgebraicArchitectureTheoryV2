//! AAT 第23章 §23.4 `hankel_realization` lowering 単体テスト。

use crate::convert::{
    ShigureConverter, ToShigureHankelRealizationTask, list_shigure_hankel_realization_tasks,
};
use archsig_common::control::Control;
use archsig_input::definition::check_definitions;
use archsig_input::input::{InputSources, check_inputs};

#[test]
fn converts_hankel_realization_with_observed_and_missing_coords() {
    let defs_json = r#"{
      "format": "archsig.atom-definition/1",
      "semantics": "archsig/0.6.0",
      "vocabularies": [{
        "semantics": "archsig/0.6.0",
        "namespace": "Ch23Conv",
        "version": "1",
        "dependencies": [],
        "declarations": [{
          "kind": "entity",
          "name": "Ch23Conv.Mod",
          "meaning": "Ch.23 lowering test entity.",
          "parameters": [],
          "fields": [
            { "name": "gain", "type": "Q", "meaning": "Observed gain." },
            { "name": "bias", "type": "Q", "meaning": "Missing bias." }
          ],
          "alignments": []
        }]
      }]
    }"#;
    let defs = check_definitions(&[("def", defs_json.as_bytes())]).unwrap();
    let digest = defs.vocabularies()["Ch23Conv"].digest.clone();
    let law_src = format!(
        r#"law "archsig.law/2" semantics "archsig/0.6.0";
reading R23 {{
  use vocabulary Ch23Conv version "1" digest "{digest}";
  shigure hankel_realization HankCase {{
    domain Q;
    origin static_analysis "src/h.rs";
    sort S {{ state_dim 1; input_dim 1; output_dim 1; }}
    op step : S -> S;
    hankel_table {{
      entry [] : S -> S = [[observed Ch23Conv.Mod.gain]];
      entry [step] : S -> S = [[observed Ch23Conv.Mod.bias]];
    }}
  }}
}}"#
    );
    let archmap = format!(
        r#"{{
  "format": "archsig.archmap/2",
  "semantics": "archsig/0.6.0",
  "vocabularies": [{{"namespace":"Ch23Conv","version":"1","digest":"{digest}"}}],
  "sources": [{{"id":"s1","uri":"file://h.rs","revision":"r1","digest":"sha256:0000000000000000000000000000000000000000000000000000000000000023"}}],
  "origins": [{{"id":"o1","mode":"observed","method":"ast","kind":"static_analysis","locations":[{{"source":"s1","path":"src/h.rs","span":[1,5]}}]}}],
  "snapshots": [{{
    "id": "snap1",
    "origin": "o1",
    "subjects": [{{"id":"m1","type":"Ch23Conv.Mod","origin":"o1"}}],
    "atoms": [
      {{"id":"a1","subject":"m1","field":"Ch23Conv.Mod.gain","value":["3","2"],"origin":"o1"}}
    ]
  }}]
}}"#
    );
    let sources = InputSources::from_bytes(
        vec![defs_json.as_bytes().to_vec()],
        law_src.into_bytes(),
        archmap.into_bytes(),
    );
    let inputs = check_inputs(sources, &Control::unlimited()).expect("checked inputs");
    let list = list_shigure_hankel_realization_tasks(&inputs);
    assert_eq!(list, vec!["R23.HankCase".to_owned()]);
    let task = ShigureConverter::default()
        .convert_hankel_realization(&inputs)
        .expect("convert");
    assert!(!task.spec().unobserved_slots.is_empty());
    assert!(!task.provenance().origins.is_empty());
}
