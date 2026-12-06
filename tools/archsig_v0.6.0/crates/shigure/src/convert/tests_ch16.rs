//! AAT 第16章 §16.12・付録 C `integer_obstruction` lowering 単体テスト。

use crate::convert::{
    ShigureConverter, ToShigureIntObsTask, list_shigure_integer_obstruction_tasks,
};
use archsig_common::control::Control;
use archsig_input::definition::check_definitions;
use archsig_input::input::{InputSources, check_inputs};

const DEFS_JSON: &str = r#"{
  "format": "archsig.atom-definition/1",
  "semantics": "archsig/0.6.0",
  "vocabularies": [{
    "semantics": "archsig/0.6.0",
    "namespace": "Ch16Conv",
    "version": "1",
    "dependencies": [],
    "declarations": [{
      "kind": "entity",
      "name": "Ch16Conv.Mod",
      "meaning": "Ch.16 lowering test entity.",
      "parameters": [],
      "fields": [
        { "name": "u", "type": "Z", "meaning": "Observed cocycle scalar." },
        { "name": "missing_u", "type": "Z", "meaning": "Missing cocycle scalar." }
      ],
      "alignments": []
    }]
  }]
}"#;

#[test]
fn converts_integer_obstruction_with_observed_and_missing_coords() {
    let defs = check_definitions(&[("def", DEFS_JSON.as_bytes())]).unwrap();
    let digest = defs.vocabularies()["Ch16Conv"].digest.clone();
    let law_src = format!(
        r#"law "archsig.law/2" semantics "archsig/0.6.0";
reading R16 {{
  use vocabulary Ch16Conv version "1" digest "{digest}";
  shigure integer_obstruction ObsCase {{
    domain Z;
    origin static_analysis "src/m.rs";
    complex C {{
      dims [0, 1, 1];
      diff 1 = [[-2]];
    }}
    repair_check {{
      degree 2;
      cocycle [observed Ch16Conv.Mod.u];
    }}
  }}
  shigure integer_obstruction MissingCase {{
    domain Z;
    origin static_analysis "src/m.rs";
    complex C {{
      dims [0, 1, 1];
      diff 1 = [[-2]];
    }}
    repair_check {{
      degree 2;
      cocycle [observed Ch16Conv.Mod.missing_u];
    }}
  }}
}}"#
    );
    let archmap = format!(
        r#"{{
  "format": "archsig.archmap/2",
  "semantics": "archsig/0.6.0",
  "vocabularies": [{{"namespace":"Ch16Conv","version":"1","digest":"{digest}"}}],
  "sources": [{{"id":"s1","uri":"file://m.rs","revision":"r1","digest":"sha256:0000000000000000000000000000000000000000000000000000000000000016"}}],
  "origins": [{{"id":"o1","mode":"observed","method":"ast","kind":"static_analysis","locations":[{{"source":"s1","path":"src/m.rs","span":[1,5]}}]}}],
  "snapshots": [{{
    "id": "snap1",
    "origin": "o1",
    "subjects": [{{"id":"m1","type":"Ch16Conv.Mod","origin":"o1"}}],
    "atoms": [
      {{"id":"a1","subject":"m1","field":"Ch16Conv.Mod.u","value":"1","origin":"o1"}}
    ]
  }}]
}}"#
    );
    let sources = InputSources::from_bytes(
        vec![DEFS_JSON.as_bytes().to_vec()],
        law_src.into_bytes(),
        archmap.into_bytes(),
    );
    let inputs = check_inputs(sources, &Control::unlimited()).expect("checked inputs");
    let list = list_shigure_integer_obstruction_tasks(&inputs);
    assert_eq!(
        list,
        vec!["R16.MissingCase".to_owned(), "R16.ObsCase".to_owned()]
    );
    let obs_task = ShigureConverter::for_task("R16.ObsCase")
        .convert_integer_obstruction(&inputs)
        .expect("convert obs");
    assert!(obs_task.spec().unobserved_slots.is_empty());
    assert!(!obs_task.provenance().origins.is_empty());

    let missing_task = ShigureConverter::for_task("R16.MissingCase")
        .convert_integer_obstruction(&inputs)
        .expect("convert missing");
    assert!(!missing_task.spec().unobserved_slots.is_empty());
}
