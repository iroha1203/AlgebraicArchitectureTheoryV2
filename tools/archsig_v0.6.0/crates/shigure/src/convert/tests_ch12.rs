//! AAT 第12章 `CheckedInputs` -> `CheckedMultiLiftTask` lowering テスト（#6839）。

use crate::convert::{ShigureConverter, ToShigureMultiLiftTask, list_shigure_multi_lift_tasks};
use archsig_common::control::Control;
use archsig_input::definition::check_definitions;
use archsig_input::input::{InputSources, check_inputs};

#[test]
fn converts_multi_lift_task_and_tracks_referenced_origins_and_missing_slots() {
    let defs_json = r#"{
      "format": "archsig.atom-definition/1",
      "semantics": "archsig/0.6.0",
      "vocabularies": [{
        "semantics": "archsig/0.6.0",
        "namespace": "Ch12Conv",
        "version": "1",
        "dependencies": [],
        "declarations": [{
          "kind": "entity",
          "name": "Ch12Conv.Node",
          "meaning": "Ch.12 lowering test entity.",
          "parameters": [],
          "fields": [
            { "name": "k", "type": "Q", "meaning": "Observed scalar." },
            { "name": "miss", "type": "Q", "meaning": "Unobserved scalar." }
          ],
          "alignments": []
        }]
      }]
    }"#;
    let defs = check_definitions(&[("def", defs_json.as_bytes())]).unwrap();
    let digest = defs.vocabularies()["Ch12Conv"].digest.clone();
    let law_src = format!(
        r#"law "archsig.law/2" semantics "archsig/0.6.0";
reading R12 {{
  use vocabulary Ch12Conv version "1" digest "{digest}";
  shigure multi_lift M1 {{
    domain Q;
    origin static_analysis "src/a.rs";
    coord k observed Ch12Conv.Node.k;
    triple_lift {{
      vars [x, y];
      law c: k * x - y = 0;
      base_point {{ x = 0; y = 0; }}
      direction v1 {{ x = 1; y = 2; }}
      direction v2 {{ x = 0; y = 1; }}
    }}
  }}
  shigure multi_lift M2 {{
    domain Q;
    origin static_analysis "src/b.rs";
    triple_lift {{
      vars [x];
      law l: x = 0;
      base_point {{ x = observed Ch12Conv.Node.miss; }}
      direction v1 {{ x = 1; }}
      direction v2 {{ x = 0; }}
    }}
  }}
}}"#
    );
    let archmap_json = format!(
        r#"{{
      "format": "archsig.archmap/2",
      "semantics": "archsig/0.6.0",
      "vocabularies": [{{ "namespace": "Ch12Conv", "version": "1", "digest": "{digest}" }}],
      "sources": [{{ "id": "s1", "uri": "file://a.rs", "revision": "r1", "digest": "sha256:0000000000000000000000000000000000000000000000000000000000000001" }}],
      "origins": [
        {{ "id": "o_used", "mode": "observed", "method": "ast", "kind": "static_analysis", "locations": [{{ "source": "s1", "path": "src/a.rs", "span": [1, 5] }}] }},
        {{ "id": "o_unused", "mode": "observed", "method": "ast", "kind": "llm_candidate", "locations": [{{ "source": "s1", "path": "src/u.rs", "span": [1, 5] }}] }}
      ],
      "snapshots": [{{
        "id": "snap1",
        "origin": "o_used",
        "subjects": [{{ "id": "n1", "type": "Ch12Conv.Node", "origin": "o_used" }}],
        "atoms": [
          {{ "id": "a_k", "subject": "n1", "field": "Ch12Conv.Node.k", "value": ["2", "1"], "origin": "o_used" }}
        ]
      }}]
    }}"#
    );
    let inputs = check_inputs(
        InputSources::from_bytes(
            vec![defs_json.as_bytes().to_vec()],
            law_src.into_bytes(),
            archmap_json.into_bytes(),
        ),
        &Control::unlimited(),
    )
    .unwrap();

    assert_eq!(
        list_shigure_multi_lift_tasks(&inputs),
        vec!["R12.M1".to_owned(), "R12.M2".to_owned()]
    );
    let conv1 = ShigureConverter::for_task("R12.M1").with_snapshot("snap1");
    let task1 = conv1.convert_multi_lift(&inputs).unwrap();
    assert!(task1.spec().unobserved_slots.is_empty());
    let origins: Vec<&str> = task1
        .provenance()
        .origins
        .iter()
        .map(|o| o.origin_id.as_str())
        .collect();
    assert!(origins.contains(&"o_used"));
    assert!(!origins.contains(&"o_unused"));

    let conv2 = ShigureConverter::for_task("R12.M2").with_snapshot("snap1");
    let task2 = conv2.convert_multi_lift(&inputs).unwrap();
    assert!(!task2.spec().unobserved_slots.is_empty());
}
