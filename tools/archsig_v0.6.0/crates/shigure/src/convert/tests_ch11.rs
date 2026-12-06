//! AAT 第11章 §11.12 `open_repair` lowering 単体テスト。

use crate::convert::{ShigureConverter, ToShigureOpenRepairTask, list_shigure_open_repair_tasks};
use archsig_common::control::Control;
use archsig_input::definition::check_definitions;
use archsig_input::input::{InputSources, check_inputs};

#[test]
fn converts_open_repair_with_observed_coord_and_subdivision() {
    let defs_json = r#"{
      "format": "archsig.atom-definition/1",
      "semantics": "archsig/0.6.0",
      "vocabularies": [{
        "semantics": "archsig/0.6.0",
        "namespace": "Ch11Conv",
        "version": "1",
        "dependencies": [],
        "declarations": [{
          "kind": "entity",
          "name": "Ch11Conv.Edge",
          "meaning": "Ch.11 lowering test entity.",
          "parameters": [],
          "fields": [
            { "name": "defect_val", "type": "Q", "meaning": "Observed defect." }
          ],
          "alignments": []
        }]
      }]
    }"#;
    let defs = check_definitions(&[("def", defs_json.as_bytes())]).unwrap();
    let digest = defs.vocabularies()["Ch11Conv"].digest.clone();
    let law_src = format!(
        r#"law "archsig.law/2" semantics "archsig/0.6.0";
reading R11 {{
  use vocabulary Ch11Conv version "1" digest "{digest}";
  shigure open_repair OpenCase {{
    domain Q;
    origin static_analysis "src/e1.rs";
    coord d observed Ch11Conv.Edge.defect_val;
    closed_impossibility {{
      kernel_dim 1;
      vertices [u, v];
      fixed_vertices [u];
      edge e1: u -> v candidate local_allowed = true ambient_allowed = true;
      face f1: [e1] = [e1] defect [observed Ch11Conv.Edge.defect_val];
    }}
    internal_replace {{
      shared_vars [z];
      before {{
        internal_vars [y];
        law l1: z = y;
      }}
      after {{
        internal_vars [y1, y2];
        law l2: z = y1 + y2;
      }}
      subdivision {{
        replaced_edge y;
        split_edges [y1, y2];
        transport_factor 1;
        new_vertex_fixed = false;
      }}
    }}
  }}
}}"#
    );
    let archmap_json = format!(
        r#"{{
      "format": "archsig.archmap/2",
      "semantics": "archsig/0.6.0",
      "vocabularies": [{{ "namespace": "Ch11Conv", "version": "1", "digest": "{digest}" }}],
      "sources": [{{ "id": "s1", "uri": "file://e1.rs", "revision": "r1", "digest": "sha256:0000000000000000000000000000000000000000000000000000000000000001" }}],
      "origins": [
        {{ "id": "o1", "mode": "observed", "method": "ast", "kind": "static_analysis", "locations": [{{ "source": "s1", "path": "src/e1.rs", "span": [1, 5] }}] }}
      ],
      "snapshots": [{{
        "id": "snap1",
        "origin": "o1",
        "subjects": [{{ "id": "e1", "type": "Ch11Conv.Edge", "origin": "o1" }}],
        "atoms": [
          {{ "id": "a1", "subject": "e1", "field": "Ch11Conv.Edge.defect_val", "value": ["1", "1"], "origin": "o1" }}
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

    let list = list_shigure_open_repair_tasks(&inputs);
    assert_eq!(list, vec!["R11.OpenCase"]);

    let conv = ShigureConverter::for_task("R11.OpenCase").with_snapshot("snap1");
    let task = conv.convert_open_repair(&inputs).expect("convert");
    assert!(task.spec().unobserved_slots.is_empty());
    let ci = task.spec().closed_impossibility.as_ref().expect("ci");
    assert_eq!(ci.faces.len(), 1);
    let ir = task.spec().internal_replace.as_ref().expect("ir");
    assert!(ir.subdivision.is_some());
}
