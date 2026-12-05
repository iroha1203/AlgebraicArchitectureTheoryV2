//! AAT 第20章後半（`shigure visibility`）入力層→変換層→ソルバラウンドトリップおよび負例テスト。

use super::*;
use crate::ir::result::{SilenceReason, Verdict};
use crate::solver::solve_visibility_task;
use archsig_common::control::Control;
use archsig_input::definition::check_definitions;
use archsig_input::input::{CheckedInputs, InputSources, check_inputs};

const ATOMS_JSON: &str = r#"{
  "format": "archsig.atom-definition/1",
  "semantics": "archsig/0.6.0",
  "vocabularies": [
    {
      "semantics": "archsig/0.6.0",
      "namespace": "Ch20Vocab",
      "version": "1",
      "dependencies": [],
      "declarations": [
        {
          "kind": "entity",
          "name": "Ch20Vocab.Module",
          "meaning": "Chapter 20 visibility module entity.",
          "parameters": [],
          "fields": [
            { "name": "port", "type": "Q", "meaning": "Observed port index." },
            { "name": "hidden", "type": "Q", "meaning": "Unobserved internal slot." }
          ],
          "alignments": []
        }
      ]
    }
  ]
}"#;

fn vocab_digest() -> String {
    let defs = check_definitions(&[("def0", ATOMS_JSON.as_bytes())]).unwrap();
    defs.vocabularies()["Ch20Vocab"].digest.clone()
}

fn archmap_json(digest: &str) -> String {
    format!(
        r#"{{
  "format": "archsig.archmap/2",
  "semantics": "archsig/0.6.0",
  "vocabularies": [{{"namespace":"Ch20Vocab","version":"1","digest":"{digest}"}}],
  "sources": [{{"id":"s1","uri":"file://mod.rs","revision":"r1","digest":"sha256:0000000000000000000000000000000000000000000000000000000000000002"}}],
  "origins": [
    {{"id":"o_static","mode":"observed","method":"ast","kind":"static_analysis","locations":[{{"source":"s1","path":"src/mod.rs","span":[1,10]}}]}},
    {{"id":"o_rt","mode":"observed","method":"probe","kind":"runtime_observation","locations":[{{"source":"s1","path":"src/rt.rs","span":[1,10]}}]}}
  ],
  "snapshots": [{{
    "id": "snap1",
    "origin": "o_static",
    "subjects": [{{"id":"m1","type":"Ch20Vocab.Module","origin":"o_static"}}],
    "atoms": [
      {{"id":"a_port","subject":"m1","field":"Ch20Vocab.Module.port","value":["1","1"],"origin":"o_rt"}}
    ]
  }}]
}}"#
    )
}

fn try_check(law_body: &str) -> Result<CheckedInputs, String> {
    let d = vocab_digest();
    let am = archmap_json(&d);
    let law_src = format!(
        "law \"archsig.law/2\" semantics \"archsig/0.6.0\";\nreading R {{\n  use vocabulary Ch20Vocab version \"1\" digest \"{d}\";\n{law_body}\n}}\n"
    );
    check_inputs(
        InputSources::from_bytes(
            vec![ATOMS_JSON.as_bytes().to_vec()],
            law_src.into_bytes(),
            am.into_bytes(),
        ),
        &Control::unlimited(),
    )
    .map_err(|e| format!("{e:?}"))
}

fn solve_first(law_body: &str) -> crate::ir::result::ShigureOutcome {
    let inputs = try_check(law_body).expect("inputs should validate");
    let names = list_shigure_visibility_tasks(&inputs);
    assert_eq!(names.len(), 1);
    let task = ShigureConverter::for_task(&names[0])
        .with_snapshot("snap1")
        .convert_visibility(&inputs)
        .expect("lower visibility");
    solve_visibility_task(&task)
}

#[test]
fn roundtrip_example_20_23_affine_completion_and_json() {
    let outcome = solve_first(
        r#"
shigure visibility Ex23 {
  domain Q;
  origin static_analysis "src/mod.rs";
  coord port observed Ch20Vocab.Module.port;
  affine {
    coords [x, y];
    patch P1 {
      coords [x, y];
      base_point [0, 0];
      direction_matrix [[1, 0], [0, 1]];
      eval_matrix [[1, 1]];
      eval_offset [0];
      pub_matrix [];
    }
    patch P2 {
      coords [x, y];
      base_point [0, 0];
      direction_matrix [[1, 0], [0, 1]];
      eval_matrix [[1, 1]];
      eval_offset [0];
      pub_matrix [];
    }
    law_support L1 support [x, y] patch P1;
    law_support L2 support [x, y] patch P2;
    shared_readout sum between P1, P2 on [x, y] {
      left P1 [[1, 1]];
      right P2 [[1, 1]];
    }
    candidate cand_x cost 2 origin runtime_observation "src/rt.rs"; {
      shared between P1, P2 on [x] {
        left P1 [[1]];
        right P2 [[1]];
      }
    }
    candidate cand_y cost 1 origin runtime_observation "src/rt.rs"; {
      shared between P1, P2 on [y] {
        left P1 [[1]];
        right P2 [[1]];
      }
    }
  }
}
"#,
    );
    assert_eq!(outcome.verdict, Verdict::Established);
    let vis = outcome.visibility.as_ref().expect("visibility detail");
    assert!(vis.initial_locally_visible);
    assert!(!vis.initial_shared_faithful);
    assert!(
        vis.false_match_counterexample
            .as_ref()
            .is_some_and(|c| c.verified)
    );
    assert_eq!(
        vis.minimal_completions,
        vec![vec!["cand_x".to_owned()], vec!["cand_y".to_owned()]]
    );
    assert_eq!(vis.min_cost_completions.len(), 1);
    assert_eq!(vis.min_cost_completions[0].candidates, vec!["cand_y"]);
    assert_eq!(vis.min_cost_completions[0].total_cost, "1");
    assert!(vis.reevaluation.matched);
    let json = outcome.to_json().canonical();
    assert!(json.contains(r#""completion_exists":true"#));
}

#[test]
fn unobserved_coord_and_nonlinear_flag_return_undetermined() {
    let unobs = solve_first(
        r#"
shigure visibility MissingSlot {
  domain Q;
  origin static_analysis "src/mod.rs";
  coord hidden observed Ch20Vocab.Module.hidden;
  affine {
    coords [x];
    patch P1 {
      coords [x];
      base_point [0];
      direction_matrix [[1]];
      eval_matrix [[1]];
      eval_offset [0];
      pub_matrix [[1]];
    }
  }
}
"#,
    );
    assert!(matches!(
        unobs.verdict,
        Verdict::Undetermined(SilenceReason::UnobservedDependency { .. })
    ));

    let nl = solve_first(
        r#"
shigure visibility NL {
  domain Q;
  origin static_analysis "src/mod.rs";
  nonlinear_out_of_scope;
}
"#,
    );
    assert!(matches!(
        nl.verdict,
        Verdict::Undetermined(SilenceReason::NonLinearRationalOrIntegerExistence { .. })
    ));
}

#[test]
fn rejects_escaping_support_negative_cost_unequal_shared_and_forbidden_words() {
    let esc = try_check(
        r#"
shigure visibility Esc {
  domain Q;
  origin static_analysis "src/mod.rs";
  affine {
    coords [x, y];
    patch P1 {
      coords [x];
      base_point [0];
      direction_matrix [[1]];
      eval_matrix [[1]];
      eval_offset [0];
      pub_matrix [];
    }
    patch P2 {
      coords [y];
      base_point [0];
      direction_matrix [[1]];
      eval_matrix [[1]];
      eval_offset [0];
      pub_matrix [];
    }
    law_support L1 support [y] patch P1;
  }
}
"#,
    )
    .unwrap_err();
    assert!(esc.contains("escapes assigned patch"));

    let neg = try_check(
        r#"
shigure visibility NegCost {
  domain Q;
  origin static_analysis "src/mod.rs";
  affine {
    coords [x];
    patch P1 {
      coords [x];
      base_point [0];
      direction_matrix [[1]];
      eval_matrix [[1]];
      eval_offset [0];
      pub_matrix [];
    }
    candidate c1 cost -1 origin runtime_observation "src/rt.rs"; {
      local P1 [[1]];
    }
  }
}
"#,
    )
    .unwrap_err();
    assert!(neg.contains("negative"));

    let mismatch = try_check(
        r#"
shigure visibility BadShared {
  domain Q;
  origin static_analysis "src/mod.rs";
  affine {
    coords [x, y];
    patch P1 {
      coords [x, y];
      base_point [0, 0];
      direction_matrix [[1, 0], [0, 1]];
      eval_matrix [[1, 0]];
      eval_offset [0];
      pub_matrix [];
    }
    patch P2 {
      coords [x, y];
      base_point [0, 0];
      direction_matrix [[1, 0], [0, 1]];
      eval_matrix [[1, 0]];
      eval_offset [0];
      pub_matrix [];
    }
    shared_readout sr1 between P1, P2 on [x] {
      left P1 [[1]];
      right P2 [[2]];
    }
  }
}
"#,
    )
    .unwrap_err();
    assert!(mismatch.contains("must be equal"));

    let forb = try_check(
        r#"
shigure visibility Forbidden {
  domain Q;
  origin static_analysis "src/mod.rs";
  locally_visible;
}
"#,
    )
    .unwrap_err();
    assert!(forb.contains("locally_visible"));
}
