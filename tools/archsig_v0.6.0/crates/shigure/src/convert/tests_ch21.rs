//! 第21章後半（`shigure repair_obs`）入力層→変換層→ソルバラウンドトリップ及び負例テスト。

use super::*;
use crate::ir::result::{SilenceReason, Verdict};
use crate::solver::solve_repair_obs_task;
use archsig_common::control::Control;
use archsig_input::definition::check_definitions;
use archsig_input::input::{CheckedInputs, InputSources, check_inputs};

const ATOMS_JSON: &str = r#"{
  "format": "archsig.atom-definition/1",
  "semantics": "archsig/0.6.0",
  "vocabularies": [
    {
      "semantics": "archsig/0.6.0",
      "namespace": "Ch21Vocab",
      "version": "1",
      "dependencies": [],
      "declarations": [
        {
          "kind": "entity",
          "name": "Ch21Vocab.Node",
          "meaning": "Ch21 conversion test entity.",
          "parameters": [],
          "fields": [
            { "name": "coeff", "type": "Z", "meaning": "Observed integer value." },
            { "name": "missing_coeff", "type": "Z", "meaning": "Unobserved integer value." },
            { "name": "tag", "type": "Text", "meaning": "Symbolic response tag." },
            { "name": "missing_tag", "type": "Text", "meaning": "Unobserved response tag." }
          ],
          "alignments": []
        }
      ]
    }
  ]
}"#;

fn vocab_digest() -> String {
    let defs = check_definitions(&[("def0", ATOMS_JSON.as_bytes())]).unwrap();
    defs.vocabularies()["Ch21Vocab"].digest.clone()
}

fn archmap_json(digest: &str) -> String {
    format!(
        r#"{{
  "format": "archsig.archmap/2",
  "semantics": "archsig/0.6.0",
  "vocabularies": [{{"namespace":"Ch21Vocab","version":"1","digest":"{digest}"}}],
  "sources": [{{"id":"s1","uri":"file://node.rs","revision":"r1","digest":"sha256:0000000000000000000000000000000000000000000000000000000000000001"}}],
  "origins": [
    {{"id":"o_static","mode":"observed","method":"ast","kind":"static_analysis","locations":[{{"source":"s1","path":"src/node.rs","span":[1,10]}}]}},
    {{"id":"o_rt","mode":"observed","method":"probe","kind":"runtime_observation","locations":[{{"source":"s1","path":"src/rt.rs","span":[1,10]}}]}}
  ],
  "snapshots": [{{
    "id": "snap1",
    "origin": "o_static",
    "subjects": [{{"id":"n1","type":"Ch21Vocab.Node","origin":"o_static"}}],
    "atoms": [
      {{"id":"a_coeff","subject":"n1","field":"Ch21Vocab.Node.coeff","value":"1","origin":"o_rt"}},
      {{"id":"a_tag","subject":"n1","field":"Ch21Vocab.Node.tag","value":"ok","origin":"o_rt"}}
    ]
  }}]
}}"#
    )
}

fn try_check(law_body: &str) -> Result<CheckedInputs, String> {
    let d = vocab_digest();
    let law = format!(
        "law \"archsig.law/2\" semantics \"archsig/0.6.0\";\nreading R21 {{\n  use vocabulary Ch21Vocab version \"1\" digest \"{d}\";\n{law_body}\n}}\n"
    );
    check_inputs(
        InputSources::from_bytes(
            vec![ATOMS_JSON.as_bytes().to_vec()],
            law.into_bytes(),
            archmap_json(&d).into_bytes(),
        ),
        &Control::unlimited(),
    )
    .map_err(|e| format!("{e:?}"))
}

fn check_ok(law_body: &str) -> CheckedInputs {
    try_check(law_body).expect("Ch21 law should check")
}

#[test]
fn round_trip_all_four_ch21_sections_and_from_observations() {
    let law = r#"
  shigure family ObsFam {
    domain Q;
    realizations U {
      u_vars [a, b];
      b_vars [];
      reading_q [];
      member u_ok1 { origin static_analysis "sa"; set a = 0; set b = 0; }
      member u_ok2 { origin static_analysis "sa"; set a = 0; set b = 1; }
      member u_bad1 { origin static_analysis "sa"; set a = 1; set b = 0; }
      member u_bad2 { origin static_analysis "sa"; set a = 1; set b = 1; }
    }
    candidates C {
      c_vars [c];
      pi [];
      member c0 { origin static_analysis "sa"; set c = 0; }
    }
    goodness direct {
      equation diag: a = c;
    }
  }

  shigure observations ObsBridge {
    family ObsFam;
    point_domain rational_points;
    base_value [];
    observe obs_a { origin runtime_observation "oa"; cost 1; component v: a; }
    observe obs_b { origin runtime_observation "ob"; cost 2; component v: b; }
  }

  shigure repair_obs FromObsBridge {
    domain Q;
    origin static_analysis "ro_base";
    adaptive {
      from_observations ObsBridge;
    }
  }

  shigure repair_obs DirectAll {
    domain Z;
    origin static_analysis "base";
    conservation {
      finite_exponent 4;
      dim0 3;
      dim1 4;
      dim2 2;
      d0 [[-1, 1, 0], [-1, 1, 0], [0, -1, 1], [0, -1, 1]];
      d1 [[1, -1, 0, 0], [0, 0, 1, -1]];
      always_allowed [0, 1];
      edge b coords [2];
      edge c coords [3];
      scope empty [];
      scope only_b [b];
      scope both [b, c];
    }
    integer_sufficiency {
      num_repair_vars 1;
      num_input_vars 1;
      d_matrix [[2]];
      b_matrix [[1]];
      b0 [0];
      v0 [observed @snap1/n1.Ch21Vocab.Node.coeff];
      query v_exact linear [1] cost 1 origin runtime_observation "qe";
    }
    overwrite_pareto {
      mode fixed_overwrite;
      nucleus_dim 1;
      input_dim 1;
      edge e1 {
        linear [[1]];
        base_translation [0];
        input_matrix [[1]];
      }
      face f1 {
        left [e1];
        right [];
        base_comparison [0];
        input_matrix [[0]];
      }
      v0 [observed @snap1/n1.Ch21Vocab.Node.coeff];
      query q1 linear [1] cost 1 origin runtime_observation "oq1";
      scope s0 edges [] cost 0;
      scope s1 edges [e1] cost 1;
      compare_overwrites(s0, s1);
      weight_query w1 alpha 1 beta 1;
    }
  }
"#;
    let inputs = check_ok(law);
    let list = list_shigure_repair_obs_tasks(&inputs);
    assert_eq!(list.len(), 2);

    let t_bridge = ShigureConverter::for_task("R21.FromObsBridge")
        .convert_repair_obs(&inputs)
        .expect("bridge convert");
    let out_bridge = solve_repair_obs_task(&t_bridge);
    assert_eq!(out_bridge.verdict, Verdict::Established);
    let adap = out_bridge.repair_obs.unwrap().adaptive.unwrap();
    assert!(adap.distinguishable);
    assert!(adap.tree_verified);
    assert_eq!(adap.adaptive_optimal_cost.as_deref(), Some("1"));

    let t_direct = ShigureConverter::for_task("R21.DirectAll")
        .convert_repair_obs(&inputs)
        .expect("direct convert");
    let out_direct = solve_repair_obs_task(&t_direct);
    assert_eq!(out_direct.verdict, Verdict::Established);
    let det = out_direct.repair_obs.unwrap();
    assert!(det.conservation.unwrap().complex_condition_verified);
    assert!(det.integer_sufficiency.unwrap().concrete_output_sufficient);
    assert_eq!(det.overwrite_pareto.unwrap().pareto_front.len(), 2);
}

#[test]
fn unobserved_slot_in_ch21_yields_undetermined_and_preserves_slot_name() {
    let law = r#"
  shigure repair_obs UnobsInt {
    domain Z;
    origin static_analysis "base";
    adaptive {
      query q1 cost 1 origin runtime_observation "q1";
      candidate c1 output good { q1 = observed @snap1/n1.Ch21Vocab.Node.missing_tag; }
      candidate c2 output bad { q1 = bad; }
    }
    integer_sufficiency {
      num_repair_vars 1;
      num_input_vars 1;
      d_matrix [[2]];
      b_matrix [[1]];
      b0 [observed @snap1/n1.Ch21Vocab.Node.missing_coeff];
      query v_mod2 residue [1] mod 2 cost 1 origin runtime_observation "m2";
    }
  }
"#;
    let inputs = check_ok(law);
    let task = ShigureConverter::for_task("R21.UnobsInt")
        .convert_repair_obs(&inputs)
        .expect("convert with unobserved");
    let out = solve_repair_obs_task(&task);
    match &out.verdict {
        Verdict::Undetermined(SilenceReason::UnobservedDependency { slots }) => {
            assert!(slots.iter().any(|s| s.contains("missing_tag")));
            assert!(slots.iter().any(|s| s.contains("missing_coeff")));
        }
        other => panic!("expected UnobservedDependency, got {other:?}"),
    }
}

#[test]
fn ch21_rejects_conclusion_injection_and_invalid_constraints() {
    let inj_adaptive = r#"
  shigure repair_obs decision_tree {
    domain Q;
    origin static_analysis "base";
    adaptive {
      query q1 origin runtime_observation "q1";
      candidate c1 output ok { q1 = yes; }
    }
  }
"#;
    assert!(try_check(inj_adaptive).is_err());

    let inj_pareto = r#"
  shigure repair_obs BadField {
    domain Q;
    origin static_analysis "base";
    adaptive {
      query pareto_front origin runtime_observation "q1";
      candidate c1 output ok { pareto_front = yes; }
    }
  }
"#;
    assert!(try_check(inj_pareto).is_err());

    let neg_cost = r#"
  shigure repair_obs NegCost {
    domain Q;
    origin static_analysis "base";
    adaptive {
      query q1 cost -1 origin runtime_observation "q1";
      candidate c1 output ok { q1 = a; }
    }
  }
"#;
    assert!(try_check(neg_cost).is_err());

    let dim_mismatch = r#"
  shigure repair_obs DimErr {
    domain Z;
    origin static_analysis "base";
    integer_sufficiency {
      num_repair_vars 2;
      num_input_vars 1;
      d_matrix [[1]];
      b_matrix [[1]];
      b0 [0];
    }
  }
"#;
    assert!(try_check(dim_mismatch).is_err());

    let bad_mod = r#"
  shigure repair_obs BadMod {
    domain Z;
    origin static_analysis "base";
    integer_sufficiency {
      num_repair_vars 1;
      num_input_vars 1;
      d_matrix [[2]];
      b_matrix [[1]];
      b0 [0];
      query q residue [1] mod 0 cost 1 origin runtime_observation "qm";
    }
  }
"#;
    assert!(try_check(bad_mod).is_err());

    let bad_weight = r#"
  shigure repair_obs BadWeight {
    domain Q;
    origin static_analysis "base";
    overwrite_pareto {
      mode fixed_overwrite;
      nucleus_dim 1;
      input_dim 1;
      edge e1 { linear [[1]]; base_translation [0]; input_matrix [[1]]; }
      scope s0 edges [] cost 0;
      weight_query w alpha 0 beta 1;
    }
  }
"#;
    assert!(try_check(bad_weight).is_err());

    let bad_q_residue = r#"
  shigure repair_obs BadQResidue {
    domain Q;
    origin static_analysis "base";
    overwrite_pareto {
      mode fixed_overwrite;
      nucleus_dim 1;
      input_dim 1;
      edge e1 { linear [[1]]; base_translation [0]; input_matrix [[1]]; }
      scope s0 edges [] cost 0;
      query qr residue [1] mod 2 cost 1 origin runtime_observation "obs";
    }
  }
"#;
    assert!(try_check(bad_q_residue).is_err());
}
