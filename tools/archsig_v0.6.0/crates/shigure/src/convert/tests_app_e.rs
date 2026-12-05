//! 付録 E（`shigure migration_plan`）入力層→変換層→ソルバラウンドトリップおよび負例テスト。

use super::*;
use crate::ir::result::{SilenceReason, Verdict};
use crate::solver::solve_migration_plan_task;
use archsig_common::control::Control;
use archsig_input::definition::check_definitions;
use archsig_input::input::{CheckedInputs, InputSources, check_inputs};

const ATOMS_JSON: &str = r#"{
  "format": "archsig.atom-definition/1",
  "semantics": "archsig/0.6.0",
  "vocabularies": [
    {
      "semantics": "archsig/0.6.0",
      "namespace": "AppEVocab",
      "version": "1",
      "dependencies": [],
      "declarations": [
        {
          "kind": "entity",
          "name": "AppEVocab.Service",
          "meaning": "Appendix E migration service entity.",
          "parameters": [],
          "fields": [
            { "name": "tier", "type": "Z", "meaning": "Observed service tier." },
            { "name": "missing_cap", "type": "Z", "meaning": "Unobserved service capacity." }
          ],
          "alignments": []
        }
      ]
    }
  ]
}"#;

fn vocab_digest() -> String {
    let defs = check_definitions(&[("def0", ATOMS_JSON.as_bytes())]).unwrap();
    defs.vocabularies()["AppEVocab"].digest.clone()
}

fn archmap_json(digest: &str) -> String {
    format!(
        r#"{{
  "format": "archsig.archmap/2",
  "semantics": "archsig/0.6.0",
  "vocabularies": [{{"namespace":"AppEVocab","version":"1","digest":"{digest}"}}],
  "sources": [{{"id":"s1","uri":"file://svc.rs","revision":"r1","digest":"sha256:0000000000000000000000000000000000000000000000000000000000000002"}}],
  "origins": [
    {{"id":"o_static","mode":"observed","method":"ast","kind":"static_analysis","locations":[{{"source":"s1","path":"src/svc.rs","span":[1,10]}}]}},
    {{"id":"o_rt","mode":"observed","method":"probe","kind":"runtime_observation","locations":[{{"source":"s1","path":"src/rt.rs","span":[1,10]}}]}}
  ],
  "snapshots": [{{
    "id": "snap1",
    "origin": "o_static",
    "subjects": [{{"id":"svc1","type":"AppEVocab.Service","origin":"o_static"}}],
    "atoms": [
      {{"id":"a_tier","subject":"svc1","field":"AppEVocab.Service.tier","value":"1","origin":"o_rt"}}
    ]
  }}]
}}"#
    )
}

fn try_check(law_body: &str) -> Result<CheckedInputs, String> {
    let d = vocab_digest();
    let law = format!(
        "law \"archsig.law/2\" semantics \"archsig/0.6.0\";\nreading RAppE {{\n  use vocabulary AppEVocab version \"1\" digest \"{d}\";\n{law_body}\n}}\n"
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

#[test]
fn round_trip_all_three_appendix_e_blocks_and_scope_flags() {
    let law = r#"
  shigure migration_plan FullPlan {
    domain Z;
    origin static_analysis "src/svc.rs";
    coord obs_tier observed AppEVocab.Service.tier;
    named_bridges {
      vertices [v0, v1, v2];
      edge e01 between v0, v1;
      edge e12 between v1, v2;
      max_width 1;
      bridge_budget 1;
      fixed_stages [[v0], [v1], [v2]];
    }
    state_graph {
      state s0 resource 1;
      state s1 resource 2;
      state s2 resource 1;
      edge step01 from s0 to s1 cost rat(3, 2) width 1;
      edge step12 from s1 to s2 cost 2 width 1;
      edge cyc from s1 to s1 cost 0 width 1;
      start s0;
      goal s2;
      max_width 1;
    }
    tree_groupoid {
      steps 1;
      var e1 domain [f, g];
      var a domain [idA, swapA];
      var b domain [idB];
      relation compat on [e1, a] tuples [[f, idA], [g, swapA]];
      cost_fn c1 on [e1] default 5 {
        entry [f] cost rat(1, 2);
        entry [g] cost rat(1, 2);
      }
      bag b0 vars [e1, a];
      bag b1 vars [e1, b];
      tree_edge b0 -- b1;
      groupoid {
        state_iso idA from A to A;
        state_iso swapA from A to A;
        state_iso idB from B to B;
        state_identity A = idA;
        state_identity B = idB;
        state_compose idA * idA = idA;
        state_compose idA * swapA = swapA;
        state_compose swapA * idA = swapA;
        state_compose swapA * swapA = idA;
        state_compose idB * idB = idB;
        step_vars [e1];
        conn_vars [];
        alpha_var a;
        beta_var b;
        step_mor idf from f to f src_iso idA dst_iso idB;
        step_mor idg from g to g src_iso idA dst_iso idB;
        step_mor flip_fg from f to g src_iso swapA dst_iso idB;
        step_mor flip_gf from g to f src_iso swapA dst_iso idB;
        step_identity f = idf;
        step_identity g = idg;
        step_compose idf * idf = idf;
        step_compose idf * flip_gf = flip_gf;
        step_compose flip_fg * idf = flip_fg;
        step_compose flip_gf * flip_fg = idf;
        step_compose idg * idg = idg;
        step_compose idg * flip_fg = flip_fg;
        step_compose flip_gf * idg = flip_gf;
        step_compose flip_fg * flip_gf = idg;
      }
    }
  }

  shigure migration_plan UnboundedCase {
    origin static_analysis "src/svc.rs";
    unbounded_paths;
  }

  shigure migration_plan InfiniteCase {
    origin static_analysis "src/svc.rs";
    infinite_candidates;
  }
"#;
    let inputs = try_check(law).expect("Appendix E law should check");
    let list = list_shigure_migration_plan_tasks(&inputs);
    assert_eq!(
        list,
        vec![
            "RAppE.FullPlan",
            "RAppE.InfiniteCase",
            "RAppE.UnboundedCase"
        ]
    );

    let t_full = ShigureConverter::for_task("RAppE.FullPlan")
        .with_snapshot("snap1")
        .convert_migration_plan(&inputs)
        .unwrap();
    let out_full = solve_migration_plan_task(&t_full);
    assert_eq!(out_full.verdict, Verdict::Established);
    let mp = out_full.migration_plan.unwrap();
    let nb = mp.named_bridges.unwrap();
    assert_eq!(nb.min_peak_bridges, Some(1));
    assert_eq!(nb.feasible_within_budget, Some(true));
    assert_eq!(nb.min_required_width, Some(1));
    assert_eq!(nb.fixed_stages_peak, Some(1));
    assert!(nb.reeval_verified);

    let sg = mp.state_graph.unwrap();
    assert!(sg.reachable);
    assert_eq!(sg.min_peak_resource, Some(2));
    assert_eq!(sg.min_total_cost.as_deref(), Some("7/2"));
    assert!(sg.optimal_word_graph.as_ref().unwrap().has_zero_cost_cycles);
    assert!(sg.reeval_verified);

    let tg = mp.tree_groupoid.unwrap();
    assert!(!tg.empty_family);
    assert_eq!(tg.min_total_cost.as_deref(), Some("1/2"));
    assert_eq!(tg.optimal_objects.len(), 2);
    let gr = tg.groupoid.unwrap();
    assert_eq!(gr.cost_invariance_verified, Some(true));
    assert!(gr.groupoid_verified);
    assert_eq!(gr.isomorphism_class_count, 1);
    assert_eq!(gr.morphism_count, 4);
    assert!(tg.reeval_verified);

    let t_unb = ShigureConverter::for_task("RAppE.UnboundedCase")
        .convert_migration_plan(&inputs)
        .unwrap();
    assert!(matches!(
        solve_migration_plan_task(&t_unb).verdict,
        Verdict::Undetermined(SilenceReason::UnboundedSearchOutOfScope { .. })
    ));

    let t_inf = ShigureConverter::for_task("RAppE.InfiniteCase")
        .convert_migration_plan(&inputs)
        .unwrap();
    assert!(matches!(
        solve_migration_plan_task(&t_inf).verdict,
        Verdict::Undetermined(SilenceReason::FiniteEnumerationOutOfScope { .. })
    ));
}

#[test]
fn migration_plan_unobserved_and_negative_validation_rejections() {
    let missing_obs = r#"
  shigure migration_plan MissingCap {
    domain Z;
    origin static_analysis "src/svc.rs";
    coord cap observed AppEVocab.Service.missing_cap;
    named_bridges {
      vertices [v0, v1];
      edge e0 between v0, v1;
      max_width 1;
    }
  }
"#;
    let inputs = try_check(missing_obs).unwrap();
    let task = ShigureConverter::for_task("MissingCap")
        .with_snapshot("snap1")
        .convert_migration_plan(&inputs)
        .unwrap();
    let out = solve_migration_plan_task(&task);
    assert!(matches!(
        out.verdict,
        Verdict::Undetermined(SilenceReason::UnobservedDependency { .. })
    ));

    // 結論注入禁止
    let forbidden_decl = r#"
  shigure migration_plan min_peak_bridges {
    origin static_analysis "o";
    unbounded_paths;
  }
"#;
    assert!(try_check(forbidden_decl).is_err());

    let forbidden_clause = r#"
  shigure migration_plan BadClause {
    origin static_analysis "o";
    optimal_groupoid;
  }
"#;
    assert!(try_check(forbidden_clause).is_err());

    // 幅 0
    let zero_w = r#"
  shigure migration_plan ZeroW {
    origin static_analysis "o";
    named_bridges {
      vertices [v0, v1];
      edge e between v0, v1;
      max_width 0;
    }
  }
"#;
    assert!(try_check(zero_w).is_err());

    // 負費用
    let neg_cost = r#"
  shigure migration_plan NegCost {
    origin static_analysis "o";
    state_graph {
      state s0 resource 0;
      state s1 resource 0;
      edge e from s0 to s1 cost -1 width 1;
      start s0;
      goal s1;
      max_width 1;
    }
  }
"#;
    assert!(try_check(neg_cost).is_err());

    // 不正頂点・自己ループ
    let bad_vertex = r#"
  shigure migration_plan BadVert {
    origin static_analysis "o";
    named_bridges {
      vertices [v0];
      edge e between v0, v_unknown;
      max_width 1;
    }
  }
"#;
    assert!(try_check(bad_vertex).is_err());

    let self_loop = r#"
  shigure migration_plan SelfLoop {
    origin static_analysis "o";
    named_bridges {
      vertices [v0];
      edge e between v0, v0;
      max_width 1;
    }
  }
"#;
    assert!(try_check(self_loop).is_err());

    // running-intersection 違反（変数 x を含む袋 b0, b2 の間の b1 が x を含まない）
    let ri_violation = r#"
  shigure migration_plan RiErr {
    origin static_analysis "o";
    tree_groupoid {
      steps 1;
      var x domain [a, b];
      var y domain [c];
      bag b0 vars [x];
      bag b1 vars [y];
      bag b2 vars [x];
      tree_edge b0 -- b1;
      tree_edge b1 -- b2;
    }
  }
"#;
    assert!(try_check(ri_violation).is_err());
}
