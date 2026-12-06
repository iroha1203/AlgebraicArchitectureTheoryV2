//! AAT 第16章 §16.12・付録 C §C.5–C.7 `integer_obstruction` 単体テスト。

use crate::ShigureLimits;
use crate::convert::{ShigureConverter, ToShigureIntObsTask};
use crate::ir::result::Verdict;
use crate::limits::with_active_limits;
use crate::solver::solve_integer_obstruction_task;
use archsig_common::control::Control;
use archsig_input::definition::check_definitions;
use archsig_input::input::{InputSources, check_inputs};

const DEFS_JSON: &str = r#"{
  "format": "archsig.atom-definition/1",
  "semantics": "archsig/0.6.0",
  "vocabularies": [{
    "semantics": "archsig/0.6.0",
    "namespace": "Ch16T",
    "version": "1",
    "dependencies": [],
    "declarations": [{
      "kind": "entity",
      "name": "Ch16T.Mod",
      "meaning": "Ch.16 unit test entity.",
      "parameters": [],
      "fields": [
        { "name": "u", "type": "Z", "meaning": "Observed integer cocycle." },
        { "name": "missing_u", "type": "Z", "meaning": "Unobserved integer cocycle." }
      ],
      "alignments": []
    }]
  }]
}"#;

fn run_law(law_src: &str) -> crate::ir::result::ShigureOutcome {
    let defs = check_definitions(&[("def", DEFS_JSON.as_bytes())]).unwrap();
    let digest = defs.vocabularies()["Ch16T"].digest.clone();
    let archmap = format!(
        r#"{{
  "format": "archsig.archmap/2",
  "semantics": "archsig/0.6.0",
  "vocabularies": [{{"namespace":"Ch16T","version":"1","digest":"{digest}"}}],
  "sources": [{{"id":"s1","uri":"file://mod.rs","revision":"r1","digest":"sha256:0000000000000000000000000000000000000000000000000000000000000016"}}],
  "origins": [{{"id":"o1","mode":"observed","method":"ast","kind":"static_analysis","locations":[{{"source":"s1","path":"src/mod.rs","span":[1,10]}}]}}],
  "snapshots": [{{
    "id": "snap1",
    "origin": "o1",
    "subjects": [{{"id":"m1","type":"Ch16T.Mod","origin":"o1"}}],
    "atoms": [
      {{"id":"a1","subject":"m1","field":"Ch16T.Mod.u","value":"1","origin":"o1"}}
    ]
  }}]
}}"#
    );
    let full_law = law_src.replace(
        "USE_VOCAB;",
        &format!("use vocabulary Ch16T version \"1\" digest \"{digest}\";"),
    );
    let inputs = check_inputs(
        InputSources::from_bytes(
            vec![DEFS_JSON.as_bytes().to_vec()],
            full_law.into_bytes(),
            archmap.as_bytes().to_vec(),
        ),
        &Control::unlimited(),
    )
    .expect("checked inputs");
    let task = ShigureConverter::default()
        .convert_integer_obstruction(&inputs)
        .expect("convert");
    solve_integer_obstruction_task(&task)
}

#[test]
fn ex_16_30_repair_unsolvable_mod_4_and_cone_non_reflection_witness() {
    let law = r#"law "archsig.law/2" semantics "archsig/0.6.0";
reading R {
  USE_VOCAB;
  shigure integer_obstruction Ex1630 {
    domain Z;
    origin static_analysis "src/mod.rs";
    complex S {
      dims [0, 1, 1];
      diff 1 = [[-2]];
    }
    target_complex T {
      dims [0, 1, 1];
      diff 1 = [[-2]];
    }
    repair_check {
      degree 2;
      cocycle [observed Ch16T.Mod.u];
    }
    zero_reflection {
      degree 2;
      map 1 = [[2]];
      map 2 = [[2]];
    }
  }
}
"#;
    let out = run_law(law);
    assert_eq!(out.verdict, Verdict::Refuted);
    let det = out.integer_obstruction.as_ref().unwrap();
    assert!(det.all_reeval_verified);
    let rc = det.repair_check.as_ref().unwrap();
    assert_eq!(rc.g_n, "4");
    assert_eq!(
        rc.rational_repair.as_ref().unwrap(),
        &vec!["-1/2".to_owned()]
    );
    assert_eq!(rc.harmonic_norm_sq, "0");
    assert_eq!(rc.prime_power_checks.len(), 1);
    assert_eq!(rc.prime_power_checks[0].prime, "2");
    assert_eq!(rc.prime_power_checks[0].exponent, 2);
    assert!(!rc.prime_power_checks[0].solvable);
    assert!(rc.prime_power_checks[0].residue_verified);
    assert!(rc.integer_repair.is_none());
    assert!(!rc.snf_solvable);
    assert!(rc.crt_agrees_with_snf);

    let zr = det.zero_reflection.as_ref().unwrap();
    assert!(!zr.zero_reflecting);
    let w = zr.non_reflection_witness.as_ref().unwrap();
    assert!(w.c_cocycle_verified);
    assert!(w.cone_relation_verified);
    assert!(w.not_coboundary_verified);
}

#[test]
fn crt_solvable_and_torsion_free_g_2_cases() {
    let law_crt = r#"law "archsig.law/2" semantics "archsig/0.6.0";
reading R {
  USE_VOCAB;
  shigure integer_obstruction CrtOk {
    domain Z;
    origin static_analysis "src/mod.rs";
    complex C {
      dims [2, 2];
      diff 0 = [[2, 0], [0, 3]];
    }
    repair_check {
      degree 1;
      cocycle [4, -9];
    }
  }
}
"#;
    let out = run_law(law_crt);
    assert_eq!(out.verdict, Verdict::Established);
    let rc = out
        .integer_obstruction
        .as_ref()
        .unwrap()
        .repair_check
        .as_ref()
        .unwrap();
    assert_eq!(rc.g_n, "36");
    assert_eq!(rc.prime_power_checks.len(), 2);
    assert_eq!(
        rc.integer_repair.as_ref().unwrap(),
        &vec!["2".to_owned(), "-3".to_owned()]
    );
    assert!(rc.crt_agrees_with_snf);

    // A = (1, 1)^T has g_1 = 2 yet torsion-free cokernel
    let law_tf = r#"law "archsig.law/2" semantics "archsig/0.6.0";
reading R {
  USE_VOCAB;
  shigure integer_obstruction TorsionFreeG2 {
    domain Z;
    origin static_analysis "src/mod.rs";
    complex C {
      dims [1, 2];
      diff 0 = [[1], [1]];
    }
    repair_check {
      degree 1;
      cocycle [3, 3];
    }
  }
}
"#;
    let out_tf = run_law(law_tf);
    assert_eq!(out_tf.verdict, Verdict::Established);
    let rc_tf = out_tf
        .integer_obstruction
        .as_ref()
        .unwrap()
        .repair_check
        .as_ref()
        .unwrap();
    assert_eq!(rc_tf.g_n, "2");
    assert_eq!(
        rc_tf.integer_repair.as_ref().unwrap(),
        &vec!["3".to_owned()]
    );
    assert!(rc_tf.crt_agrees_with_snf);
}

#[test]
fn ex_c8_two_term_and_oriented_triangle_plus_prop_c9() {
    let law_two = r#"law "archsig.law/2" semantics "archsig/0.6.0";
reading R {
  USE_VOCAB;
  shigure integer_obstruction TwoTermM5 {
    domain Z;
    origin static_analysis "src/mod.rs";
    complex C {
      dims [1, 1];
      diff 0 = [[5]];
    }
    period_bound {
      degree 1;
      cocycle [1];
    }
  }
}
"#;
    let out_two = run_law(law_two);
    assert_eq!(out_two.verdict, Verdict::Established);
    let pb2 = out_two
        .integer_obstruction
        .as_ref()
        .unwrap()
        .period_bound
        .as_ref()
        .unwrap();
    assert!(pb2.alternating_product_verified);
    assert_eq!(pb2.alternating_product_lhs, "25");
    assert_eq!(pb2.torsion_order, "5");
    assert_eq!(pb2.betti_number, 0);
    assert_eq!(pb2.harmonic_norm_sq.as_deref(), Some("0"));
    assert_eq!(
        pb2.degree_invariants[1].g_k_divisibility_verified,
        Some(true)
    );

    let law_tri = r#"law "archsig.law/2" semantics "archsig/0.6.0";
reading R {
  USE_VOCAB;
  shigure integer_obstruction OrientedTriangle {
    domain Z;
    origin static_analysis "src/mod.rs";
    complex C {
      dims [3, 3];
      diff 0 = [[-1, 1, 0], [0, -1, 1], [1, 0, -1]];
    }
    period_bound {
      degree 1;
      cocycle [1, 0, 0];
    }
  }
}
"#;
    let out_tri = run_law(law_tri);
    assert_eq!(out_tri.verdict, Verdict::Established);
    let pbt = out_tri
        .integer_obstruction
        .as_ref()
        .unwrap()
        .period_bound
        .as_ref()
        .unwrap();
    assert!(pbt.alternating_product_verified);
    assert_eq!(pbt.alternating_product_lhs, "9");
    assert_eq!(pbt.degree_invariants[0].eta_k, "9");
    assert_eq!(
        pbt.degree_invariants[0].harmonic_regulator_sq.as_deref(),
        Some("3")
    );
    assert_eq!(
        pbt.degree_invariants[1].harmonic_regulator_sq.as_deref(),
        Some("1/3")
    );
    assert_eq!(pbt.betti_number, 1);
    assert_eq!(pbt.period_lower_bound_sq.as_deref(), Some("1/3"));
    assert_eq!(pbt.harmonic_norm_sq.as_deref(), Some("1/3"));
    assert_eq!(pbt.lower_bound_satisfied, Some(true));
}

#[test]
fn fail_closed_on_missing_obs_non_z_and_dim_limit() {
    let law_missing = r#"law "archsig.law/2" semantics "archsig/0.6.0";
reading R {
  USE_VOCAB;
  shigure integer_obstruction MissingObs {
    domain Z;
    origin static_analysis "src/mod.rs";
    complex C {
      dims [1, 1];
      diff 0 = [[2]];
    }
    repair_check {
      degree 1;
      cocycle [observed Ch16T.Mod.missing_u];
    }
  }
}
"#;
    let out_missing = run_law(law_missing);
    assert!(matches!(out_missing.verdict, Verdict::Undetermined(_)));

    let law_q = r#"law "archsig.law/2" semantics "archsig/0.6.0";
reading R {
  USE_VOCAB;
  shigure integer_obstruction NonZ {
    domain Q;
    origin static_analysis "src/mod.rs";
    complex C {
      dims [1, 1];
      diff 0 = [[2]];
    }
    repair_check {
      degree 1;
      cocycle [1];
    }
  }
}
"#;
    let out_q = run_law(law_q);
    assert!(matches!(out_q.verdict, Verdict::Undetermined(_)));

    let law_dim = r#"law "archsig.law/2" semantics "archsig/0.6.0";
reading R {
  USE_VOCAB;
  shigure integer_obstruction DimTest {
    domain Z;
    origin static_analysis "src/mod.rs";
    complex C {
      dims [2, 2];
      diff 0 = [[2, 0], [0, 3]];
    }
    repair_check {
      degree 1;
      cocycle [4, -9];
    }
  }
}
"#;
    let defs = check_definitions(&[("def", DEFS_JSON.as_bytes())]).unwrap();
    let digest = defs.vocabularies()["Ch16T"].digest.clone();
    let archmap = format!(
        r#"{{
  "format": "archsig.archmap/2",
  "semantics": "archsig/0.6.0",
  "vocabularies": [{{"namespace":"Ch16T","version":"1","digest":"{digest}"}}],
  "sources": [{{"id":"s1","uri":"file://mod.rs","revision":"r1","digest":"sha256:0000000000000000000000000000000000000000000000000000000000000016"}}],
  "origins": [{{"id":"o1","mode":"observed","method":"ast","kind":"static_analysis","locations":[{{"source":"s1","path":"src/mod.rs","span":[1,10]}}]}}],
  "snapshots": [{{"id":"snap1","origin":"o1","subjects":[],"atoms":[]}}]
}}"#
    );
    let full_law = law_dim.replace(
        "USE_VOCAB;",
        &format!("use vocabulary Ch16T version \"1\" digest \"{digest}\";"),
    );
    let inputs = check_inputs(
        InputSources::from_bytes(
            vec![DEFS_JSON.as_bytes().to_vec()],
            full_law.into_bytes(),
            archmap.as_bytes().to_vec(),
        ),
        &Control::unlimited(),
    )
    .unwrap();
    let task = ShigureConverter::default()
        .convert_integer_obstruction(&inputs)
        .unwrap();
    let lim = ShigureLimits {
        max_int_obs_dim: 1,
        ..ShigureLimits::default()
    };
    let out_lim = with_active_limits(&lim, || solve_integer_obstruction_task(&task));
    assert!(matches!(out_lim.verdict, Verdict::Undetermined(_)));

    // max_prime_factor_steps limit exceedance
    let law_psteps = r#"law "archsig.law/2" semantics "archsig/0.6.0";
reading R {
  USE_VOCAB;
  shigure integer_obstruction PrimeStepsLim {
    domain Z;
    origin static_analysis "src/mod.rs";
    complex C {
      dims [1, 1];
      diff 0 = [[323]];
    }
    repair_check {
      degree 1;
      cocycle [1];
    }
  }
}
"#;
    let full_ps = law_psteps.replace(
        "USE_VOCAB;",
        &format!("use vocabulary Ch16T version \"1\" digest \"{digest}\";"),
    );
    let inp_ps = check_inputs(
        InputSources::from_bytes(
            vec![DEFS_JSON.as_bytes().to_vec()],
            full_ps.into_bytes(),
            archmap.into_bytes(),
        ),
        &Control::unlimited(),
    )
    .unwrap();
    let task_ps = ShigureConverter::default()
        .convert_integer_obstruction(&inp_ps)
        .unwrap();
    let lim_ps = ShigureLimits {
        max_prime_factor_steps: 2,
        ..ShigureLimits::default()
    };
    let out_ps = with_active_limits(&lim_ps, || solve_integer_obstruction_task(&task_ps));
    assert!(matches!(
        out_ps.verdict,
        Verdict::Undetermined(crate::ir::result::SilenceReason::ResourceLimitExceeded {
            ref limit_name,
            ..
        }) if limit_name == "max_prime_factor_steps"
    ));
}

#[test]
fn explicit_cycle_basis_nonzero_harmonic_and_degree_zero_edge_cases() {
    // 1. Valid explicit Z-basis [1, 1, 1] vs non-primitive [2, 2, 2] vs wrong count vs non-cycle
    let law_cb_ok = r#"law "archsig.law/2" semantics "archsig/0.6.0";
reading R {
  USE_VOCAB;
  shigure integer_obstruction CycleBasisOk {
    domain Z;
    origin static_analysis "src/mod.rs";
    complex Tri {
      dims [3, 3];
      diff 0 = [[-1, 1, 0], [0, -1, 1], [1, 0, -1]];
    }
    period_bound {
      degree 1;
      cocycle [1, 0, 0];
      cycle_basis [[1, 1, 1]];
    }
  }
}
"#;
    let out_cb_ok = run_law(law_cb_ok);
    assert_eq!(out_cb_ok.verdict, Verdict::Established);
    let pb_ok = out_cb_ok
        .integer_obstruction
        .as_ref()
        .unwrap()
        .period_bound
        .as_ref()
        .unwrap();
    assert_eq!(pb_ok.cycle_basis, vec![vec!["1", "1", "1"]]);
    assert_eq!(pb_ok.period_lower_bound_sq.as_deref(), Some("1/3"));

    let law_non_prim = law_cb_ok.replace("[[1, 1, 1]]", "[[2, 2, 2]]");
    let out_np = run_law(&law_non_prim);
    assert!(matches!(out_np.verdict, Verdict::Undetermined(_)));

    let law_wrong_cnt = law_cb_ok.replace("[[1, 1, 1]]", "[]");
    let out_wc = run_law(&law_wrong_cnt);
    assert!(matches!(out_wc.verdict, Verdict::Undetermined(_)));

    // 2. Nonzero harmonic projection h_1(z) != 0 in repair_check
    let law_harm = r#"law "archsig.law/2" semantics "archsig/0.6.0";
reading R {
  USE_VOCAB;
  shigure integer_obstruction NonzeroHarmonic {
    domain Z;
    origin static_analysis "src/mod.rs";
    complex C {
      dims [1, 2];
      diff 0 = [[1], [1]];
    }
    repair_check {
      degree 1;
      cocycle [1, 0];
    }
  }
}
"#;
    let out_h = run_law(law_harm);
    assert_eq!(out_h.verdict, Verdict::Refuted);
    let rc_h = out_h
        .integer_obstruction
        .as_ref()
        .unwrap()
        .repair_check
        .as_ref()
        .unwrap();
    assert_eq!(rc_h.harmonic_projection, vec!["1/2", "-1/2"]);
    assert_eq!(rc_h.harmonic_norm_sq, "1/2");
    assert!(rc_h.rational_repair.is_none());
    assert!(!rc_h.snf_solvable);
    assert!(rc_h.crt_agrees_with_snf);

    // 3. Degree 0 edge cases in repair_check and zero_reflection
    let law_deg0 = r#"law "archsig.law/2" semantics "archsig/0.6.0";
reading R {
  USE_VOCAB;
  shigure integer_obstruction DegZero {
    domain Z;
    origin static_analysis "src/mod.rs";
    complex C {
      dims [1, 1];
      diff 0 = [[0]];
    }
    target_complex D {
      dims [1, 1];
      diff 0 = [[0]];
    }
    repair_check {
      degree 0;
      cocycle [0];
    }
    zero_reflection {
      degree 0;
      map 0 = [[2]];
      map 1 = [[1]];
    }
  }
}
"#;
    let out_d0 = run_law(law_deg0);
    assert_eq!(out_d0.verdict, Verdict::Established);
    let det_d0 = out_d0.integer_obstruction.as_ref().unwrap();
    assert!(det_d0.all_reeval_verified);
    assert!(det_d0.zero_reflection.as_ref().unwrap().zero_reflecting);
}
