//! Stage B-4 `$tool-review` Rerun 5 指摘 5 件（F1–F5）の回帰テスト。

use archsig_common::control::Control;
use archsig_compiler::shigure_bridge::CompileCtx;
use archsig_compiler::{
    PlanObsMode, PlanObsRequest, TriageRequest, compile_and_run_plan_obs, compile_and_run_triage,
};
use archsig_ir::{BackendKind, NextAction, SourceFreshness, UnifiedIr, Verdict, WireJson};
use archsig_lang::check::check_bundle;
use archsig_lang::parser::{
    archmap::parse_archmap_file, law::parse_law_file, schema::parse_schema_file,
    workspace::parse_workspace_file,
};
use archsig_lang::span::SourceFile;
use std::collections::BTreeMap;

fn compile_inline(schema: &str, law: &str, map: &str) -> UnifiedIr {
    let ws = "workspace R5 {\n  root \".\";\n  schemas [\"a.atoms\"];\n  laws [\"a.law\"];\n  maps [\"a.archmap\"];\n}\n".to_owned();
    let f0 = SourceFile::new(0, "archsig.workspace".to_owned(), ws);
    let f1 = SourceFile::new(1, "a.atoms".to_owned(), schema.to_owned());
    let f2 = SourceFile::new(2, "a.law".to_owned(), law.to_owned());
    let f3 = SourceFile::new(3, "a.archmap".to_owned(), map.to_owned());
    let w = parse_workspace_file(&f0).unwrap();
    let s = parse_schema_file(&f1).unwrap();
    let l = parse_law_file(&f2).unwrap();
    let m = parse_archmap_file(&f3).unwrap();
    let bundle = check_bundle(vec![f0, f1, f2, f3], &w, &[s], &[l], &[m], None).unwrap();
    archsig_ir::lower_bundle(&bundle, None).unwrap()
}

fn chevalley_region_non_empty(chev: &WireJson, field: &str) -> bool {
    let obj = chev.as_obj("chevalley").unwrap();
    let reg = obj.get(field).unwrap().as_obj(field).unwrap();
    match reg.get("is_empty").unwrap() {
        WireJson::Bool(is_empty) => !*is_empty,
        other => panic!("expected bool for `{field}.is_empty`, got {other:?}"),
    }
}

#[test]
fn f1a_parametric_branch_and_scalar_change_produce_chevalley_4_region_classification() {
    let schema = r#"
schema F1aSch version 1 {
  entity Box "box" {
    x: Q "x";
    y: Q "y";
  }
}
"#;
    let law = r#"
law F1aLaw using F1aSch {
  invariant required target(b: Box) {
    b.x * b.y == 0/1
  }
  change tune(b: Box, k: Q) {
    allow b.y = k;
  }
}
"#;
    let map = r#"
archmap F1aMap using F1aSch {
  origin o1 observed via runtime_observation @ "f1a.rs:10";

  snapshot s1 by o1 {
    subject b1: Box { x = missing; y = 1/1; }
  }

  interpretation i1 on s1 {
    branch br1(p: Q) where p != 0/1 by o1 {
      b1.x = p;
    }
  }
}
"#;
    let ir = compile_inline(schema, law, map);
    let ctx = CompileCtx {
        ir: &ir,
        state_dir: None,
        control: &Control::unlimited(),
        no_cache: true,
        no_fsync: false,
        source_freshness: SourceFreshness::Fresh,
    };

    let (env, ev) = compile_and_run_plan_obs(
        &ctx,
        &PlanObsRequest {
            mode: PlanObsMode::Interpretation,
            interpretation: Some("i1".to_owned()),
            change: Some("F1aLaw.tune".to_owned()),
            ..PlanObsRequest::default()
        },
    )
    .unwrap();

    assert_eq!(env.verdict, Verdict::Established, "{env:?}");
    let ps = env.proof_scope.as_ref().expect("proof_scope must exist");
    assert!(ps.backends_used.contains(&BackendKind::Robustness));
    assert!(ps.backends_used.contains(&BackendKind::Chevalley));
    let chev = ev
        .certificates
        .get("chevalley")
        .expect("chevalley certificate must be emitted");
    assert!(
        chevalley_region_non_empty(chev, "robust_all_pass"),
        "{chev:?}"
    );
    assert!(chevalley_region_non_empty(chev, "all_fail"), "{chev:?}");
}

#[test]
fn f1b_parametric_branch_mixed_region_empty_fiber_and_adaptive_handling() {
    let schema = r#"
schema F1bSch version 1 {
  entity Box "box" {
    x: Q "x";
    y: Q "y";
  }
}
"#;
    let law = r#"
law F1bLaw using F1bSch {
  invariant required target(b: Box) {
    b.x * b.y == 0/1
  }
  change tune(b: Box, k: Q) {
    allow b.y = k;
  }
}
"#;
    let map = r#"
archmap F1bMap using F1bSch {
  origin o1 observed via runtime_observation @ "f1b.rs:10";

  snapshot s1 by o1 {
    subject b1: Box { x = missing; y = 1/1; }
  }

  interpretation i_mixed on s1 {
    branch br_all(p: Q) by o1 {
      b1.x = p;
    }
  }

  interpretation i_empty on s1 {
    branch br_bad(p: Q) where p == 0/1 and p == 1/1 by o1 {
      b1.x = p;
    }
  }
}
"#;
    let ir = compile_inline(schema, law, map);
    let ctx = CompileCtx {
        ir: &ir,
        state_dir: None,
        control: &Control::unlimited(),
        no_cache: true,
        no_fsync: false,
        source_freshness: SourceFreshness::Fresh,
    };

    let (e_mix, ev_mix) = compile_and_run_plan_obs(
        &ctx,
        &PlanObsRequest {
            mode: PlanObsMode::Interpretation,
            interpretation: Some("i_mixed".to_owned()),
            change: Some("F1bLaw.tune".to_owned()),
            ..PlanObsRequest::default()
        },
    )
    .unwrap();
    assert_eq!(e_mix.verdict, Verdict::Established, "{e_mix:?}");
    let chev = &ev_mix.certificates["chevalley"];
    assert!(
        chevalley_region_non_empty(chev, "robust_all_pass"),
        "{chev:?}"
    );
    assert!(chevalley_region_non_empty(chev, "mixed"), "{chev:?}");

    let (e_empty, _) = compile_and_run_plan_obs(
        &ctx,
        &PlanObsRequest {
            mode: PlanObsMode::Interpretation,
            interpretation: Some("i_empty".to_owned()),
            change: Some("F1bLaw.tune".to_owned()),
            ..PlanObsRequest::default()
        },
    )
    .unwrap();
    assert_eq!(e_empty.verdict, Verdict::Undetermined);
    assert_eq!(e_empty.exit_code, 2);
    assert!(
        e_empty
            .proof_scope
            .as_ref()
            .is_some_and(|ps| ps.vacuously_true_empty_fiber)
    );
    assert!(
        e_empty
            .findings
            .iter()
            .any(|f| f.code == "empty_interpretation_fiber")
    );

    let (e_ad, _) = compile_and_run_plan_obs(
        &ctx,
        &PlanObsRequest {
            mode: PlanObsMode::Interpretation,
            interpretation: Some("i_mixed".to_owned()),
            change: Some("F1bLaw.tune".to_owned()),
            adaptive: true,
            ..PlanObsRequest::default()
        },
    )
    .unwrap();
    assert_eq!(e_ad.verdict, Verdict::Undetermined);
    assert_eq!(e_ad.exit_code, 2);
    assert!(
        e_ad.findings
            .iter()
            .any(|f| f.code == "finite_enumeration_out_of_scope"),
        "{:?}",
        e_ad.findings
    );
}

#[test]
fn f2_from_trace_compare_trace_rejects_mismatched_coeff_ring() {
    let schema = r#"
schema F2Sch version 1 {
  entity CellQ "cq" {
    v: Q "v";
  }
  entity CellZ "cz" {
    v: Z "v";
  }
}
"#;
    let law = r#"
law F2Law using F2Sch {
  operation inc_q(c: CellQ) {
    c.v' = c.v + 1/1;
  }
  operation inc_z(c: CellZ) {
    c.v' = c.v + 1;
  }
}
"#;
    let map = r#"
archmap F2Map using F2Sch {
  origin o1 observed via runtime_observation @ "f2.rs:10";

  snapshot s0 by o1 {
    subject cq1: CellQ { v = 1/1; }
    subject cz1: CellZ { v = 1; }
  }

  trace tr_q on CellQ observing Q by o1 {
    [ ] => 1/1;
    [ inc_q ] => 2/1;
  }

  trace tr_z on CellZ observing Z by o1 {
    [ ] => 1;
    [ inc_z ] => 2;
  }
}
"#;
    let ir = compile_inline(schema, law, map);
    let ctx = CompileCtx {
        ir: &ir,
        state_dir: None,
        control: &Control::unlimited(),
        no_cache: true,
        no_fsync: false,
        source_freshness: SourceFreshness::Fresh,
    };

    let (env, _) = compile_and_run_plan_obs(
        &ctx,
        &PlanObsRequest {
            mode: PlanObsMode::FromTrace,
            trace: Some("tr_q".to_owned()),
            compare: Some("tr_z".to_owned()),
            max_state_dims: BTreeMap::from([("CellQ".to_owned(), 1), ("CellZ".to_owned(), 1)]),
            ..PlanObsRequest::default()
        },
    )
    .unwrap();
    assert_eq!(env.verdict, Verdict::Undetermined, "{env:?}");
    assert_eq!(env.exit_code, 2);
    assert!(
        env.findings
            .iter()
            .any(|f| f.code == "unsupported_coeff_ring"),
        "{:?}",
        env.findings
    );
}

#[test]
fn f3_interpretation_view_slot_never_splits_view_prefix_into_record_observation() {
    let schema = r#"
schema F3Sch version 1 {
  entity Pair "pr" {
    a: Z "a";
    b: Z "b";
  }
}
"#;
    let law = r#"
law F3Law using F3Sch {
  view sum_v(p: Pair): Z observe_cost 1 = p.a + p.b;
  expose raw_a(p: Pair) {
    reads p.a;
    observe_cost p.a = 10;
  }
  expose raw_b(p: Pair) {
    reads p.b;
    observe_cost p.b = 10;
  }
  invariant required check_sum(p: Pair) {
    p.a + p.b == 3
  }
}
"#;
    let map = r#"
archmap F3Map using F3Sch {
  origin o1 observed via runtime_observation @ "f3.rs:10";

  snapshot s1 by o1 {
    subject p1: Pair { a = missing; b = missing; }
  }

  interpretation i1 on s1 {
    branch br_ok by o1 {
      p1.a = 1;
      p1.b = 2;
    }
    branch br_bad by o1 {
      p1.a = 1;
      p1.b = 4;
    }
  }
}
"#;
    let ir = compile_inline(schema, law, map);
    let ctx = CompileCtx {
        ir: &ir,
        state_dir: None,
        control: &Control::unlimited(),
        no_cache: true,
        no_fsync: false,
        source_freshness: SourceFreshness::Fresh,
    };

    let (env, _) = compile_and_run_plan_obs(
        &ctx,
        &PlanObsRequest {
            mode: PlanObsMode::Interpretation,
            interpretation: Some("i1".to_owned()),
            ..PlanObsRequest::default()
        },
    )
    .unwrap();

    assert!(
        !env.next_actions.iter().any(|na| {
            matches!(na, NextAction::RecordObservation { subject, .. } if subject.starts_with("view:"))
        }),
        "must not emit bogus RecordObservation with view: prefix: {:?}",
        env.next_actions
    );
    assert!(
        env.next_actions.iter().any(|na| matches!(
            na,
            NextAction::RecordObservation { subject, field, .. }
                if subject == "p1" && (field == "a" || field == "b")
        )),
        "expected missing support field RecordObservation for cheaper view: {:?}",
        env.next_actions
    );
}

#[test]
fn f4_trace_bool_with_q_and_fp_succeeds() {
    let schema = r#"
schema F4Sch version 1 {
  entity StQ "sq" {
    q: Q "q";
    flag: Bool "flag";
  }
  entity StFp "sf" {
    v: Fp(5) "v";
    flag: Bool "flag";
  }
}
"#;
    let law = r#"
law F4Law using F4Sch {
  operation step_q(s: StQ) {
    s.q' = s.q;
  }
  operation step_fp(s: StFp) {
    s.v' = s.v;
  }
}
"#;
    let map = r#"
archmap F4Map using F4Sch {
  origin o1 observed via runtime_observation @ "f4.rs:10";

  snapshot s0 by o1 {
    subject sq1: StQ { q = 1/2; flag = true; }
    subject sf1: StFp { v = 2 mod 5; flag = false; }
  }

  trace tr_bq on StQ observing (Bool, Q) by o1 {
    [ ] => (true, 1/2);
    [ step_q ] => (true, 1/2);
  }

  trace tr_bfp on StFp observing (Bool, Fp(5)) by o1 {
    [ ] => (false, 2 mod 5);
    [ step_fp ] => (false, 2 mod 5);
  }
}
"#;
    let ir = compile_inline(schema, law, map);
    let ctx = CompileCtx {
        ir: &ir,
        state_dir: None,
        control: &Control::unlimited(),
        no_cache: true,
        no_fsync: false,
        source_freshness: SourceFreshness::Fresh,
    };

    let (e_q, _) = compile_and_run_plan_obs(
        &ctx,
        &PlanObsRequest {
            mode: PlanObsMode::FromTrace,
            trace: Some("tr_bq".to_owned()),
            max_state_dims: BTreeMap::from([("StQ".to_owned(), 1)]),
            ..PlanObsRequest::default()
        },
    )
    .unwrap();
    assert_eq!(e_q.verdict, Verdict::Established, "{e_q:?}");

    let (e_fp, _) = compile_and_run_plan_obs(
        &ctx,
        &PlanObsRequest {
            mode: PlanObsMode::FromTrace,
            trace: Some("tr_bfp".to_owned()),
            max_state_dims: BTreeMap::from([("StFp".to_owned(), 1)]),
            ..PlanObsRequest::default()
        },
    )
    .unwrap();
    assert_eq!(e_fp.verdict, Verdict::Established, "{e_fp:?}");
}

#[test]
fn f5_triage_fp_observe_cost_and_support_candidate_locations() {
    let schema = r#"
schema F5Sch version 1 {
  entity Node "nd" {
    a: Fp(5) "a";
    b: Fp(5) "b";
  }
}
"#;
    let law = r#"
law F5Law using F5Sch {
  expose obs(n: Node) {
    reads n.a, n.b;
    observe_cost n.a = 3/2;
    observe_cost n.b = 10;
  }
  invariant required balance(n: Node) {
    n.a == n.b
  }
}
"#;
    let map = r#"
archmap F5Map using F5Sch {
  origin obs_o observed via runtime_observation @ "f5_obs.rs:5-8";
  origin llm_cheap proposed via llm_candidate @ "f5_cheap.rs:12-15";
  origin llm_other proposed via llm_candidate @ "f5_other.rs:20-25";

  snapshot s1 by obs_o {
    subject n1: Node { a = missing; b = 2 mod 5; }
    candidate n1.a = 2 mod 5 by llm_cheap;
    candidate n1.a = 1 mod 5 by llm_other;
  }
}
"#;
    let ir = compile_inline(schema, law, map);
    let ctx = CompileCtx {
        ir: &ir,
        state_dir: None,
        control: &Control::unlimited(),
        no_cache: true,
        no_fsync: false,
        source_freshness: SourceFreshness::Fresh,
    };

    let (env, _ev) = compile_and_run_triage(
        &ctx,
        &TriageRequest {
            snapshot: Some("s1".to_owned()),
            ..TriageRequest::default()
        },
    )
    .unwrap();

    let min_sups: Vec<_> = env
        .candidates
        .iter()
        .filter(|c| c.kind == "minimal_support")
        .collect();
    assert!(!min_sups.is_empty(), "{env:?}");
    let first_sup = min_sups[0];
    assert_eq!(first_sup.cost.as_deref(), Some("3/2"), "{first_sup:?}");
    assert!(!first_sup.label.is_empty(), "{first_sup:?}");

    let item_findings: Vec<_> = env
        .findings
        .iter()
        .filter(|f| f.id.starts_with("triage.item."))
        .collect();
    assert!(!item_findings.is_empty(), "{:?}", env.findings);
    assert!(
        item_findings
            .iter()
            .any(|f| f.code == "support_candidate" && !f.locations.is_empty()),
        "expected support_candidate finding with locations: {:?}",
        item_findings
    );
    for f in &item_findings {
        assert!(
            !f.locations.is_empty(),
            "triage item `{}` ({}) should have non-empty provenance locations: {:?}",
            f.id,
            f.code,
            f
        );
    }
}
