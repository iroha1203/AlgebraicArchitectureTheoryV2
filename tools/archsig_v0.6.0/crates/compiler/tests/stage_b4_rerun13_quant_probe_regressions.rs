//! Stage B-4 Rerun 13 / PR #6892 Rerun 2・4・5 量化プローブ回帰テスト。

mod common;

use archsig_common::control::Control;
use archsig_compiler::shigure_bridge::CompileCtx;
use archsig_compiler::{
    DiffMode, DiffRequest, TriageRequest, compile_and_run_diff, compile_and_run_triage,
};
use archsig_ir::{SourceFreshness, Verdict};
use common::{compile_inline, cone_strs, mus_sets};

fn assert_has_3_source_mus(ev: &archsig_ir::EvidenceDoc, label: &str) {
    let sets = mus_sets(ev);
    let found = sets.iter().any(|items| {
        items.iter().any(|s| s.contains("o_parent"))
            && items.iter().any(|s| s.contains("o_child"))
            && items.iter().any(|s| s.contains("o2"))
    });
    assert!(
        found,
        "{label} missing 3-source MUS [o_parent, o_child, o2]: {sets:?}"
    );
}

#[test]
fn rerun13_r2_f1_fixed_cap_strong_kleene_absorption_diff_and_triage() {
    let schema = r#"
schema R13R2F1Sch version 1 {
  entity Parent "pa" {
    tag: Z "tag";
    mode: Z "mode";
    cap: Z "cap";
  }
  entity Child "ch" {
    parent: Ref<Parent> "parent";
    k: Z "k";
  }
}
"#;
    let law = r#"
law R13R2F1Law using R13R2F1Sch {
  invariant required guarded_quant(p: Parent)
    when p.mode == 1
  {
    forall c: Child . c.k <= p.cap
  }
  invariant required outer_if(p: Parent) {
    if p.mode == 0 then true else (forall c: Child . c.k <= p.cap)
  }
  invariant required outer_implies(p: Parent) {
    (p.mode == 1) implies (forall c: Child . c.k <= p.cap)
  }
  invariant required outer_and(p: Parent) {
    (p.mode == 1) and (forall c: Child . c.k <= p.cap)
  }
}
"#;
    // Fixed p1.cap = 10 and fixed ch2.k = 5; only p1.mode changes 0 -> 1.
    let map_diff = r#"
archmap R13R2F1DiffMap using R13R2F1Sch {
  origin o1 observed via runtime_observation @ "r2f1.rs:1";

  snapshot v1 by o1 {
    subject p1: Parent { mode = 0; cap = 10; }
    subject p2: Parent { mode = 0; cap = 1000; }
    subject p3: Parent { mode = 0; cap = 1000; }
    subject ch2: Child { parent = @v1/p2; k = 5; }
  }
  snapshot v2 by o1 {
    subject p1: Parent { mode = 1; cap = 10; }
    subject p2: Parent { mode = 0; cap = 1000; }
    subject p3: Parent { mode = 0; cap = 1000; }
    subject ch2: Child { parent = @v2/p2; k = 5; }
  }
  snapshot v_and1 by o1 {
    subject p1: Parent { mode = 0; cap = 10; }
    subject p2: Parent { mode = 1; cap = 1000; }
    subject p3: Parent { mode = 1; cap = 1000; }
    subject ch2: Child { parent = @v_and1/p2; k = 5; }
  }
  snapshot v_and2 by o1 {
    subject p1: Parent { mode = 1; cap = 10; }
    subject p2: Parent { mode = 1; cap = 1000; }
    subject p3: Parent { mode = 1; cap = 1000; }
    subject ch2: Child { parent = @v_and2/p2; k = 5; }
  }
}
"#;
    let ir_d = compile_inline(schema, law, map_diff);
    let ctx_d = CompileCtx {
        ir: &ir_d,
        state_dir: None,
        control: &Control::unlimited(),
        no_cache: true,
        source_freshness: SourceFreshness::Fresh,
    };
    for (target, base, tgt) in [
        ("R13R2F1Law.guarded_quant", "v1", "v2"),
        ("R13R2F1Law.outer_if", "v1", "v2"),
        ("R13R2F1Law.outer_implies", "v1", "v2"),
        ("R13R2F1Law.outer_and", "v_and1", "v_and2"),
    ] {
        let (env, ev) = compile_and_run_diff(
            &ctx_d,
            &DiffRequest {
                mode: DiffMode::Snapshots,
                base_snapshot: Some(base.to_owned()),
                target_snapshot: Some(tgt.to_owned()),
                targets: vec![target.to_owned()],
                ..DiffRequest::default()
            },
        )
        .unwrap();
        assert_eq!(env.verdict, Verdict::Established, "{target}: {env:?}");
        let cone = cone_strs(&ev);
        assert!(
            cone.contains(&"ch2.k".to_owned()) && cone.contains(&"p1.mode".to_owned()),
            "{target} missing ch2.k / p1.mode under fixed cap: {cone:?}"
        );
        if base == "v1" {
            assert!(
                !cone.contains(&"p3.cap".to_owned()),
                "{target} leaked p3.cap: {cone:?}"
            );
        }
    }

    // Triage MUS test for outer_and: (p.mode == 1) and (forall c: Child . c.k <= p.cap)
    let map_triage = r#"
archmap R13R2F1TriMap using R13R2F1Sch {
  origin o_parent observed via runtime_observation @ "r2f1.rs:10";
  origin o2 proposed via llm_candidate @ "r2f1.rs:11";
  origin o_child proposed via static_analysis @ "r2f1.rs:12";
  origin o4 proposed via human_adopted @ "r2f1.rs:13";
  origin o5 proposed via llm_candidate @ "r2f1.rs:14";
  origin o6 proposed via static_analysis @ "r2f1.rs:15";

  snapshot s1 by o_parent {
    subject p1: Parent { cap = 10; }
    subject p2: Parent { mode = 1; cap = 1000; }
    subject ch2: Child { parent = @s1/p2; }
    candidate p1.cap = 30 by o4;
    candidate p1.mode = 0 by o5;
    candidate p1.mode = 1 by o2;
    candidate ch2.k = 5 by o6;
    candidate ch2.k = 20 by o_child;
  }
}
"#;
    let ir_t = compile_inline(schema, law, map_triage);
    let ctx_t = CompileCtx {
        ir: &ir_t,
        state_dir: None,
        control: &Control::unlimited(),
        no_cache: true,
        source_freshness: SourceFreshness::Fresh,
    };
    let (e_and, ev_and) = compile_and_run_triage(
        &ctx_t,
        &TriageRequest {
            snapshot: Some("s1".to_owned()),
            targets: vec!["R13R2F1Law.outer_and".to_owned()],
            ..TriageRequest::default()
        },
    )
    .unwrap();
    assert_eq!(e_and.verdict, Verdict::Refuted, "{e_and:?}");
    let ms_and = ev_and.certificates["multisource"]
        .as_obj("multisource")
        .unwrap();
    let conflicts_and = ms_and
        .get("minimal_conflict_sets")
        .and_then(|v| v.as_arr("minimal_conflict_sets").ok())
        .unwrap();
    let has_parent_child_mus = conflicts_and.iter().any(|cset| {
        let items: Vec<&str> = cset
            .as_arr("set")
            .unwrap()
            .iter()
            .filter_map(|x| x.as_str("sid").ok())
            .collect();
        items.iter().any(|s| s.contains("o_parent")) && items.iter().any(|s| s.contains("o_child"))
    });
    assert!(
        has_parent_child_mus,
        "outer_and missing [o_parent, o_child] MUS: {ms_and:?}"
    );
}

#[test]
fn rerun13_r2_f2_outer_eq_inner_nonquant_implies_and_varying_tag_selector() {
    let schema = r#"
schema R13R2F2Sch version 1 {
  entity Parent "pa" {
    mode: Z "mode";
    tag: Z "tag";
    cap: Z "cap";
  }
  entity Child "ch" {
    parent: Ref<Parent> "parent";
    k: Z "k";
  }
}
"#;
    let law = r#"
law R13R2F2Law using R13R2F2Sch {
  invariant required outer_eq(p: Parent) {
    (p.mode == 1) == (forall c: Child . c.k <= p.cap)
  }
  invariant required inner_implies(p: Parent) {
    forall c: Child . (p.mode == 1) implies (c.k <= p.cap)
  }
  invariant required tag_scoped(p: Parent) {
    forall c: Child . (c.parent.tag == p.tag) implies (c.k <= p.cap)
  }
}
"#;
    let map = r#"
archmap R13R2F2Map using R13R2F2Sch {
  origin o_parent observed via runtime_observation @ "r2f2.rs:1";
  origin o2 proposed via llm_candidate @ "r2f2.rs:2";
  origin o_child proposed via static_analysis @ "r2f2.rs:3";
  origin o4 proposed via human_adopted @ "r2f2.rs:4";
  origin o5 proposed via llm_candidate @ "r2f2.rs:5";
  origin o6 proposed via static_analysis @ "r2f2.rs:6";

  // 1. outer_eq diff: false == false -> true == true (ch2.k = 20 unchanged; p2.cap = 10 so false == false)
  snapshot v_eq1 by o_parent {
    subject p1: Parent { mode = 0; tag = 1; cap = 10; }
    subject p2: Parent { mode = 0; tag = 2; cap = 10; }
    subject ch2: Child { parent = @v_eq1/p2; k = 20; }
  }
  snapshot v_eq2 by o_parent {
    subject p1: Parent { mode = 1; tag = 1; cap = 20; }
    subject p2: Parent { mode = 0; tag = 2; cap = 10; }
    subject ch2: Child { parent = @v_eq2/p2; k = 20; }
  }

  // 2. inner_implies diff: fixed cap = 10, fixed ch2.k = 5, mode: 0 -> 1
  snapshot v_imp1 by o_parent {
    subject p1: Parent { mode = 0; tag = 1; cap = 10; }
    subject p2: Parent { mode = 0; tag = 2; cap = 1000; }
    subject ch2: Child { parent = @v_imp1/p2; k = 5; }
  }
  snapshot v_imp2 by o_parent {
    subject p1: Parent { mode = 1; tag = 1; cap = 10; }
    subject p2: Parent { mode = 0; tag = 2; cap = 1000; }
    subject ch2: Child { parent = @v_imp2/p2; k = 5; }
  }

  // 3. tag_scoped diff with varying p1.tag: 1 -> 2 matching p2.tag = 2
  snapshot v_tag1 by o_parent {
    subject p1: Parent { mode = 0; tag = 1; cap = 10; }
    subject p2: Parent { mode = 0; tag = 2; cap = 1000; }
    subject ch2: Child { parent = @v_tag1/p2; k = 5; }
  }
  snapshot v_tag2 by o_parent {
    subject p1: Parent { mode = 0; tag = 2; cap = 10; }
    subject p2: Parent { mode = 0; tag = 2; cap = 1000; }
    subject ch2: Child { parent = @v_tag2/p2; k = 5; }
  }

  // 4. triage MUS for outer_eq and inner_implies
  snapshot s_tri by o_parent {
    subject p1: Parent { tag = 1; cap = 10; }
    subject p2: Parent { mode = 1; tag = 2; cap = 1000; }
    subject ch2: Child { parent = @s_tri/p2; }
    candidate p1.cap = 30 by o4;
    candidate p1.mode = 0 by o5;
    candidate p1.mode = 1 by o2;
    candidate ch2.k = 5 by o6;
    candidate ch2.k = 20 by o_child;
  }
}
"#;
    let ir = compile_inline(schema, law, map);
    let ctx = CompileCtx {
        ir: &ir,
        state_dir: None,
        control: &Control::unlimited(),
        no_cache: true,
        source_freshness: SourceFreshness::Fresh,
    };

    let (d_eq, ev_eq) = compile_and_run_diff(
        &ctx,
        &DiffRequest {
            mode: DiffMode::Snapshots,
            base_snapshot: Some("v_eq1".to_owned()),
            target_snapshot: Some("v_eq2".to_owned()),
            targets: vec!["R13R2F2Law.outer_eq".to_owned()],
            ..DiffRequest::default()
        },
    )
    .unwrap();
    assert_eq!(d_eq.verdict, Verdict::Established, "{d_eq:?}");
    let c_eq = cone_strs(&ev_eq);
    assert!(
        c_eq.contains(&"ch2.k".to_owned()),
        "outer_eq missing ch2.k: {c_eq:?}"
    );

    let (d_imp, ev_imp) = compile_and_run_diff(
        &ctx,
        &DiffRequest {
            mode: DiffMode::Snapshots,
            base_snapshot: Some("v_imp1".to_owned()),
            target_snapshot: Some("v_imp2".to_owned()),
            targets: vec!["R13R2F2Law.inner_implies".to_owned()],
            ..DiffRequest::default()
        },
    )
    .unwrap();
    assert_eq!(d_imp.verdict, Verdict::Established, "{d_imp:?}");
    let c_imp = cone_strs(&ev_imp);
    assert!(
        c_imp.contains(&"ch2.k".to_owned()),
        "inner_implies missing ch2.k: {c_imp:?}"
    );

    let (d_tag, ev_tag) = compile_and_run_diff(
        &ctx,
        &DiffRequest {
            mode: DiffMode::Snapshots,
            base_snapshot: Some("v_tag1".to_owned()),
            target_snapshot: Some("v_tag2".to_owned()),
            targets: vec!["R13R2F2Law.tag_scoped".to_owned()],
            ..DiffRequest::default()
        },
    )
    .unwrap();
    assert_eq!(d_tag.verdict, Verdict::Established, "{d_tag:?}");
    let c_tag = cone_strs(&ev_tag);
    assert!(
        c_tag.contains(&"ch2.k".to_owned()) && c_tag.contains(&"p2.tag".to_owned()),
        "varying tag selector missing ch2.k / p2.tag: {c_tag:?}"
    );

    for target in ["R13R2F2Law.outer_eq", "R13R2F2Law.inner_implies"] {
        let (env, ev) = compile_and_run_triage(
            &ctx,
            &TriageRequest {
                snapshot: Some("s_tri".to_owned()),
                targets: vec![target.to_owned()],
                ..TriageRequest::default()
            },
        )
        .unwrap();
        assert_eq!(env.verdict, Verdict::Refuted, "{target}: {env:?}");
        assert_has_3_source_mus(&ev, target);
    }
}

#[test]
fn rerun13_r2_f3_option_ref_quant_domain_soundness() {
    let schema = r#"
schema R13R2F3Sch version 1 {
  entity Parent "pa" {
    cap: Z "cap";
  }
  entity Child "ch" {
    parent: Ref<Parent> "parent";
    k: Z "k";
  }
}
"#;
    let law = r#"
law R13R2F3Law using R13R2F3Sch {
  invariant required opt_quant(p: Parent) {
    forall mc: Option<Ref<Child>> . match mc {
      none => true;
      some(c) => c.k <= p.cap;
    }
  }
}
"#;
    let map = r#"
archmap R13R2F3Map using R13R2F3Sch {
  origin o1 observed via runtime_observation @ "r2f3.rs:1";
  origin o2 proposed via llm_candidate @ "r2f3.rs:2";

  snapshot s_tri by o1 {
    subject p1: Parent { cap = 10; }
    subject p2: Parent { cap = 2000; }
    subject ch2: Child { parent = @s_tri/p2; }
    candidate ch2.k = 999 by o2;
  }

  snapshot v1 by o1 {
    subject p1: Parent { cap = 10; }
    subject p2: Parent { cap = 2000; }
    subject ch2: Child { parent = @v1/p2; k = 5; }
  }
  snapshot v2 by o1 {
    subject p1: Parent { cap = 11; }
    subject p2: Parent { cap = 2000; }
    subject ch2: Child { parent = @v2/p2; k = 5; }
  }
}
"#;
    let ir = compile_inline(schema, law, map);
    let ctx = CompileCtx {
        ir: &ir,
        state_dir: None,
        control: &Control::unlimited(),
        no_cache: true,
        source_freshness: SourceFreshness::Fresh,
    };

    let (e_tri, _) = compile_and_run_triage(
        &ctx,
        &TriageRequest {
            snapshot: Some("s_tri".to_owned()),
            targets: vec!["R13R2F3Law.opt_quant".to_owned()],
            ..TriageRequest::default()
        },
    )
    .unwrap();
    assert_eq!(e_tri.verdict, Verdict::Refuted, "{e_tri:?}");

    let (d_ok, ev_d) = compile_and_run_diff(
        &ctx,
        &DiffRequest {
            mode: DiffMode::Snapshots,
            base_snapshot: Some("v1".to_owned()),
            target_snapshot: Some("v2".to_owned()),
            targets: vec!["R13R2F3Law.opt_quant".to_owned()],
            ..DiffRequest::default()
        },
    )
    .unwrap();
    assert_eq!(d_ok.verdict, Verdict::Established, "{d_ok:?}");
    let cone = cone_strs(&ev_d);
    assert!(
        cone.contains(&"ch2.k".to_owned()),
        "Option<Ref<Child>> quant diff missing ch2.k: {cone:?}"
    );
}

#[test]
fn rerun13_r2_f4_nonscalar_data_guard_change_diff() {
    let schema = r#"
schema R13R2F4Sch version 1 {
  data Gate "g" {
    Off "off";
    On "on";
  }
  entity Parent "pa" {
    gate: Gate "gate";
    cap: Z "cap";
  }
  entity Child "ch" {
    parent: Ref<Parent> "parent";
    k: Z "k";
  }
}
"#;
    let law = r#"
law R13R2F4Law using R13R2F4Sch {
  invariant required gated(p: Parent) {
    match p.gate {
      Off => true;
      On => forall c: Child . c.k <= p.cap;
    }
  }
}
"#;
    let map = r#"
archmap R13R2F4Map using R13R2F4Sch {
  origin o1 observed via runtime_observation @ "r2f4.rs:1";

  snapshot v1 by o1 {
    subject p1: Parent { gate = Off; cap = 10; }
    subject p2: Parent { gate = Off; cap = 1000; }
    subject p3: Parent { gate = Off; cap = 1000; }
    subject ch2: Child { parent = @v1/p2; k = 5; }
  }
  snapshot v2 by o1 {
    subject p1: Parent { gate = On; cap = 11; }
    subject p2: Parent { gate = Off; cap = 1000; }
    subject p3: Parent { gate = Off; cap = 1000; }
    subject ch2: Child { parent = @v2/p2; k = 5; }
  }
}
"#;
    let ir = compile_inline(schema, law, map);
    let ctx = CompileCtx {
        ir: &ir,
        state_dir: None,
        control: &Control::unlimited(),
        no_cache: true,
        source_freshness: SourceFreshness::Fresh,
    };

    let (d_env, ev_d) = compile_and_run_diff(
        &ctx,
        &DiffRequest {
            mode: DiffMode::Snapshots,
            base_snapshot: Some("v1".to_owned()),
            target_snapshot: Some("v2".to_owned()),
            targets: vec!["R13R2F4Law.gated".to_owned()],
            ..DiffRequest::default()
        },
    )
    .unwrap();
    assert_eq!(d_env.verdict, Verdict::Established, "{d_env:?}");
    let cone = cone_strs(&ev_d);
    assert!(
        cone.contains(&"ch2.k".to_owned()) && cone.contains(&"p1.cap".to_owned()),
        "non-scalar Data guard diff missing ch2.k / p1.cap: {cone:?}"
    );
    assert!(
        !cone.contains(&"p3.cap".to_owned()),
        "unrelated p3.cap leaked into cone: {cone:?}"
    );
}

#[test]
fn r4_f1_and_r5_f1c_mixed_quant_match_comp_col_and_binary_guard() {
    let schema = r#"
schema R4F1Sch version 1 {
  entity Parent "pa" {
    mode: Z "mode";
    tag: Z "tag";
    cap: Z "cap";
  }
  entity Child "ch" {
    parent: Ref<Parent> "parent";
    tag: Z "tag";
    k: Z "k";
  }
}
"#;
    let law = r#"
law R4F1Law using R4F1Sch {
  invariant required ok_match(p: Parent) {
    forall c: Child .
      match (p.mode, c.parent.tag) {
        (0, _) => true;
        (1, 2) => c.k <= p.cap;
        (_, _) => true;
      }
  }
  invariant required ok_col(p: Parent) {
    forall c: Child .
      forall x in [p.mode, c.parent.tag] . (x == 1) implies (c.k <= p.cap)
  }
  invariant required ok_mixed_bin(p: Parent) {
    forall c: Child . (c.tag == p.mode) implies (p.cap >= 10)
  }
}
"#;
    let map_triage = r#"
archmap R4F1TriMap using R4F1Sch {
  origin o_base observed via runtime_observation @ "r4_f1.rs:1";
  origin o_ch observed via static_analysis @ "r4_f1.rs:2";
  origin o_bad_mode proposed via llm_candidate @ "r4_f1.rs:3";
  origin o_ch_alt proposed via llm_candidate @ "r4_f1.rs:4";

  snapshot s1 by o_base {
    subject p1: Parent { mode = 0; tag = 1; cap = 10; }
    subject p2: Parent { mode = 0; tag = 2; cap = 1000; }
    subject ch2: Child by o_ch { parent = @s1/p2; tag = 0; k = 20; }
    candidate p1.mode = 1 by o_bad_mode;
    candidate ch2.k = 5 by o_ch_alt;
  }
}
"#;
    let ir_t = compile_inline(schema, law, map_triage);
    let ctx_t = CompileCtx {
        ir: &ir_t,
        state_dir: None,
        control: &Control::unlimited(),
        no_cache: true,
        source_freshness: SourceFreshness::Fresh,
    };
    let (env_t, ev_t) = compile_and_run_triage(
        &ctx_t,
        &TriageRequest {
            snapshot: Some("s1".to_owned()),
            targets: vec!["R4F1Law.ok_match".to_owned()],
            ..TriageRequest::default()
        },
    )
    .unwrap();
    assert_eq!(env_t.verdict, Verdict::Refuted, "{env_t:?}");
    let sets = mus_sets(&ev_t);
    assert!(
        !sets
            .iter()
            .any(|s| s.len() == 1 && s.iter().any(|x| x.contains("o_bad_mode"))),
        "false single-source [o_bad_mode] MUS: {sets:?}"
    );
    assert!(
        sets.iter().any(|s| {
            s.iter().any(|x| x.contains("o_bad_mode")) && s.iter().any(|x| x.contains("o_ch"))
        }),
        "expected [o_bad_mode, o_ch] MUS: {sets:?}"
    );

    let map_diff = r#"
archmap R4F1DiffMap using R4F1Sch {
  origin o1 observed via runtime_observation @ "r4_f1.rs:10";

  snapshot v1 by o1 {
    subject p1: Parent { mode = 0; tag = 1; cap = 5; }
    subject p2: Parent { mode = 0; tag = 2; cap = 1000; }
    subject ch2: Child { parent = @v1/p2; tag = 1; k = 5; }
  }
  snapshot v2 by o1 {
    subject p1: Parent { mode = 1; tag = 1; cap = 10; }
    subject p2: Parent { mode = 0; tag = 2; cap = 1000; }
    subject ch2: Child { parent = @v2/p2; tag = 1; k = 5; }
  }
}
"#;
    let ir_d = compile_inline(schema, law, map_diff);
    let ctx_d = CompileCtx {
        ir: &ir_d,
        state_dir: None,
        control: &Control::unlimited(),
        no_cache: true,
        source_freshness: SourceFreshness::Fresh,
    };
    for (target, expected_child_coord) in [
        ("R4F1Law.ok_match", "ch2.k"),
        ("R4F1Law.ok_col", "ch2.k"),
        ("R4F1Law.ok_mixed_bin", "ch2.tag"),
    ] {
        let (env_d, ev_d) = compile_and_run_diff(
            &ctx_d,
            &DiffRequest {
                mode: DiffMode::Snapshots,
                base_snapshot: Some("v1".to_owned()),
                target_snapshot: Some("v2".to_owned()),
                targets: vec![target.to_owned()],
                ..DiffRequest::default()
            },
        )
        .unwrap();
        assert_eq!(env_d.verdict, Verdict::Established, "{target}: {env_d:?}");
        let cone = cone_strs(&ev_d);
        assert!(
            cone.iter().any(|s| s == expected_child_coord) && cone.iter().any(|s| s == "p1.mode"),
            "{target} expected {expected_child_coord} and p1.mode in cone: {cone:?}"
        );
    }
}

#[test]
fn r4_f2_and_r5_f1ab_comp_view_and_nested_col_quant_isolation() {
    // R4 F-1b (ListComp filter p.mode == 1)
    let schema_comp = r#"
schema R5CompSch version 1 {
  entity Parent "pa" { mode: Z "mode"; tag: Z "tag"; cap: Z "cap"; }
  arrow Sub owned by owner: Parent "sub" { from: Parent; to: Parent; tag: Z "tag"; w: Z "w"; }
  entity Child "ch" { parent: Ref<Parent> "parent"; tag: Z "tag"; k: Z "k"; }
}
"#;
    let law_comp = r#"
law R5CompLaw using R5CompSch {
  view is_eligible(c: Child): Bool = let t = c.tag in t == 1;
  invariant required comp_mode(p: Parent) {
    forall c: Child . sum([s.w | s in owned<Sub>(c.parent) where p.mode == 1]) <= p.cap
  }
  invariant required comp_tag(p: Parent) {
    forall c: Child . sum([s.w | s in owned<Sub>(c.parent) where s.tag == p.tag]) <= p.cap
  }
  invariant required view_if_isol(p: Parent) {
    forall c: Child . if (c.parent.tag == p.tag) and is_eligible(c) then c.k <= p.cap else true
  }
  invariant required nested_col(p: Parent) {
    forall c: Child . forall s in owned<Sub>(c.parent) . (s.tag == p.tag) implies (s.w <= p.cap)
  }
}
"#;
    let mut v1_lines = Vec::new();
    let mut v2_lines = Vec::new();
    for i in 1..=12 {
        let cap_after = if i == 1 { 12 } else { 10 };
        let w_after = if i == 1 || i >= 3 { 5 } else { 3 };
        let ctag_before = if i == 1 { 0 } else { 2 };
        let ctag_after = if i == 1 { 1 } else { 2 };
        let ck_val = if i == 1 {
            11
        } else if i == 2 {
            4
        } else {
            3
        };
        v1_lines.push(format!(
            "    subject p{i}: Parent {{ mode = 0; tag = {i}; cap = 10; }}"
        ));
        v1_lines.push(format!(
            "    subject s{i}: Sub owned by p{i} {{ from = @v1/p{i}; to = @v1/p{i}; tag = {i}; w = 3; }}"
        ));
        v1_lines.push(format!(
            "    subject ch{i}: Child {{ parent = @v1/p{i}; tag = {ctag_before}; k = {ck_val}; }}"
        ));
        v2_lines.push(format!(
            "    subject p{i}: Parent {{ mode = {}; tag = {i}; cap = {cap_after}; }}",
            if i == 1 { 1 } else { 0 }
        ));
        v2_lines.push(format!(
            "    subject s{i}: Sub owned by p{i} {{ from = @v2/p{i}; to = @v2/p{i}; tag = {i}; w = {w_after}; }}"
        ));
        v2_lines.push(format!(
            "    subject ch{i}: Child {{ parent = @v2/p{i}; tag = {ctag_after}; k = {}; }}",
            if i == 1 {
                11
            } else if i == 2 {
                4
            } else {
                3
            }
        ));
    }
    let map = format!(
        "archmap R5CompMap using R5CompSch {{\n  origin o1 observed via runtime_observation @ \"r5c.rs:1\";\n  snapshot v1 by o1 {{\n{}\n  }}\n  snapshot v2 by o1 {{\n{}\n  }}\n}}\n",
        v1_lines.join("\n"),
        v2_lines.join("\n")
    );
    // comp_mode: p1.mode: 0 -> 1 is an unguarded global branch, so on a 2-pair map it must pull s2.w
    let map_cm = r#"
archmap R5CompModeMap using R5CompSch {
  origin o1 observed via runtime_observation @ "r5cm.rs:1";
  snapshot v1 by o1 {
    subject p1: Parent { mode = 0; tag = 1; cap = 10; }
    subject p2: Parent { mode = 0; tag = 2; cap = 1000; }
    subject s2: Sub owned by p2 { from = @v1/p2; to = @v1/p2; tag = 2; w = 4; }
    subject ch2: Child { parent = @v1/p2; tag = 2; k = 3; }
  }
  snapshot v2 by o1 {
    subject p1: Parent { mode = 1; tag = 1; cap = 10; }
    subject p2: Parent { mode = 0; tag = 2; cap = 1000; }
    subject s2: Sub owned by p2 { from = @v2/p2; to = @v2/p2; tag = 2; w = 4; }
    subject ch2: Child { parent = @v2/p2; tag = 2; k = 3; }
  }
}
"#;
    let ir_cm = compile_inline(schema_comp, law_comp, map_cm);
    let ctx_cm = CompileCtx {
        ir: &ir_cm,
        state_dir: None,
        control: &Control::unlimited(),
        no_cache: true,
        source_freshness: SourceFreshness::Fresh,
    };
    let (e_cm, ev_cm) = compile_and_run_diff(
        &ctx_cm,
        &DiffRequest {
            mode: DiffMode::Snapshots,
            base_snapshot: Some("v1".to_owned()),
            target_snapshot: Some("v2".to_owned()),
            targets: vec!["R5CompLaw.comp_mode".to_owned()],
            ..DiffRequest::default()
        },
    )
    .unwrap();
    assert_eq!(e_cm.verdict, Verdict::Established, "{e_cm:?}");
    let cone_cm = cone_strs(&ev_cm);
    assert!(
        cone_cm.iter().any(|s| s == "s2.w") && cone_cm.iter().any(|s| s == "p1.mode"),
        "comp_mode expected s2.w and p1.mode: {cone_cm:?}"
    );

    let mut ir = compile_inline(schema_comp, law_comp, &map);
    ir.limits.max_enum_points = 64;
    let ctx = CompileCtx {
        ir: &ir,
        state_dir: None,
        control: &Control::unlimited(),
        no_cache: true,
        source_freshness: SourceFreshness::Fresh,
    };

    // comp_tag / view_if_isol / nested_col: all must finish under max_enum_points=64, include positive subtree witnesses, and isolate unrelated subtrees
    for (target, expected, unexpected) in [
        (
            "R5CompLaw.comp_tag",
            &["p1.cap", "s1.w"][..],
            &["p2.cap", "s2.w"][..],
        ),
        (
            "R5CompLaw.nested_col",
            &["p1.cap", "s1.w"][..],
            &["p2.cap", "s2.w"][..],
        ),
        (
            "R5CompLaw.view_if_isol",
            &["p1.cap", "ch1.tag"][..],
            &["p3.cap", "ch3.k"][..],
        ),
    ] {
        let (env, ev) = compile_and_run_diff(
            &ctx,
            &DiffRequest {
                mode: DiffMode::Snapshots,
                base_snapshot: Some("v1".to_owned()),
                target_snapshot: Some("v2".to_owned()),
                targets: vec![target.to_owned()],
                ..DiffRequest::default()
            },
        )
        .unwrap();
        assert_eq!(env.verdict, Verdict::Established, "{target}: {env:?}");
        let cone = cone_strs(&ev);
        for e in expected {
            assert!(
                cone.iter().any(|s| s == e),
                "{target} missing expected `{e}`: {cone:?}"
            );
        }
        for u in unexpected {
            assert!(
                !cone.iter().any(|s| s == u),
                "{target} leaked `{u}` across subtrees: {cone:?}"
            );
        }
    }
}

#[test]
fn r6_f1_f2_let_mixed_guard_and_recursive_mixed_view_args() {
    let schema = r#"
schema R6MixedSch version 1 {
  data Depth "depth" {
    Zero "z";
    Succ(Depth) "s";
  }
  entity Parent "pa" {
    tag: Z "tag";
    mode: Z "mode";
    cap1: Z "cap1";
    cap2: Z "cap2";
    unused: Z "unused";
  }
  entity Child "ch" {
    parent: Ref<Parent> "parent";
    flag: Bool "flag";
    k: Z "k";
  }
}
"#;
    let law = r#"
law R6MixedLaw using R6MixedSch {
  view is_eligible_x(c: Child, unused: Z): Bool = c.flag;
  view check_cond(cond: Bool, c: Child, cap: Z): Bool =
    match cond {
      false => true;
      true => c.k <= cap;
    };
  view rec_mix(d: Depth, m1: Z, m2: Z, c: Child): Bool =
    match d {
      Zero => c.k <= m1;
      Succ(sub) => rec_mix(sub, m2, 0, c);
    };
  invariant required let_mixed_match(p: Parent) {
    forall c: Child .
      let cond = (if c.flag then (p.mode == 1) else false) in
      match cond {
        false => true;
        true => c.k <= p.cap1;
      }
  }
  invariant required view_arg_mixed_match(p: Parent) {
    forall c: Child . check_cond(if c.flag then (p.mode == 1) else false, c, p.cap1)
  }
  invariant required unused_view_arg(p: Parent) {
    forall c: Child .
      if (c.parent.tag == p.tag) and is_eligible_x(c, p.unused) then c.k <= 20 else true
  }
  invariant required rec_mix_guard(p: Parent) {
    forall c: Child .
      if rec_mix(Succ(Zero), p.cap1, p.cap2, c) then c.k <= p.cap1 else true
  }
}
"#;
    let mut v1_small = Vec::new();
    let mut v2_small = Vec::new();
    for i in 1..=3 {
        let mode_after = if i == 2 { 1 } else { 0 };
        let cap1_after = if i == 2 { 20 } else { 5 };
        let cap2_after = if i == 2 { 20 } else { 10 };
        let k_val = if i == 2 { 15 } else { 4 };
        v1_small.push(format!(
            "    subject p{i}: Parent {{ tag = {i}; mode = 0; cap1 = 5; cap2 = 10; unused = 0; }}"
        ));
        v1_small.push(format!(
            "    subject ch{i}: Child {{ parent = @v1/p{i}; flag = true; k = {k_val}; }}"
        ));
        v2_small.push(format!(
            "    subject p{i}: Parent {{ tag = {i}; mode = {mode_after}; cap1 = {cap1_after}; cap2 = {cap2_after}; unused = {i}; }}"
        ));
        v2_small.push(format!(
            "    subject ch{i}: Child {{ parent = @v2/p{i}; flag = true; k = {k_val}; }}"
        ));
    }
    let map_small = format!(
        "archmap R6MixedSmallMap using R6MixedSch {{\n  origin o1 observed via runtime_observation @ \"r6s.rs:1\";\n  snapshot v1 by o1 {{\n{}\n  }}\n  snapshot v2 by o1 {{\n{}\n  }}\n}}\n",
        v1_small.join("\n"),
        v2_small.join("\n")
    );
    let ir_small = compile_inline(schema, law, &map_small);
    let ctx_small = CompileCtx {
        ir: &ir_small,
        state_dir: None,
        control: &Control::unlimited(),
        no_cache: true,
        source_freshness: SourceFreshness::Fresh,
    };

    let mut v1_lines = Vec::new();
    let mut v2_lines = Vec::new();
    for i in 1..=12 {
        let unused_after = if i == 3 { 0 } else { i };
        let k_after = if i == 3 { 4 } else { 5 };
        v1_lines.push(format!(
            "    subject p{i}: Parent {{ tag = {i}; mode = 0; cap1 = 5; cap2 = 10; unused = 0; }}"
        ));
        v1_lines.push(format!(
            "    subject ch{i}: Child {{ parent = @v1/p{i}; flag = true; k = 4; }}"
        ));
        v2_lines.push(format!(
            "    subject p{i}: Parent {{ tag = {i}; mode = 0; cap1 = 5; cap2 = 10; unused = {unused_after}; }}"
        ));
        v2_lines.push(format!(
            "    subject ch{i}: Child {{ parent = @v2/p{i}; flag = true; k = {k_after}; }}"
        ));
    }
    let map = format!(
        "archmap R6MixedMap using R6MixedSch {{\n  origin o1 observed via runtime_observation @ \"r6m.rs:1\";\n  snapshot v1 by o1 {{\n{}\n  }}\n  snapshot v2 by o1 {{\n{}\n  }}\n}}\n",
        v1_lines.join("\n"),
        v2_lines.join("\n")
    );
    let mut ir = compile_inline(schema, law, &map);
    ir.limits.max_enum_points = 64;
    let ctx = CompileCtx {
        ir: &ir,
        state_dir: None,
        control: &Control::unlimited(),
        no_cache: true,
        source_freshness: SourceFreshness::Fresh,
    };

    // F1 + F2b: mixed let, mixed view-arg match, and recursive arg-swap view guard
    for (target, expected) in [
        ("R6MixedLaw.let_mixed_match", &["p2.mode", "p2.cap1"][..]),
        (
            "R6MixedLaw.view_arg_mixed_match",
            &["p2.mode", "p2.cap1"][..],
        ),
        ("R6MixedLaw.rec_mix_guard", &["p2.cap2", "p2.cap1"][..]),
    ] {
        let (env, ev) = compile_and_run_diff(
            &ctx_small,
            &DiffRequest {
                mode: DiffMode::Snapshots,
                base_snapshot: Some("v1".to_owned()),
                target_snapshot: Some("v2".to_owned()),
                targets: vec![target.to_owned()],
                ..DiffRequest::default()
            },
        )
        .unwrap();
        assert_eq!(env.verdict, Verdict::Established, "{target}: {env:?}");
        let cone = cone_strs(&ev);
        for e in expected {
            assert!(
                cone.iter().any(|s| s == e),
                "{target} expected `{e}` in cone: {cone:?}"
            );
        }
    }

    // F2a: unused_view_arg ignores p{i}.unused, isolating all 11 varying subtrees under max_enum_points=64 and excluding unchanged p3/ch3
    let (e2, ev2) = compile_and_run_diff(
        &ctx,
        &DiffRequest {
            mode: DiffMode::Snapshots,
            base_snapshot: Some("v1".to_owned()),
            target_snapshot: Some("v2".to_owned()),
            targets: vec!["R6MixedLaw.unused_view_arg".to_owned()],
            ..DiffRequest::default()
        },
    )
    .unwrap();
    assert_eq!(e2.verdict, Verdict::Established, "{e2:?}");
    let c2 = cone_strs(&ev2);
    assert!(
        c2.iter().any(|s| s == "p1.unused") && c2.iter().any(|s| s == "ch1.k"),
        "unused_view_arg missing p1.unused/ch1.k: {c2:?}"
    );
    assert!(
        !c2.iter().any(|s| s == "p3.unused" || s == "ch3.k"),
        "unused_view_arg leaked unchanged p3/ch3: {c2:?}"
    );
}
