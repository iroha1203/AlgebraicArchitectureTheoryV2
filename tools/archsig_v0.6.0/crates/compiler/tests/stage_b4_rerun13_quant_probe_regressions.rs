//! Stage B-4 Rerun 13 / PR #6892 Rerun 2 指摘の反証可能な回帰テスト。

use archsig_common::control::Control;
use archsig_compiler::shigure_bridge::CompileCtx;
use archsig_compiler::{
    DiffMode, DiffRequest, TriageRequest, compile_and_run_diff, compile_and_run_triage,
};
use archsig_ir::{SourceFreshness, UnifiedIr, Verdict};
use archsig_lang::check::check_bundle;
use archsig_lang::parser::{
    archmap::parse_archmap_file, law::parse_law_file, schema::parse_schema_file,
    workspace::parse_workspace_file,
};
use archsig_lang::span::SourceFile;

fn compile_inline(schema: &str, law: &str, map: &str) -> UnifiedIr {
    let ws = "workspace R13QP {\n  root \".\";\n  schemas [\"a.atoms\"];\n  laws [\"a.law\"];\n  maps [\"a.archmap\"];\n}\n"
        .to_owned();
    let f0 = SourceFile::new(0, "archsig.workspace".to_owned(), ws);
    let f1 = SourceFile::new(1, "a.atoms".to_owned(), schema.to_owned());
    let f2 = SourceFile::new(2, "a.law".to_owned(), law.to_owned());
    let f3 = SourceFile::new(3, "a.archmap".to_owned(), map.to_owned());
    let pw = parse_workspace_file(&f0).unwrap();
    let ps = parse_schema_file(&f1).unwrap();
    let pl = parse_law_file(&f2).unwrap();
    let pm = parse_archmap_file(&f3).unwrap();
    let checked = check_bundle(vec![f0, f1, f2, f3], &pw, &[ps], &[pl], &[pm], None).unwrap();
    archsig_ir::lower_bundle(&checked, None).unwrap()
}

fn cone_strs(ev: &archsig_ir::EvidenceDoc) -> Vec<String> {
    let rev = ev.certificates["revision"].as_obj("revision").unwrap();
    rev.get("invalidation_cone")
        .and_then(|v| v.as_arr("invalidation_cone").ok())
        .unwrap()
        .iter()
        .filter_map(|v| v.as_str("cone_item").ok().map(str::to_owned))
        .collect()
}

fn assert_has_3_source_mus(ev: &archsig_ir::EvidenceDoc, label: &str) {
    let ms = ev.certificates["multisource"]
        .as_obj("multisource")
        .unwrap();
    let conflicts = ms
        .get("minimal_conflict_sets")
        .and_then(|v| v.as_arr("minimal_conflict_sets").ok())
        .unwrap();
    let found = conflicts.iter().any(|cset| {
        let items: Vec<&str> = cset
            .as_arr("set")
            .unwrap()
            .iter()
            .filter_map(|x| x.as_str("sid").ok())
            .collect();
        items.iter().any(|s| s.contains("o_parent"))
            && items.iter().any(|s| s.contains("o_child"))
            && items.iter().any(|s| s.contains("o2"))
    });
    assert!(
        found,
        "{label} missing 3-source MUS [o_parent, o_child, o2]: {ms:?}"
    );
}

#[test]
fn rerun13_r2_f1_fixed_cap_strong_kleene_absorption_diff_and_triage() {
    let schema = r#"
schema R13R2F1Sch version 1 {
  entity Parent "pa" {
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
