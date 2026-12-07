//! Stage B-4 PR #6892 Rerun 4 指摘回帰テスト（F-1: 混在ガード再帰, F-2: 集合量化tqv伝播, F-3: 自己再帰view）。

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
    let ws = "workspace R4 {\n  root \".\";\n  schemas [\"a.atoms\"];\n  laws [\"a.law\"];\n  maps [\"a.archmap\"];\n}\n"
        .to_owned();
    let f0 = SourceFile::new(0, "archsig.workspace".to_owned(), ws);
    let f1 = SourceFile::new(1, "a.atoms".to_owned(), schema.to_owned());
    let f2 = SourceFile::new(2, "a.law".to_owned(), law.to_owned());
    let f3 = SourceFile::new(3, "a.archmap".to_owned(), map.to_owned());
    let parsed_ws = parse_workspace_file(&f0).unwrap();
    let parsed_s = parse_schema_file(&f1).unwrap();
    let parsed_l = parse_law_file(&f2).unwrap();
    let parsed_m = parse_archmap_file(&f3).unwrap();
    let checked = check_bundle(
        vec![f0, f1, f2, f3],
        &parsed_ws,
        &[parsed_s],
        &[parsed_l],
        &[parsed_m],
        None,
    )
    .unwrap();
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

fn mus_sets(ev: &archsig_ir::EvidenceDoc) -> Vec<Vec<String>> {
    let ms = ev.certificates["multisource"]
        .as_obj("multisource")
        .unwrap();
    ms.get("minimal_conflict_sets")
        .and_then(|v| v.as_arr("minimal_conflict_sets").ok())
        .unwrap()
        .iter()
        .map(|s| {
            s.as_arr("set")
                .unwrap()
                .iter()
                .filter_map(|x| x.as_str("sid").ok().map(str::to_owned))
                .collect()
        })
        .collect()
}

#[test]
fn r4_f1_mixed_quant_match_comp_and_col_quant_guard_diff_and_triage() {
    // (a) Rerun 4 Finding 1 Counterexample A: match (p.mode, c.parent.tag)
    let schema_a = r#"
schema R4F1aSch version 1 {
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
    let law_a = r#"
law R4F1aLaw using R4F1aSch {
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
}
"#;
    let map_triage = r#"
archmap R4F1aTriMap using R4F1aSch {
  origin o_base observed via runtime_observation @ "r4_f1a.rs:1";
  origin o_ch observed via static_analysis @ "r4_f1a.rs:2";
  origin o_bad_mode proposed via llm_candidate @ "r4_f1a.rs:3";
  origin o_ch_alt proposed via llm_candidate @ "r4_f1a.rs:4";

  snapshot s1 by o_base {
    subject p1: Parent { mode = 0; tag = 1; cap = 10; }
    subject p2: Parent { mode = 0; tag = 2; cap = 1000; }
    subject ch2: Child by o_ch { parent = @s1/p2; k = 20; }
    candidate p1.mode = 1 by o_bad_mode;
    candidate ch2.k = 5 by o_ch_alt;
  }
}
"#;
    let ir_t = compile_inline(schema_a, law_a, map_triage);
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
            targets: vec!["R4F1aLaw.ok_match".to_owned()],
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
        "false single-source [o_bad_mode] MUS reported: {sets:?}"
    );
    assert!(
        sets.iter().any(|s| {
            s.iter().any(|x| x.contains("o_bad_mode")) && s.iter().any(|x| x.contains("o_ch"))
        }),
        "expected [o_bad_mode, o_ch] MUS, got: {sets:?}"
    );

    let map_diff = r#"
archmap R4F1aDiffMap using R4F1aSch {
  origin o1 observed via runtime_observation @ "r4_f1a.rs:10";

  snapshot v1 by o1 {
    subject p1: Parent { mode = 0; tag = 1; cap = 10; }
    subject p2: Parent { mode = 0; tag = 2; cap = 1000; }
    subject ch2: Child { parent = @v1/p2; k = 5; }
  }
  snapshot v2 by o1 {
    subject p1: Parent { mode = 1; tag = 1; cap = 10; }
    subject p2: Parent { mode = 0; tag = 2; cap = 1000; }
    subject ch2: Child { parent = @v2/p2; k = 5; }
  }
}
"#;
    let ir_d = compile_inline(schema_a, law_a, map_diff);
    let ctx_d = CompileCtx {
        ir: &ir_d,
        state_dir: None,
        control: &Control::unlimited(),
        no_cache: true,
        source_freshness: SourceFreshness::Fresh,
    };
    for target in ["R4F1aLaw.ok_match", "R4F1aLaw.ok_col"] {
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
            cone.iter().any(|s| s == "ch2.k") && cone.iter().any(|s| s == "p1.mode"),
            "{target} expected ch2.k and p1.mode in cone: {cone:?}"
        );
    }

    // (b) ListComp filter guard p.mode == 1 inside owned<Sub>(c.parent)
    let schema_b = r#"
schema R4F1bSch version 1 {
  entity Parent "pa" {
    mode: Z "mode";
    cap: Z "cap";
  }
  arrow Sub owned by owner: Parent "sub" {
    from: Parent;
    to: Parent;
    w: Z "w";
  }
  entity Child "ch" {
    parent: Ref<Parent> "parent";
  }
}
"#;
    let law_b = r#"
law R4F1bLaw using R4F1bSch {
  invariant required ok_comp(p: Parent) {
    forall c: Child .
      sum([s.w | s in owned<Sub>(c.parent) where p.mode == 1]) <= p.cap
  }
}
"#;
    let map_b = r#"
archmap R4F1bMap using R4F1bSch {
  origin o1 observed via runtime_observation @ "r4_f1b.rs:1";

  snapshot v1 by o1 {
    subject p1: Parent { mode = 0; cap = 10; }
    subject p2: Parent { mode = 0; cap = 1000; }
    subject s2: Sub owned by p2 { from = @v1/p2; to = @v1/p2; w = 4; }
    subject ch2: Child { parent = @v1/p2; }
  }
  snapshot v2 by o1 {
    subject p1: Parent { mode = 1; cap = 10; }
    subject p2: Parent { mode = 0; cap = 1000; }
    subject s2: Sub owned by p2 { from = @v2/p2; to = @v2/p2; w = 4; }
    subject ch2: Child { parent = @v2/p2; }
  }
}
"#;
    let ir_b = compile_inline(schema_b, law_b, map_b);
    let ctx_b = CompileCtx {
        ir: &ir_b,
        state_dir: None,
        control: &Control::unlimited(),
        no_cache: true,
        source_freshness: SourceFreshness::Fresh,
    };
    let (env_b, ev_b) = compile_and_run_diff(
        &ctx_b,
        &DiffRequest {
            mode: DiffMode::Snapshots,
            base_snapshot: Some("v1".to_owned()),
            target_snapshot: Some("v2".to_owned()),
            targets: vec!["R4F1bLaw.ok_comp".to_owned()],
            ..DiffRequest::default()
        },
    )
    .unwrap();
    assert_eq!(env_b.verdict, Verdict::Established, "{env_b:?}");
    let cone_b = cone_strs(&ev_b);
    assert!(
        cone_b.iter().any(|s| s == "s2.w") && cone_b.iter().any(|s| s == "p1.mode"),
        "expected s2.w and p1.mode in comp cone: {cone_b:?}"
    );
}

#[test]
fn r4_f2_nested_collection_quant_preserves_subtree_isolation_no_blowup() {
    let schema = r#"
schema R4F2Sch version 1 {
  entity Parent "pa" {
    tag: Z "tag";
    cap: Z "cap";
  }
  arrow Sub owned by owner: Parent "sub" {
    from: Parent;
    to: Parent;
    tag: Z "tag";
    w: Z "w";
  }
  entity Child "ch" {
    parent: Ref<Parent> "parent";
  }
}
"#;
    let law = r#"
law R4F2Law using R4F2Sch {
  invariant required ok(p: Parent) {
    forall c: Child .
      forall s in owned<Sub>(c.parent) . (s.tag == p.tag) implies (s.w <= p.cap)
  }
}
"#;
    let mut v1_lines = Vec::new();
    let mut v2_lines = Vec::new();
    for i in 1..=12 {
        let cap_after = if i == 1 { 12 } else { 10 };
        let w_after = if i >= 3 { 5 } else { 3 };
        v1_lines.push(format!(
            "    subject p{i}: Parent {{ tag = {i}; cap = 10; }}"
        ));
        v1_lines.push(format!(
            "    subject s{i}: Sub owned by p{i} {{ from = @v1/p{i}; to = @v1/p{i}; tag = {i}; w = 3; }}"
        ));
        v1_lines.push(format!("    subject ch{i}: Child {{ parent = @v1/p{i}; }}"));
        v2_lines.push(format!(
            "    subject p{i}: Parent {{ tag = {i}; cap = {cap_after}; }}"
        ));
        v2_lines.push(format!(
            "    subject s{i}: Sub owned by p{i} {{ from = @v2/p{i}; to = @v2/p{i}; tag = {i}; w = {w_after}; }}"
        ));
        v2_lines.push(format!("    subject ch{i}: Child {{ parent = @v2/p{i}; }}"));
    }
    let map = format!(
        "archmap R4F2Map using R4F2Sch {{\n  origin o1 observed via runtime_observation @ \"r4_f2.rs:1\";\n  snapshot v1 by o1 {{\n{}\n  }}\n  snapshot v2 by o1 {{\n{}\n  }}\n}}\n",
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
    let (env, ev) = compile_and_run_diff(
        &ctx,
        &DiffRequest {
            mode: DiffMode::Snapshots,
            base_snapshot: Some("v1".to_owned()),
            target_snapshot: Some("v2".to_owned()),
            targets: vec!["R4F2Law.ok".to_owned()],
            ..DiffRequest::default()
        },
    )
    .unwrap();
    assert_eq!(env.verdict, Verdict::Established, "{env:?}");
    let cone = cone_strs(&ev);
    assert!(
        cone.iter().any(|s| s == "p1.cap") && cone.iter().any(|s| s == "s1.w"),
        "expected p1.cap and s1.w in cone: {cone:?}"
    );
    for unrelated in ["p2.cap", "s2.w"] {
        assert!(
            !cone.iter().any(|s| s == unrelated),
            "nested collection quant leaked `{unrelated}` across subtrees: {cone:?}"
        );
    }
}

#[test]
fn r4_f3_self_recursive_view_propagates_guard_params_to_diff_cone() {
    let schema = r#"
schema R4F3Sch version 1 {
  data Nat "n" {
    Z0 "z0";
    S(Nat) "s";
  }
  entity Parent "pa" {
    depth: Nat "depth";
    mode: Z "mode";
  }
  entity Child "ch" {
    k: Z "k";
  }
}
"#;
    let law = r#"
law R4F3Law using R4F3Sch {
  view rec_check(n: Nat, m: Z): Bool = match n {
    Z0 => forall c: Child . c.k <= 10;
    S(prev) => if m == 1 then rec_check(prev, m) else true;
  };
  invariant required ok(p: Parent) {
    rec_check(p.depth, p.mode)
  }
}
"#;
    let map = r#"
archmap R4F3Map using R4F3Sch {
  origin o1 observed via runtime_observation @ "r4_f3.rs:1";

  snapshot v1 by o1 {
    subject p1: Parent { depth = Nat.S(Nat.Z0); mode = 0; }
    subject ch2: Child { k = 5; }
  }
  snapshot v2 by o1 {
    subject p1: Parent { depth = Nat.S(Nat.Z0); mode = 1; }
    subject ch2: Child { k = 5; }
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
    let (env, ev) = compile_and_run_diff(
        &ctx,
        &DiffRequest {
            mode: DiffMode::Snapshots,
            base_snapshot: Some("v1".to_owned()),
            target_snapshot: Some("v2".to_owned()),
            targets: vec!["R4F3Law.ok".to_owned()],
            ..DiffRequest::default()
        },
    )
    .unwrap();
    assert_eq!(env.verdict, Verdict::Established, "{env:?}");
    let cone = cone_strs(&ev);
    assert!(
        cone.iter().any(|s| s == "ch2.k") && cone.iter().any(|s| s == "p1.mode"),
        "expected ch2.k and p1.mode in self-recursive view cone: {cone:?}"
    );
}
