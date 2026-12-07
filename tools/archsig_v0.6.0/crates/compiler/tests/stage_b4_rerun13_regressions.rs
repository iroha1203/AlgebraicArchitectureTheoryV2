//! Stage B-4 Rerun 13 指摘回帰テスト（F-1a/1b/1c, F-2, F-5）。

use archsig_common::control::Control;
use archsig_compiler::shigure_bridge::CompileCtx;
use archsig_compiler::{
    DiffMode, DiffRequest, TriageRequest, compile_and_run_diff, compile_and_run_triage,
};
use archsig_ir::{SourceFreshness, UndeterminedCode, UnifiedIr, Verdict};
use archsig_lang::check::check_bundle;
use archsig_lang::parser::{
    archmap::parse_archmap_file, law::parse_law_file, schema::parse_schema_file,
    workspace::parse_workspace_file,
};
use archsig_lang::span::SourceFile;

fn compile_inline(schema: &str, law: &str, map: &str) -> UnifiedIr {
    let ws = "workspace R13 {\n  root \".\";\n  schemas [\"a.atoms\"];\n  laws [\"a.law\"];\n  maps [\"a.archmap\"];\n}\n"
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

#[test]
fn rerun13_f1a_owned_edge_and_2hop_same_type_ref_triage_and_diff() {
    let schema = r#"
schema R13F1aSch version 1 {
  entity Node "nd" {
    val: Z "val";
    next: Option<Ref<Node>> "next";
  }
  arrow Edge owned by owner: Node "edge" {
    from: Node;
    to: Node;
    w: Z "weight";
  }
}
"#;
    let law = r#"
law R13F1aLaw using R13F1aSch {
  invariant required edge_cap(n: Node) {
    forall e in owned<Edge>(n) . e.to.val <= n.val
  }
  invariant required two_hop_cap(n: Node) {
    match n.next {
      none => true;
      some(mid) => match mid.next {
        none => true;
        some(dst) => dst.val <= n.val;
      };
    }
  }
}
"#;
    let map_triage = r#"
archmap R13F1aTriageMap using R13F1aSch {
  origin o1 observed via runtime_observation @ "r13_1a.rs:1";
  origin o2 proposed via llm_candidate @ "r13_1a.rs:2";

  snapshot s1 by o1 {
    subject n1: Node { val = 10; next = some(@s1/n2); }
    subject n2: Node { next = some(@s1/n3); }
    subject n3: Node { next = none; }
    subject e1: Edge owned by n1 { from = @s1/n1; to = @s1/n2; w = 1; }
    candidate n2.val = 999 by o2;
    candidate n3.val = 999 by o2;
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

    let (e_edge, _) = compile_and_run_triage(
        &ctx_t,
        &TriageRequest {
            snapshot: Some("s1".to_owned()),
            targets: vec!["R13F1aLaw.edge_cap".to_owned()],
            ..TriageRequest::default()
        },
    )
    .unwrap();
    assert_eq!(e_edge.verdict, Verdict::Refuted, "{e_edge:?}");

    let (e_2hop, _) = compile_and_run_triage(
        &ctx_t,
        &TriageRequest {
            snapshot: Some("s1".to_owned()),
            targets: vec!["R13F1aLaw.two_hop_cap".to_owned()],
            ..TriageRequest::default()
        },
    )
    .unwrap();
    assert_eq!(e_2hop.verdict, Verdict::Refuted, "{e_2hop:?}");

    let map_diff = r#"
archmap R13F1aDiffMap using R13F1aSch {
  origin o1 observed via runtime_observation @ "r13_1a.rs:10";

  snapshot v1 by o1 {
    subject n1: Node { val = 10; next = some(@v1/n2); }
    subject n2: Node { val = 5; next = some(@v1/n3); }
    subject n3: Node { val = 5; next = none; }
    subject e1: Edge owned by n1 { from = @v1/n1; to = @v1/n2; w = 1; }
  }
  snapshot v2 by o1 {
    subject n1: Node { val = 10; next = some(@v2/n2); }
    subject n2: Node { val = 6; next = some(@v2/n3); }
    subject n3: Node { val = 7; next = none; }
    subject e1: Edge owned by n1 { from = @v2/n1; to = @v2/n2; w = 1; }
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
    let (d_edge, ev_edge) = compile_and_run_diff(
        &ctx_d,
        &DiffRequest {
            mode: DiffMode::Snapshots,
            base_snapshot: Some("v1".to_owned()),
            target_snapshot: Some("v2".to_owned()),
            targets: vec!["R13F1aLaw.edge_cap".to_owned()],
            ..DiffRequest::default()
        },
    )
    .unwrap();
    assert_eq!(d_edge.verdict, Verdict::Established, "{d_edge:?}");
    let c_edge = cone_strs(&ev_edge);
    assert!(
        c_edge.contains(&"n2.val".to_owned()) && c_edge.contains(&"n1.val".to_owned()),
        "expected n2.val and n1.val in edge cone: {c_edge:?}"
    );

    let (d_2hop, ev_2hop) = compile_and_run_diff(
        &ctx_d,
        &DiffRequest {
            mode: DiffMode::Snapshots,
            base_snapshot: Some("v1".to_owned()),
            target_snapshot: Some("v2".to_owned()),
            targets: vec!["R13F1aLaw.two_hop_cap".to_owned()],
            ..DiffRequest::default()
        },
    )
    .unwrap();
    assert_eq!(d_2hop.verdict, Verdict::Established, "{d_2hop:?}");
    let c_2hop = cone_strs(&ev_2hop);
    assert!(
        c_2hop.contains(&"n3.val".to_owned()) && c_2hop.contains(&"n1.val".to_owned()),
        "expected n3.val and n1.val in 2-hop cone: {c_2hop:?}"
    );
}

#[test]
fn rerun13_f1b_forward_ref_only_unquantified_isolation_and_no_blowup() {
    let schema = r#"
schema R13F1bSch version 1 {
  entity Child "ch" {
    k: Z "k";
  }
  entity Parent "pa" {
    child: Ref<Child> "child";
    cap: Z "cap";
  }
}
"#;
    let law = r#"
law R13F1bLaw using R13F1bSch {
  invariant required ok(p: Parent) {
    p.child.k <= p.cap
  }
}
"#;
    let mut s_v1 = String::new();
    let mut s_v2_single = String::new();
    let mut s_v2_all = String::new();
    for i in 1..=8 {
        s_v1.push_str(&format!(
            "    subject ch{i}: Child {{ k = 3; }}\n    subject p{i}: Parent {{ child = @v1/ch{i}; cap = 10; }}\n"
        ));
        let k_single = if i == 2 { 4 } else { 3 };
        s_v2_single.push_str(&format!(
            "    subject ch{i}: Child {{ k = {k_single}; }}\n    subject p{i}: Parent {{ child = @v2/ch{i}; cap = 10; }}\n"
        ));
        s_v2_all.push_str(&format!(
            "    subject ch{i}: Child {{ k = 4; }}\n    subject p{i}: Parent {{ child = @v3/ch{i}; cap = 10; }}\n"
        ));
    }
    let map = format!(
        r#"
archmap R13F1bMap using R13F1bSch {{
  origin o1 observed via runtime_observation @ "r13_1b.rs:1";
  snapshot v1 by o1 {{
{s_v1}  }}
  snapshot v2 by o1 {{
{s_v2_single}  }}
  snapshot v3 by o1 {{
{s_v2_all}  }}
}}
"#
    );
    let ir = compile_inline(schema, law, &map);
    let ctx = CompileCtx {
        ir: &ir,
        state_dir: None,
        control: &Control::unlimited(),
        no_cache: true,
        source_freshness: SourceFreshness::Fresh,
    };

    let (e_iso, ev_iso) = compile_and_run_diff(
        &ctx,
        &DiffRequest {
            mode: DiffMode::Snapshots,
            base_snapshot: Some("v1".to_owned()),
            target_snapshot: Some("v2".to_owned()),
            targets: vec!["R13F1bLaw.ok".to_owned()],
            ..DiffRequest::default()
        },
    )
    .unwrap();
    assert_eq!(e_iso.verdict, Verdict::Established, "{e_iso:?}");
    let cone = cone_strs(&ev_iso);
    assert!(
        cone.contains(&"ch2.k".to_owned()) && cone.contains(&"p2.cap".to_owned()),
        "expected ch2.k and p2.cap in cone: {cone:?}"
    );
    for unrelated in ["p1.cap", "ch1.k", "p8.cap", "ch8.k"] {
        assert!(
            !cone.contains(&unrelated.to_owned()),
            "forward-only unquantified leaked `{unrelated}` into cone: {cone:?}"
        );
    }

    let (e_all, _) = compile_and_run_diff(
        &ctx,
        &DiffRequest {
            mode: DiffMode::Snapshots,
            base_snapshot: Some("v1".to_owned()),
            target_snapshot: Some("v3".to_owned()),
            targets: vec!["R13F1bLaw.ok".to_owned()],
            ..DiffRequest::default()
        },
    )
    .unwrap();
    assert_eq!(e_all.verdict, Verdict::Established, "{e_all:?}");
}

#[test]
fn rerun13_f1c_unscoped_quant_and_same_tag_soundness() {
    let schema = r#"
schema R13F1cSch version 1 {
  entity Parent "pa" {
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
law R13F1cLaw using R13F1cSch {
  invariant required all_children(p: Parent) {
    forall c: Child . c.k <= p.cap
  }
  invariant required same_tag_children(p: Parent) {
    forall c: Child . (c.parent.tag == p.tag) implies (c.k <= p.cap)
  }
}
"#;
    let map = r#"
archmap R13F1cMap using R13F1cSch {
  origin o1 observed via runtime_observation @ "r13_1c.rs:1";
  origin o2 proposed via llm_candidate @ "r13_1c.rs:2";

  snapshot s1 by o1 {
    subject p1: Parent { tag = 1; cap = 10; }
    subject p2: Parent { tag = 1; cap = 2000; }
    subject ch1: Child { parent = @s1/p1; k = 3; }
    subject ch2: Child { parent = @s1/p2; }
    candidate ch2.k = 999 by o2;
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

    let (e_all, _) = compile_and_run_triage(
        &ctx,
        &TriageRequest {
            snapshot: Some("s1".to_owned()),
            targets: vec!["R13F1cLaw.all_children".to_owned()],
            ..TriageRequest::default()
        },
    )
    .unwrap();
    assert_eq!(e_all.verdict, Verdict::Refuted, "{e_all:?}");

    let (e_tag, _) = compile_and_run_triage(
        &ctx,
        &TriageRequest {
            snapshot: Some("s1".to_owned()),
            targets: vec!["R13F1cLaw.same_tag_children".to_owned()],
            ..TriageRequest::default()
        },
    )
    .unwrap();
    assert_eq!(e_tag.verdict, Verdict::Refuted, "{e_tag:?}");
}

#[test]
fn rerun13_f2_data_ctor_pattern_expr_if_none_first_and_sibling_reuse() {
    let schema = r#"
schema R13F2Sch version 1 {
  entity Child "ch" {
    k: Z "k";
  }
  data Target "tgt" {
    Empty "empty";
    Wrap(Ref<Child>) "wrap";
  }
  entity Parent "pa" {
    flag: Bool "flag";
    tgt: Target "tgt";
    ch: Ref<Child> "ch";
    cap: Z "cap";
  }
}
"#;
    let law = r#"
law R13F2Law using R13F2Sch {
  invariant required ctor_match(p: Parent) {
    match p.tgt {
      Empty => true;
      Wrap(c) => c.k <= p.cap;
    }
  }
  invariant required ctor_expr_and_if_none(p: Parent) {
    let w = Wrap(p.ch) in
    let a = match w {
      Empty => true;
      Wrap(c1) => c1.k <= p.cap;
    } in
    let b = match (if p.flag then (none : Option<Ref<Child>>) else some(p.ch)) {
      none => true;
      some(c2) => match Wrap(c2) {
        Empty => true;
        Wrap(c3) => c3.k <= p.cap;
      };
    } in
    a and b
  }
}
"#;
    let map_triage = r#"
archmap R13F2TriageMap using R13F2Sch {
  origin o1 observed via runtime_observation @ "r13_f2.rs:1";
  origin o2 proposed via llm_candidate @ "r13_f2.rs:2";

  snapshot s1 by o1 {
    subject ch1: Child { }
    subject p1: Parent { flag = false; tgt = Wrap(@s1/ch1); ch = @s1/ch1; cap = 5; }
    candidate ch1.k = 999 by o2;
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

    for target in ["R13F2Law.ctor_match", "R13F2Law.ctor_expr_and_if_none"] {
        let (env, _) = compile_and_run_triage(
            &ctx_t,
            &TriageRequest {
                snapshot: Some("s1".to_owned()),
                targets: vec![target.to_owned()],
                ..TriageRequest::default()
            },
        )
        .unwrap();
        assert_eq!(env.verdict, Verdict::Refuted, "{target}: {env:?}");
    }

    let map_diff = r#"
archmap R13F2DiffMap using R13F2Sch {
  origin o1 observed via runtime_observation @ "r13_f2.rs:10";

  snapshot v1 by o1 {
    subject ch1: Child { k = 3; }
    subject p1: Parent { flag = false; tgt = Wrap(@v1/ch1); ch = @v1/ch1; cap = 10; }
  }
  snapshot v2 by o1 {
    subject ch1: Child { k = 4; }
    subject p1: Parent { flag = false; tgt = Wrap(@v2/ch1); ch = @v2/ch1; cap = 10; }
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
    for target in ["R13F2Law.ctor_match", "R13F2Law.ctor_expr_and_if_none"] {
        let (env, ev) = compile_and_run_diff(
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
        assert_eq!(env.verdict, Verdict::Established, "{target}: {env:?}");
        let cone = cone_strs(&ev);
        assert!(
            cone.contains(&"ch1.k".to_owned()) && cone.contains(&"p1.cap".to_owned()),
            "{target} missing ch1.k / p1.cap in cone: {cone:?}"
        );
    }
}

#[test]
fn rerun13_f5_target_scoped_coeff_domain_triage_and_diff() {
    let schema = r#"
schema R13F5Sch version 1 {
  entity Item "it" {
    z_val: Z "z";
    q_val: Q "q";
  }
}
"#;
    let law = r#"
law R13F5Law using R13F5Sch {
  invariant required z_only(x: Item) {
    x.z_val <= 10
  }
  invariant required mixed_zq(x: Item) {
    x.z_val == 5 and x.q_val == 1/2
  }
}
"#;
    let map = r#"
archmap R13F5Map using R13F5Sch {
  origin o1 observed via runtime_observation @ "r13_f5.rs:1";
  origin o2 proposed via llm_candidate @ "r13_f5.rs:2";

  snapshot v1 by o1 {
    subject x1: Item { z_val = 5; q_val = 1/2; }
  }
  snapshot v2 by o1 {
    subject x1: Item { z_val = 6; q_val = 1/2; }
  }
  snapshot s_miss by o1 {
    subject x1: Item { q_val = 1/2; }
    candidate x1.z_val = 5 by o2;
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

    let (t_ok, _) = compile_and_run_triage(
        &ctx,
        &TriageRequest {
            snapshot: Some("s_miss".to_owned()),
            targets: vec!["R13F5Law.z_only".to_owned()],
            ..TriageRequest::default()
        },
    )
    .unwrap();
    assert_eq!(t_ok.verdict, Verdict::Established, "{t_ok:?}");

    let (t_mix, _) = compile_and_run_triage(
        &ctx,
        &TriageRequest {
            snapshot: Some("s_miss".to_owned()),
            targets: vec!["R13F5Law.mixed_zq".to_owned()],
            ..TriageRequest::default()
        },
    )
    .unwrap();
    assert_eq!(t_mix.verdict, Verdict::Undetermined, "{t_mix:?}");
    assert!(
        t_mix
            .findings
            .iter()
            .any(|f| f.code == UndeterminedCode::UnsupportedCoeffRing.as_str()),
        "{t_mix:?}"
    );

    let (d_ok, _) = compile_and_run_diff(
        &ctx,
        &DiffRequest {
            mode: DiffMode::Snapshots,
            base_snapshot: Some("v1".to_owned()),
            target_snapshot: Some("v2".to_owned()),
            targets: vec!["R13F5Law.z_only".to_owned()],
            ..DiffRequest::default()
        },
    )
    .unwrap();
    assert_eq!(d_ok.verdict, Verdict::Established, "{d_ok:?}");

    let (d_mix, _) = compile_and_run_diff(
        &ctx,
        &DiffRequest {
            mode: DiffMode::Snapshots,
            base_snapshot: Some("v1".to_owned()),
            target_snapshot: Some("v2".to_owned()),
            targets: vec!["R13F5Law.mixed_zq".to_owned()],
            ..DiffRequest::default()
        },
    )
    .unwrap();
    assert_eq!(d_mix.verdict, Verdict::Undetermined, "{d_mix:?}");
    assert!(
        d_mix
            .findings
            .iter()
            .any(|f| f.code == UndeterminedCode::UnsupportedCoeffRing.as_str()),
        "{d_mix:?}"
    );
}

#[test]
fn rerun13_pr6892_outer_match_and_when_guard_quant_triage_and_diff() {
    let schema = r#"
schema R13OuterMatchSch version 1 {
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
law R13OuterMatchLaw using R13OuterMatchSch {
  view choose_by_mode(m: Z, ok_all: Bool): Bool = match m {
    0 => true;
    _ => ok_all;
  };
  invariant required outer_match(p: Parent) {
    match p.mode {
      0 => true;
      _ => forall c: Child . c.k <= p.cap;
    }
  }
  invariant required guarded_quant(p: Parent)
    when p.mode == 1
  {
    forall c: Child . c.k <= p.cap
  }
  invariant required outer_if(p: Parent) {
    if p.mode == 0 then true else (forall c: Child . c.k <= p.cap)
  }
  invariant required let_outer_match(p: Parent) {
    let ok_all = forall c: Child . c.k <= p.cap in
    match p.mode {
      0 => true;
      _ => ok_all;
    }
  }
  invariant required view_arg_match(p: Parent) {
    choose_by_mode(p.mode, forall c: Child . c.k <= p.cap)
  }
  invariant required outer_implies(p: Parent) {
    (p.mode == 1) implies (forall c: Child . c.k <= p.cap)
  }
}
"#;
    let map_triage = r#"
archmap R13OuterMatchTriMap using R13OuterMatchSch {
  origin o_parent observed via runtime_observation @ "r13m.rs:1";
  origin o2 proposed via llm_candidate @ "r13m.rs:2";
  origin o3 proposed via static_analysis @ "r13m.rs:3";
  origin o4 proposed via human_adopted @ "r13m.rs:4";
  origin o5 proposed via llm_candidate @ "r13m.rs:5";
  origin o6 proposed via static_analysis @ "r13m.rs:6";

  snapshot s1 by o_parent {
    subject p1: Parent { cap = 10; }
    subject p2: Parent { mode = 0; cap = 1000; }
    subject ch2: Child { parent = @s1/p2; }
    candidate p1.cap = 30 by o4;
    candidate p1.mode = 0 by o5;
    candidate p1.mode = 1 by o2;
    candidate ch2.k = 5 by o6;
    candidate ch2.k = 20 by o3;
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

    let targets = [
        "R13OuterMatchLaw.outer_match",
        "R13OuterMatchLaw.guarded_quant",
        "R13OuterMatchLaw.outer_if",
        "R13OuterMatchLaw.let_outer_match",
        "R13OuterMatchLaw.view_arg_match",
        "R13OuterMatchLaw.outer_implies",
    ];
    for target in targets {
        let (env, ev) = compile_and_run_triage(
            &ctx_t,
            &TriageRequest {
                snapshot: Some("s1".to_owned()),
                targets: vec![target.to_owned()],
                ..TriageRequest::default()
            },
        )
        .unwrap();
        assert_eq!(env.verdict, Verdict::Refuted, "{target}: {env:?}");
        let ms = ev.certificates["multisource"]
            .as_obj("multisource")
            .unwrap();
        let conflicts = ms
            .get("minimal_conflict_sets")
            .and_then(|v| v.as_arr("minimal_conflict_sets").ok())
            .unwrap();
        let has_3_source_mus = conflicts.iter().any(|cset| {
            let items: Vec<&str> = cset
                .as_arr("set")
                .unwrap()
                .iter()
                .filter_map(|x| x.as_str("sid").ok())
                .collect();
            items.iter().any(|s| s.contains("o_parent"))
                && items.iter().any(|s| s.contains("o2"))
                && items.iter().any(|s| s.contains("o3"))
        });
        assert!(
            has_3_source_mus,
            "{target} missing [o_parent, o2, o3] MUS: {ms:?}"
        );
    }

    let map_diff = r#"
archmap R13OuterMatchDiffMap using R13OuterMatchSch {
  origin o1 observed via runtime_observation @ "r13m.rs:20";

  snapshot v1 by o1 {
    subject p1: Parent { mode = 0; cap = 10; }
    subject p2: Parent { mode = 0; cap = 1000; }
    subject p3: Parent { mode = 0; cap = 1000; }
    subject ch2: Child { parent = @v1/p2; k = 5; }
  }
  snapshot v2 by o1 {
    subject p1: Parent { mode = 1; cap = 20; }
    subject p2: Parent { mode = 0; cap = 1000; }
    subject p3: Parent { mode = 0; cap = 1000; }
    subject ch2: Child { parent = @v2/p2; k = 5; }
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
    for target in targets {
        let (d_env, ev_diff) = compile_and_run_diff(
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
        assert_eq!(d_env.verdict, Verdict::Established, "{target}: {d_env:?}");
        let cone = cone_strs(&ev_diff);
        for req_coord in ["ch2.k", "p1.cap", "p1.mode"] {
            assert!(
                cone.contains(&req_coord.to_owned()),
                "{target} missing `{req_coord}` in diff cone (unchanged ch2.k): {cone:?}"
            );
        }
        assert!(
            !cone.contains(&"p3.cap".to_owned()),
            "{target} leaked unrelated `p3.cap` into diff cone: {cone:?}"
        );
    }
}

#[test]
fn rerun13_f3_triage_lower_fail_closed_and_candidate_satisfied_missing() {
    let schema = r#"
schema R13F3Sch version 1 {
  entity Helper "hp" {
    limit_k: Z "limit";
  }
  entity Item "it" {
    flag: Bool "flag";
    x: Z "x";
    h: Option<Ref<Helper>> "h";
  }
}
"#;
    let law = r#"
law R13F3Law using R13F3Sch {
  invariant required check_flag_and_x(it: Item) {
    match it.h {
      none => it.flag and (it.x <= 10);
      some(hp) => it.x <= hp.limit_k;
    }
  }
  invariant required check_x_only(it: Item) {
    it.x <= 10
  }
}
"#;
    let map = r#"
archmap R13F3Map using R13F3Sch {
  origin o1 observed via runtime_observation @ "r13_f3.rs:1";
  origin o2 proposed via llm_candidate @ "r13_f3.rs:2";

  snapshot s_nonscalar_miss by o1 {
    subject it1: Item { flag = true; }
    candidate it1.x = 5 by o2;
  }

  snapshot s_cand_ok by o1 {
    subject it1: Item { flag = true; h = none; }
    candidate it1.x = 5 by o2;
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

    let (e_miss, _) = compile_and_run_triage(
        &ctx,
        &TriageRequest {
            snapshot: Some("s_nonscalar_miss".to_owned()),
            targets: vec!["R13F3Law.check_flag_and_x".to_owned()],
            ..TriageRequest::default()
        },
    )
    .unwrap();
    assert_eq!(e_miss.verdict, Verdict::Undetermined, "{e_miss:?}");
    assert!(
        e_miss
            .findings
            .iter()
            .any(|f| f.code == UndeterminedCode::UnobservedDependency.as_str()),
        "{e_miss:?}"
    );
    assert!(
        !e_miss.missing_slots.is_empty(),
        "expected uncovered missing slot retained: {e_miss:?}"
    );

    for target in ["R13F3Law.check_x_only", "R13F3Law.check_flag_and_x"] {
        let (e_ok, _) = compile_and_run_triage(
            &ctx,
            &TriageRequest {
                snapshot: Some("s_cand_ok".to_owned()),
                targets: vec![target.to_owned()],
                ..TriageRequest::default()
            },
        )
        .unwrap();
        assert_eq!(e_ok.verdict, Verdict::Established, "{target}: {e_ok:?}");
        assert!(
            e_ok.missing_slots.is_empty(),
            "{target} expected empty missing_slots once candidate satisfied: {e_ok:?}"
        );
    }
}
