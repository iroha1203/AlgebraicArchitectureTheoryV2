//! PR #6892 Rerun 6/7 混合分岐ガード（Let/View引数/SCC再帰/Eq/Implies/混合FieldAccess/先頭Noneリスト）回帰テスト。

mod common;

use archsig_common::control::Control;
use archsig_compiler::shigure_bridge::CompileCtx;
use archsig_compiler::{
    DiffMode, DiffRequest, TriageRequest, compile_and_run_diff, compile_and_run_triage,
};
use archsig_ir::{SourceFreshness, Verdict};
use common::{compile_inline, cone_strs, mus_sets};

fn assert_triage_joint_mus_excluding(
    ctx: &CompileCtx<'_>,
    snap: &str,
    target: &str,
    bad_orig: &str,
    child_orig: &str,
    excl_origs: &[&str],
) {
    let (env, ev) = compile_and_run_triage(
        ctx,
        &TriageRequest {
            snapshot: Some(snap.to_owned()),
            targets: vec![target.to_owned()],
            ..TriageRequest::default()
        },
    )
    .unwrap();
    assert_eq!(env.verdict, Verdict::Refuted, "{target}: {env:?}");
    let sets = mus_sets(&ev);
    assert!(
        !sets
            .iter()
            .any(|s| s.len() == 1 && s.iter().any(|x| x.contains(bad_orig))),
        "{target} false single-source [{bad_orig}] MUS: {sets:?}"
    );
    assert!(
        sets.iter().any(|s| {
            s.len() > 1
                && s.iter().any(|x| x.contains(bad_orig))
                && s.iter().any(|x| x.contains(child_orig))
                && !excl_origs.iter().any(|ex| s.iter().any(|x| x.contains(ex)))
        }),
        "{target} missing [{bad_orig}, {child_orig}] (excluding {excl_origs:?}) MUS: {sets:?}"
    );
}

fn assert_triage_joint_mus(
    ctx: &CompileCtx<'_>,
    snap: &str,
    target: &str,
    parent_orig: &str,
    child_orig: &str,
) {
    assert_triage_joint_mus_excluding(ctx, snap, target, parent_orig, child_orig, &[]);
}

#[test]
fn r6_f1_f2_mixed_let_view_arg_and_rec_mix_triage_mus() {
    let schema = r#"
schema R6TriSch version 1 {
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
law R6TriLaw using R6TriSch {
  view is_eligible_x(c: Child, unused: Z): Bool = c.flag;
  view check_cond(cond: Bool, c: Child, cap: Z): Bool =
    match cond {
      false => true;
      true => c.k <= cap;
    };
  view rec_mix(d: Depth, m1: Z, m2: Z, c: Child): Bool =
    match d {
      Zero => (if c.flag then (m1 == 1) else false);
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
  invariant required rec_mix_guard(p: Parent) {
    forall c: Child .
      match rec_mix(Succ(Zero), p.cap1, p.cap2, c) {
        false => true;
        true => c.k <= 10;
      }
  }
  invariant required unused_view_arg(p: Parent) {
    forall c: Child .
      if (c.parent.tag == p.tag) and is_eligible_x(c, p.unused) then c.k <= 20 else true
  }
}
"#;
    let map_tri = r#"
archmap R6TriMap using R6TriSch {
  origin o_base observed via runtime_observation @ "r6t.rs:1";
  origin o_ch observed via static_analysis @ "r6t.rs:2";
  origin o2 proposed via llm_candidate @ "r6t.rs:3";
  origin o_ch_alt proposed via llm_candidate @ "r6t.rs:4";

  snapshot s1 by o_base {
    subject p1: Parent { tag = 1; mode = 0; cap1 = 5; cap2 = 0; unused = 0; }
    subject p2: Parent { tag = 2; mode = 0; cap1 = 1000; cap2 = 0; unused = 0; }
    subject ch2: Child by o_ch { parent = @s1/p2; flag = true; k = 20; }
    candidate p1.mode = 1 by o2;
    candidate p1.cap2 = 1 by o2;
    candidate ch2.k = 5 by o_ch_alt;
  }
}
"#;
    let ir_t = compile_inline(schema, law, map_tri);
    let ctx_t = CompileCtx {
        ir: &ir_t,
        state_dir: None,
        control: &Control::unlimited(),
        no_cache: true,
        no_fsync: false,
        source_freshness: SourceFreshness::Fresh,
    };
    for target in [
        "R6TriLaw.let_mixed_match",
        "R6TriLaw.view_arg_mixed_match",
        "R6TriLaw.rec_mix_guard",
    ] {
        assert_triage_joint_mus(&ctx_t, "s1", target, "o2", "o_ch");
    }

    // F2a: unused_view_arg must isolate all 11 varying 12-pair subtrees under max_enum_points=64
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
    let map_diff = format!(
        "archmap R6DiffMap using R6TriSch {{\n  origin o1 observed via runtime_observation @ \"r6d.rs:1\";\n  snapshot v1 by o1 {{\n{}\n  }}\n  snapshot v2 by o1 {{\n{}\n  }}\n}}\n",
        v1_lines.join("\n"),
        v2_lines.join("\n")
    );
    let mut ir_d = compile_inline(schema, law, &map_diff);
    ir_d.limits.max_enum_points = 64;
    let ctx_d = CompileCtx {
        ir: &ir_d,
        state_dir: None,
        control: &Control::unlimited(),
        no_cache: true,
        no_fsync: false,
        source_freshness: SourceFreshness::Fresh,
    };
    let (e_u, ev_u) = compile_and_run_diff(
        &ctx_d,
        &DiffRequest {
            mode: DiffMode::Snapshots,
            base_snapshot: Some("v1".to_owned()),
            target_snapshot: Some("v2".to_owned()),
            targets: vec!["R6TriLaw.unused_view_arg".to_owned()],
            ..DiffRequest::default()
        },
    )
    .unwrap();
    assert_eq!(e_u.verdict, Verdict::Established, "{e_u:?}");
    let cone_u = cone_strs(&ev_u);
    assert!(
        cone_u.iter().any(|s| s == "p1.unused") && cone_u.iter().any(|s| s == "ch1.k"),
        "unused_view_arg missing p1.unused/ch1.k: {cone_u:?}"
    );
    assert!(
        !cone_u.iter().any(|s| s == "p3.unused" || s == "ch3.k"),
        "unused_view_arg leaked unchanged p3/ch3: {cone_u:?}"
    );
}

#[test]
fn r7_f2_f3_f4_eq_implies_rhs_mixed_field_access_and_leading_none_list() {
    let schema = r#"
schema R7MixedSch version 1 {
  entity Parent "pa" {
    twin: Ref<Parent> "twin";
    tag: Z "tag";
    mode: Z "mode";
    cap1: Z "cap1";
  }
  entity Child "ch" {
    parent: Ref<Parent> "parent";
    tag: Z "tag";
    flag: Bool "flag";
    k: Z "k";
  }
}
"#;
    let law = r#"
law R7MixedLaw using R7MixedSch {
  view pick(c: Child, pr: Ref<Parent>): Ref<Parent> = if c.flag then pr else c.parent;
  view read_mode(x: Ref<Parent>): Z = x.mode;
  invariant required bin_eq_mixed(p: Parent) {
    forall c: Child . (p.mode == 1) == (if c.flag then (c.k <= p.cap1) else false)
  }
  invariant required implies_rhs_mixed(p: Parent) {
    forall c: Child . (c.tag == 1) implies (if c.flag then (p.mode == 1) else true)
  }
  invariant required mixed_field_if(p: Parent) {
    forall c: Child . if (if c.flag then p.twin else c.parent).mode == 1 then (p.cap1 >= 10) else true
  }
  invariant required mixed_field_let(p: Parent) {
    forall c: Child .
      let tgt = (if c.flag then p.twin else c.parent) in
      if tgt.mode == 1 then (p.cap1 >= 10) else true
  }
  invariant required mixed_field_view(p: Parent) {
    forall c: Child . if read_mode(pick(c, p.twin)) == 1 then (p.cap1 >= 10) else true
  }
  invariant required list_lit_leading_none(p: Parent) {
    forall c: Child .
      forall opt in [(none : Option<Child>), some(c)] .
        match opt {
          none => true;
          some(x) => (x.tag == p.tag) implies (x.k <= p.cap1);
        }
  }
  invariant required int_eq_isolation(p: Parent) {
    forall c: Child . (c.parent.tag == p.tag) implies (c.k == p.cap1)
  }
}
"#;
    let map_tri = r#"
archmap R7TriMap using R7MixedSch {
  origin o_base observed via runtime_observation @ "r7t.rs:1";
  origin o_ch observed via static_analysis @ "r7t.rs:2";
  origin o1 proposed via llm_candidate @ "r7t.rs:3";
  origin o2 proposed via llm_candidate @ "r7t.rs:4";

  snapshot s_eq by o_base {
    subject p1: Parent { twin = @s_eq/p1; tag = 1; cap1 = 10; }
    subject p2: Parent { twin = @s_eq/p2; tag = 2; mode = 0; cap1 = 0; }
    subject ch2: Child by o_ch { parent = @s_eq/p2; tag = 1; flag = false; k = 5; }
    candidate p1.mode = 0 by o1;
    candidate p1.mode = 1 by o2;
  }

  snapshot s_imp by o_base {
    subject p1: Parent { twin = @s_imp/p1; tag = 1; cap1 = 10; }
    subject p2: Parent { twin = @s_imp/p2; tag = 2; mode = 1; cap1 = 1000; }
    subject ch2: Child by o_ch { parent = @s_imp/p2; tag = 1; flag = true; k = 5; }
    candidate p1.mode = 0 by o1;
    candidate p1.mode = 1 by o2;
  }

  snapshot s_fld by o_base {
    subject p1: Parent { twin = @s_fld/p1; tag = 1; cap1 = 5; }
    subject p2: Parent { twin = @s_fld/p2; tag = 2; mode = 0; cap1 = 1000; }
    subject ch2: Child by o_ch { parent = @s_fld/p2; tag = 1; flag = true; k = 5; }
    candidate p1.mode = 0 by o1;
    candidate p1.mode = 1 by o2;
  }
}
"#;
    let ir_t = compile_inline(schema, law, map_tri);
    let ctx_t = CompileCtx {
        ir: &ir_t,
        state_dir: None,
        control: &Control::unlimited(),
        no_cache: true,
        no_fsync: false,
        source_freshness: SourceFreshness::Fresh,
    };
    assert_triage_joint_mus_excluding(
        &ctx_t,
        "s_eq",
        "R7MixedLaw.bin_eq_mixed",
        "o2",
        "o_ch",
        &["o1", "o_base"],
    );
    assert_triage_joint_mus_excluding(
        &ctx_t,
        "s_imp",
        "R7MixedLaw.implies_rhs_mixed",
        "o1",
        "o_ch",
        &["o2", "o_base"],
    );
    for target in [
        "R7MixedLaw.mixed_field_if",
        "R7MixedLaw.mixed_field_let",
        "R7MixedLaw.mixed_field_view",
    ] {
        assert_triage_joint_mus_excluding(&ctx_t, "s_fld", target, "o2", "o_ch", &["o1", "o_base"]);
    }

    // F4 ([none, some(c)]) + int_eq_isolation on 12-pair diff with max_enum_points=64
    let mut v1_lines = Vec::new();
    let mut v2_lines = Vec::new();
    for i in 1..=12 {
        let cap_before = if i == 3 { 4 } else { 5 };
        let cap_after = if i == 1 {
            20
        } else if i == 3 {
            4
        } else {
            6
        };
        let k_before = if i == 3 { 4 } else { 5 };
        let k_after = if i == 1 {
            20
        } else if i == 3 {
            4
        } else {
            6
        };
        v1_lines.push(format!(
            "    subject p{i}: Parent {{ twin = @v1/p{i}; tag = {i}; mode = 0; cap1 = {cap_before}; }}"
        ));
        v1_lines.push(format!(
            "    subject ch{i}: Child {{ parent = @v1/p{i}; tag = {i}; flag = true; k = {k_before}; }}"
        ));
        v2_lines.push(format!(
            "    subject p{i}: Parent {{ twin = @v2/p{i}; tag = {i}; mode = 0; cap1 = {cap_after}; }}"
        ));
        v2_lines.push(format!(
            "    subject ch{i}: Child {{ parent = @v2/p{i}; tag = {i}; flag = true; k = {k_after}; }}"
        ));
    }
    let map_diff = format!(
        "archmap R7DiffMap using R7MixedSch {{\n  origin o1 observed via runtime_observation @ \"r7d.rs:1\";\n  snapshot v1 by o1 {{\n{}\n  }}\n  snapshot v2 by o1 {{\n{}\n  }}\n}}\n",
        v1_lines.join("\n"),
        v2_lines.join("\n")
    );
    let mut ir_d = compile_inline(schema, law, &map_diff);
    ir_d.limits.max_enum_points = 64;
    let ctx_d = CompileCtx {
        ir: &ir_d,
        state_dir: None,
        control: &Control::unlimited(),
        no_cache: true,
        no_fsync: false,
        source_freshness: SourceFreshness::Fresh,
    };
    for target in [
        "R7MixedLaw.list_lit_leading_none",
        "R7MixedLaw.int_eq_isolation",
    ] {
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
            cone.iter().any(|s| s == "p1.cap1") && cone.iter().any(|s| s == "ch1.k"),
            "{target} missing p1.cap1 / ch1.k: {cone:?}"
        );
        assert!(
            !cone.iter().any(|s| s == "p3.cap1" || s == "ch3.k"),
            "{target} leaked unchanged p3/ch3: {cone:?}"
        );
    }
}

#[test]
fn r8_f2_f3_eager_binary_listcomp_and_top_level_mixed_view_soundness() {
    let schema = r#"
schema R8Sch version 1 {
  entity Parent "pa" {
    twin: Ref<Parent> "twin";
    mode: Z "mode";
    cap1: Z "cap1";
  }
  entity Child "ch" {
    parent: Ref<Parent> "parent";
    flag: Bool "flag";
    k: Z "k";
  }
}
"#;
    let law = r#"
law R8Law using R8Sch {
  view pick(c: Child, pr: Ref<Parent>): Ref<Parent> = if c.flag then pr else c.parent;
  view check_eq(x: Ref<Parent>, cap: Z): Bool = (x.mode == 1) implies (cap >= 10);
  view check_sum(x: Ref<Parent>, cap: Z): Bool = (x.mode + cap) >= 10;
  invariant required top_view_imp(p: Parent) {
    forall c: Child . check_eq(pick(c, p.twin), p.cap1)
  }
  invariant required top_view_sum(p: Parent) {
    forall c: Child . check_sum(pick(c, p.twin), p.cap1)
  }
  invariant required eager_le_if(p: Parent) {
    forall c: Child . p.mode <= (if c.flag then p.cap1 else 20)
  }
  invariant required eager_eq_listcomp(p: Parent) {
    forall c: Child . p.mode == sum([c.k * p.cap1 | x in [1] where c.flag])
  }
  invariant required eager_add_if_eq(p: Parent) {
    forall c: Child . (p.mode + (if c.flag then (c.k * p.cap1) else 0)) == 10
  }
}
"#;
    let map = r#"
archmap R8Map using R8Sch {
  origin o_base observed via runtime_observation @ "r8.rs:1";
  origin o_ch observed via static_analysis @ "r8.rs:2";
  origin o1 proposed via llm_candidate @ "r8.rs:3";
  origin o2 proposed via llm_candidate @ "r8.rs:4";

  snapshot s_view by o_base {
    subject p1: Parent { twin = @s_view/p1; cap1 = 5; }
    subject p2: Parent { twin = @s_view/p2; mode = 0; cap1 = 1000; }
    subject ch2: Child by o_ch { parent = @s_view/p2; flag = true; k = 5; }
    candidate p1.mode = 0 by o1;
    candidate p1.mode = 1 by o2;
  }

  snapshot s_le by o_base {
    subject p1: Parent { twin = @s_le/p1; cap1 = 10; }
    subject p2: Parent { twin = @s_le/p2; mode = 0; cap1 = 1000; }
    subject ch2: Child by o_ch { parent = @s_le/p2; flag = true; k = 5; }
    candidate p1.mode = 5 by o1;
    candidate p1.mode = 15 by o2;
  }

  snapshot s_comp by o_base {
    subject p1: Parent { twin = @s_comp/p1; cap1 = 1; }
    subject p2: Parent { twin = @s_comp/p2; mode = 0; cap1 = 0; }
    subject ch2: Child by o_ch { parent = @s_comp/p2; flag = false; k = 10; }
    candidate p1.mode = 0 by o1;
    candidate p1.mode = 10 by o2;
  }

  snapshot s_add by o_base {
    subject p1: Parent { twin = @s_add/p1; cap1 = 1; }
    subject p2: Parent { twin = @s_add/p2; mode = 10; cap1 = 0; }
    subject ch2: Child by o_ch { parent = @s_add/p2; flag = false; k = 5; }
    candidate p1.mode = 10 by o1;
    candidate p1.mode = 5 by o2;
  }

  snapshot v1 by o_base {
    subject p1: Parent { twin = @v1/p1; mode = 10; cap1 = 0; }
    subject p2: Parent { twin = @v1/p2; mode = 10; cap1 = 10; }
    subject ch2: Child { parent = @v1/p2; flag = true; k = 5; }
  }
  snapshot v2 by o_base {
    subject p1: Parent { twin = @v2/p1; mode = 0; cap1 = 10; }
    subject p2: Parent { twin = @v2/p2; mode = 10; cap1 = 10; }
    subject ch2: Child { parent = @v2/p2; flag = true; k = 5; }
  }
  snapshot v_le_1 by o_base {
    subject p1: Parent { twin = @v_le_1/p1; mode = 5; cap1 = 10; }
    subject p2: Parent { twin = @v_le_1/p2; mode = 0; cap1 = 10; }
    subject ch2: Child { parent = @v_le_1/p2; flag = true; k = 5; }
  }
  snapshot v_le_2 by o_base {
    subject p1: Parent { twin = @v_le_2/p1; mode = 15; cap1 = 20; }
    subject p2: Parent { twin = @v_le_2/p2; mode = 0; cap1 = 10; }
    subject ch2: Child { parent = @v_le_2/p2; flag = true; k = 5; }
  }
  snapshot v_comp_1 by o_base {
    subject p1: Parent { twin = @v_comp_1/p1; mode = 10; cap1 = 1; }
    subject p2: Parent { twin = @v_comp_1/p2; mode = 0; cap1 = 0; }
    subject ch2: Child { parent = @v_comp_1/p2; flag = true; k = 10; }
  }
  snapshot v_comp_2 by o_base {
    subject p1: Parent { twin = @v_comp_2/p1; mode = 20; cap1 = 2; }
    subject p2: Parent { twin = @v_comp_2/p2; mode = 0; cap1 = 0; }
    subject ch2: Child { parent = @v_comp_2/p2; flag = true; k = 10; }
  }
  snapshot v_add_1 by o_base {
    subject p1: Parent { twin = @v_add_1/p1; mode = 5; cap1 = 1; }
    subject p2: Parent { twin = @v_add_1/p2; mode = 10; cap1 = 0; }
    subject ch2: Child { parent = @v_add_1/p2; flag = true; k = 5; }
  }
  snapshot v_add_2 by o_base {
    subject p1: Parent { twin = @v_add_2/p1; mode = 0; cap1 = 2; }
    subject p2: Parent { twin = @v_add_2/p2; mode = 10; cap1 = 0; }
    subject ch2: Child { parent = @v_add_2/p2; flag = true; k = 5; }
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

    for (snap, target) in [
        ("s_view", "R8Law.top_view_imp"),
        ("s_le", "R8Law.eager_le_if"),
        ("s_comp", "R8Law.eager_eq_listcomp"),
        ("s_add", "R8Law.eager_add_if_eq"),
    ] {
        assert_triage_joint_mus_excluding(&ctx, snap, target, "o2", "o_ch", &["o1", "o_base"]);
    }

    for (base, tgt, target) in [
        ("v1", "v2", "R8Law.top_view_sum"),
        ("v_le_1", "v_le_2", "R8Law.eager_le_if"),
        ("v_comp_1", "v_comp_2", "R8Law.eager_eq_listcomp"),
        ("v_add_1", "v_add_2", "R8Law.eager_add_if_eq"),
    ] {
        let (e_diff, ev_diff) = compile_and_run_diff(
            &ctx,
            &DiffRequest {
                mode: DiffMode::Snapshots,
                base_snapshot: Some(base.to_owned()),
                target_snapshot: Some(tgt.to_owned()),
                targets: vec![target.to_owned()],
                ..DiffRequest::default()
            },
        )
        .unwrap();
        assert_eq!(e_diff.verdict, Verdict::Established, "{target}: {e_diff:?}");
        let cone = cone_strs(&ev_diff);
        assert!(
            cone.iter().any(|s| s == "ch2.flag"),
            "{target} dropped unchanged ch2.flag from invalidation_cone: {cone:?}"
        );
    }
}

#[test]
fn r9_f1_view_scc_reuse_and_bin_in_non_positive_quant_soundness() {
    let schema = r#"
schema R9Sch version 1 {
  entity Parent "pa" {
    mode: Z "mode";
    cap: Z "cap";
  }
  entity Child "ch" {
    parent: Ref<Parent> "parent";
    flag: Bool "flag";
    k: Z "k";
  }
}
"#;
    let law = r#"
law R9Law using R9Sch {
  view v_b(x: Parent): Bool = forall c: Child . if c.flag then (c.k <= x.cap) else true;
  view v_a(p: Parent): Bool = if p.mode == 1 then v_b(p) else (not v_b(p));
  invariant required bad_view_reuse(p: Parent) {
    v_a(p)
  }
  invariant required bin_in_quant(p: Parent) {
    (forall c: Child . if c.flag then (c.k <= p.cap) else true) in [false]
  }
}
"#;
    let map = r#"
archmap R9Map using R9Sch {
  origin o_base observed via runtime_observation @ "r9.rs:1";
  origin o_ch observed via static_analysis @ "r9.rs:2";
  origin o1 proposed via llm_candidate @ "r9.rs:3";
  origin o2 proposed via llm_candidate @ "r9.rs:4";

  snapshot s_reuse by o_base {
    subject p1: Parent { cap = 5; }
    subject p2: Parent { mode = 1; cap = 100; }
    subject ch1: Child { parent = @s_reuse/p1; flag = true; k = 3; }
    subject ch2: Child by o_ch { parent = @s_reuse/p2; flag = true; k = 10; }
    candidate p1.mode = 0 by o1;
    candidate p1.mode = 1 by o2;
  }

  snapshot s_in by o_base {
    subject p1: Parent { mode = 0; }
    subject p2: Parent { mode = 0; cap = 0; }
    subject ch1: Child { parent = @s_in/p1; flag = true; k = 8; }
    subject ch2: Child by o_ch { parent = @s_in/p2; flag = false; k = 10; }
    candidate p1.cap = 5 by o1;
    candidate p1.cap = 9 by o2;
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
    assert_triage_joint_mus_excluding(
        &ctx,
        "s_reuse",
        "R9Law.bad_view_reuse",
        "o2",
        "o_ch",
        &["o1", "o_base"],
    );
    assert_triage_joint_mus_excluding(
        &ctx,
        "s_in",
        "R9Law.bin_in_quant",
        "o2",
        "o_ch",
        &["o1", "o_base"],
    );
}
