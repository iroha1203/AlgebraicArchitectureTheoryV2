//! Stage B-4 `$tool-review` Rerun 8 指摘（F-1a/b/c, F-2, F-3, F-4, F-5）の回帰テスト。

use archsig_common::control::Control;
use archsig_compiler::shigure_bridge::CompileCtx;
use archsig_compiler::{
    DiffMode, DiffRequest, PlanObsMode, PlanObsRequest, TriageRequest, compile_and_run_diff,
    compile_and_run_plan_obs, compile_and_run_triage,
};
use archsig_ir::{Severity, SourceFreshness, UnifiedIr, Verdict, WireJson};
use archsig_lang::check::check_bundle;
use archsig_lang::parser::{
    archmap::parse_archmap_file, law::parse_law_file, schema::parse_schema_file,
    workspace::parse_workspace_file,
};
use archsig_lang::span::SourceFile;

fn compile_inline(schema: &str, law: &str, map: &str) -> UnifiedIr {
    let ws = "workspace R8 {\n  root \".\";\n  schemas [\"a.atoms\"];\n  laws [\"a.law\"];\n  maps [\"a.archmap\"];\n}\n".to_owned();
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

fn mk_ctx<'a>(ir: &'a UnifiedIr, control: &'a Control) -> CompileCtx<'a> {
    CompileCtx {
        ir,
        state_dir: None,
        control,
        no_cache: true,
        no_fsync: false,
        source_freshness: SourceFreshness::Fresh,
    }
}

#[test]
fn rerun8_f1abc_triage_same_invariant_multi_subject_strong_kleene_and_when_false() {
    let schema = r#"
schema R8F1Sch version 1 {
  entity Pair "pr" {
    active: Bool "active";
    m: Z "m";
    a: Z "a";
    b: Z "b";
  }
}
"#;
    let law = r#"
law R8F1Law using R8F1Sch {
  invariant required eq_ab(p: Pair) {
    p.a == p.b
  }
  invariant required conj_strong(p: Pair) {
    p.m >= 0 and p.a == p.b
  }
  invariant required guarded_miss(p: Pair)
    when p.active == true
  {
    p.m >= 0
  }
}
"#;
    let map = r#"
archmap R8F1Map using R8F1Sch {
  origin o1 observed via runtime_observation @ "r8f1.rs:10";

  // F-1a: 同一不変条件 eq_ab に対し p1 が違反、p2 は b=missing
  snapshot s_f1a by o1 {
    subject p1: Pair { active = true; m = 0; a = 1; b = 2; }
    subject p2: Pair { active = true; m = 0; a = 1; b = missing; }
  }

  // F-1b: 同一主体の strong Kleene: p.m >= 0 and p.a == p.b で m=missing, a=1, b=2
  snapshot s_f1b by o1 {
    subject p1: Pair { active = true; m = missing; a = 1; b = 2; }
  }

  // F-1c: when ガード不成立 (active=false) かつ本文フィールド m=missing -> Established
  snapshot s_f1c by o1 {
    subject p1: Pair { active = false; m = missing; a = 1; b = 1; }
  }
}
"#;
    let ir = compile_inline(schema, law, map);
    let ctrl = Control::unlimited();
    let ctx = mk_ctx(&ir, &ctrl);

    // F-1a: p1 違反により Refuted (Blocking finding あり)
    let (e_1a, _) = compile_and_run_triage(
        &ctx,
        &TriageRequest {
            snapshot: Some("s_f1a".to_owned()),
            targets: vec!["R8F1Law.eq_ab".to_owned()],
            ..TriageRequest::default()
        },
    )
    .unwrap();
    assert_eq!(e_1a.verdict, Verdict::Refuted, "{e_1a:?}");
    assert!(
        e_1a.findings
            .iter()
            .any(|f| f.severity == Severity::Blocking),
        "{:?}",
        e_1a.findings
    );

    // F-1b: strong Kleene で Refuted
    let (e_1b, _) = compile_and_run_triage(
        &ctx,
        &TriageRequest {
            snapshot: Some("s_f1b".to_owned()),
            targets: vec!["R8F1Law.conj_strong".to_owned()],
            ..TriageRequest::default()
        },
    )
    .unwrap();
    assert_eq!(e_1b.verdict, Verdict::Refuted, "{e_1b:?}");
    assert!(
        e_1b.findings
            .iter()
            .any(|f| f.severity == Severity::Blocking),
        "{:?}",
        e_1b.findings
    );

    // F-1c: when==false なら本文の missing に触れず Established・missing_slots 空
    let (e_1c, _) = compile_and_run_triage(
        &ctx,
        &TriageRequest {
            snapshot: Some("s_f1c".to_owned()),
            targets: vec!["R8F1Law.guarded_miss".to_owned()],
            ..TriageRequest::default()
        },
    )
    .unwrap();
    assert_eq!(e_1c.verdict, Verdict::Established, "{e_1c:?}");
    assert!(e_1c.missing_slots.is_empty(), "{:?}", e_1c.missing_slots);
}

#[test]
fn rerun8_f2_diff_removed_nonlinear_violation_and_untouched_subject_isolation() {
    let schema = r#"
schema R8F2Sch version 1 {
  entity Ledger "led" {
    x: Z "x";
  }
}
"#;
    let law = r#"
law R8F2Law using R8F2Sch {
  // 不等式（線形等式でないため AllowedTuples 経由）
  invariant required nonneg(l: Ledger) {
    l.x >= 0
  }
}
"#;
    let map = r#"
archmap R8F2Map using R8F2Sch {
  origin o1 observed via runtime_observation @ "r8f2.rs:10";

  // F-2a: l1 が x = -1 で違反、l2 は適法。after で l1 を削除 -> before_consistent=false, after_consistent=true
  snapshot v_bad by o1 {
    subject l1: Ledger { x = -1; }
    subject l2: Ledger { x = 1; }
  }
  snapshot v_removed extends v_bad by o1 {
    remove subject l1;
  }

  // F-2b: l1 を据え置き l2 のみ追加 -> invalidation_cone / delta に無関係な l1.x が巻き込まれない
  snapshot v_base by o1 {
    subject l1: Ledger { x = 1; }
  }
  snapshot v_added extends v_base by o1 {
    subject l2: Ledger { x = 2; }
  }
}
"#;
    let ir = compile_inline(schema, law, map);
    let ctrl = Control::unlimited();
    let ctx = mk_ctx(&ir, &ctrl);

    let (e_rem, ev_rem) = compile_and_run_diff(
        &ctx,
        &DiffRequest {
            mode: DiffMode::Snapshots,
            base_snapshot: Some("v_bad".to_owned()),
            target_snapshot: Some("v_removed".to_owned()),
            ..DiffRequest::default()
        },
    )
    .unwrap();
    assert_eq!(e_rem.verdict, Verdict::Established, "{e_rem:?}");
    let rev_rem = ev_rem.certificates["revision"].as_obj("revision").unwrap();
    assert_eq!(
        rev_rem.get("before_consistent"),
        Some(&WireJson::Bool(false)),
        "{rev_rem:?}"
    );
    assert_eq!(
        rev_rem.get("after_consistent"),
        Some(&WireJson::Bool(true)),
        "{rev_rem:?}"
    );

    let (e_add, ev_add) = compile_and_run_diff(
        &ctx,
        &DiffRequest {
            mode: DiffMode::Snapshots,
            base_snapshot: Some("v_base".to_owned()),
            target_snapshot: Some("v_added".to_owned()),
            ..DiffRequest::default()
        },
    )
    .unwrap();
    assert_eq!(e_add.verdict, Verdict::Established, "{e_add:?}");
    let rev_add = ev_add.certificates["revision"].as_obj("revision").unwrap();
    let delta_coords = rev_add
        .get("delta_coords")
        .and_then(|v| v.as_arr("delta_coords").ok())
        .expect("delta_coords array");
    let cone_coords = rev_add
        .get("invalidation_cone")
        .and_then(|v| v.as_arr("invalidation_cone").ok())
        .expect("invalidation_cone array");
    let outside_coords = rev_add
        .get("outside_cone_coords")
        .and_then(|v| v.as_arr("outside_cone_coords").ok())
        .expect("outside_cone_coords array");
    let l1 = WireJson::Str("l1.x".to_owned());
    let l2 = WireJson::Str("l2.x".to_owned());
    assert!(delta_coords.contains(&l2), "{rev_add:?}");
    assert!(cone_coords.contains(&l2), "{rev_add:?}");
    assert!(
        !delta_coords.contains(&l1) && !cone_coords.contains(&l1),
        "untouched l1.x must not be pulled into delta/invalidation_cone: {rev_add:?}"
    );
    assert!(outside_coords.contains(&l1), "{rev_add:?}");
}

#[test]
fn rerun8_f3_triage_z_fractional_observe_cost_preserved() {
    let schema = r#"
schema R8F3Sch version 1 {
  entity Node "nd" {
    a: Z "a";
    b: Z "b";
  }
}
"#;
    let law = r#"
law R8F3Law using R8F3Sch {
  expose obs(n: Node) {
    reads n.a, n.b;
    observe_cost n.a = 3/2;
    observe_cost n.b = 10;
  }
  invariant required eq_ab(n: Node) {
    n.a == n.b
  }
}
"#;
    let map = r#"
archmap R8F3Map using R8F3Sch {
  origin obs_o observed via runtime_observation @ "r8f3_obs.rs:5";
  origin llm_c proposed via llm_candidate @ "r8f3_cand.rs:12";
  origin llm_other proposed via llm_candidate @ "r8f3_other.rs:20";
  snapshot s1 by obs_o {
    subject n1: Node { a = missing; b = 4; }
    candidate n1.a = 4 by llm_c;
    candidate n1.a = 99 by llm_other;
  }
}
"#;
    let ir = compile_inline(schema, law, map);
    let ctrl = Control::unlimited();
    let ctx = mk_ctx(&ir, &ctrl);

    let (env, _) = compile_and_run_triage(
        &ctx,
        &TriageRequest {
            snapshot: Some("s1".to_owned()),
            ..TriageRequest::default()
        },
    )
    .unwrap();
    let min_sup = env
        .candidates
        .iter()
        .find(|c| c.kind == "minimal_support")
        .expect("expected minimal_support candidate");
    assert_eq!(min_sup.cost.as_deref(), Some("3/2"), "{min_sup:?}");
}

#[test]
fn rerun8_f4_check_fibers_rejects_guarded_expose() {
    let schema = r#"
schema R8F4Sch version 1 {
  entity Svc "svc" {
    active: Bool "active";
    x: Z "x";
    ok: Bool "ok";
  }
}
"#;
    let law = r#"
law R8F4Law using R8F4Sch {
  expose ex_guarded(s: Svc)
    when s.active == true
  {
    reads s.x;
  }
  invariant required svc_ok(s: Svc) {
    s.ok == true
  }
}
"#;
    let map = r#"
archmap R8F4Map using R8F4Sch {
  origin o1 observed via runtime_observation @ "r8f4.rs:10";
  snapshot s1 by o1 {
    subject svc1: Svc { active = true; x = 1; ok = true; }
  }
}
"#;
    let ir = compile_inline(schema, law, map);
    let ctrl = Control::unlimited();
    let ctx = mk_ctx(&ir, &ctrl);

    let (env, _) = compile_and_run_plan_obs(
        &ctx,
        &PlanObsRequest {
            mode: PlanObsMode::CheckFibers,
            snapshot: Some("s1".to_owned()),
            targets: vec!["R8F4Law.svc_ok".to_owned()],
            exposes: vec!["R8F4Law.ex_guarded".to_owned()],
            ..PlanObsRequest::default()
        },
    )
    .unwrap();
    assert_eq!(env.verdict, Verdict::Undetermined, "{env:?}");
    assert_eq!(env.exit_code, 2);
    assert!(
        env.findings
            .iter()
            .any(|f| f.code == "applicability_condition_not_met"),
        "{:?}",
        env.findings
    );
}

#[test]
fn rerun8_f5_plan_obs_interp_refuted_emits_blocking_finding() {
    let schema = r#"
schema R8F5Sch version 1 {
  entity Svc "svc" {
    x: Z "x";
  }
}
"#;
    let law = r#"
law R8F5Law using R8F5Sch {
  invariant required x_pos(s: Svc) {
    s.x == 1
  }
}
"#;
    let map = r#"
archmap R8F5Map using R8F5Sch {
  origin o1 observed via runtime_observation @ "r8f5.rs:10";
  snapshot s1 by o1 {
    subject sv1: Svc { x = missing; }
  }
  interpretation i1 on s1 {
    branch b_good where true by o1 {
      sv1.x = 1;
    }
    branch b_bad where true by o1 {
      sv1.x = 2;
    }
  }
}
"#;
    let ir = compile_inline(schema, law, map);
    let ctrl = Control::unlimited();
    let ctx = mk_ctx(&ir, &ctrl);

    let (env, _) = compile_and_run_plan_obs(
        &ctx,
        &PlanObsRequest {
            mode: PlanObsMode::Interpretation,
            interpretation: Some("i1".to_owned()),
            ..PlanObsRequest::default()
        },
    )
    .unwrap();
    assert_eq!(env.verdict, Verdict::Refuted, "{env:?}");
    assert!(
        env.findings
            .iter()
            .any(|f| f.severity == Severity::Blocking),
        "expected Blocking finding when plan-obs --interpretation is Refuted: {:?}",
        env.findings
    );
}

#[test]
fn rerun9_f1_cross_entity_1param_triage_and_diff() {
    let schema = r#"
schema R9F1Sch version 1 {
  entity Child "ch" {
    k: Z "k";
  }
  entity Parent "pa" {
    child_ref: Ref<Child> "child_ref";
    cap: Z "cap";
  }
}
"#;
    let law = r#"
law R9F1Law using R9F1Sch {
  invariant required ok(p: Parent) {
    p.child_ref.k <= p.cap
  }
}
"#;
    let map = r#"
archmap R9F1Map using R9F1Sch {
  origin o1 observed via runtime_observation @ "r9f1.rs:10";

  snapshot v_bad by o1 {
    subject ch1: Child { k = 10; }
    subject p1: Parent { child_ref = @v_bad/ch1; cap = 5; }
  }
  snapshot v_ok by o1 {
    subject ch1: Child { k = 3; }
    subject p1: Parent { child_ref = @v_ok/ch1; cap = 5; }
  }
}
"#;
    let ir = compile_inline(schema, law, map);
    let ctrl = Control::unlimited();
    let ctx = mk_ctx(&ir, &ctrl);

    let (t_bad, _) = compile_and_run_triage(
        &ctx,
        &TriageRequest {
            snapshot: Some("v_bad".to_owned()),
            targets: vec!["R9F1Law.ok".to_owned()],
            ..TriageRequest::default()
        },
    )
    .unwrap();
    assert_eq!(t_bad.verdict, Verdict::Refuted, "{t_bad:?}");
    assert_eq!(t_bad.exit_code, 1);

    let (t_ok, _) = compile_and_run_triage(
        &ctx,
        &TriageRequest {
            snapshot: Some("v_ok".to_owned()),
            targets: vec!["R9F1Law.ok".to_owned()],
            ..TriageRequest::default()
        },
    )
    .unwrap();
    assert_eq!(t_ok.verdict, Verdict::Established, "{t_ok:?}");

    let (d_env, d_ev) = compile_and_run_diff(
        &ctx,
        &DiffRequest {
            mode: DiffMode::Snapshots,
            base_snapshot: Some("v_bad".to_owned()),
            target_snapshot: Some("v_ok".to_owned()),
            targets: vec!["R9F1Law.ok".to_owned()],
            ..DiffRequest::default()
        },
    )
    .unwrap();
    assert_eq!(d_env.verdict, Verdict::Established, "{d_env:?}");
    let rev = d_ev.certificates["revision"].as_obj("revision").unwrap();
    assert_eq!(
        rev.get("before_consistent"),
        Some(&WireJson::Bool(false)),
        "{rev:?}"
    );
    assert_eq!(
        rev.get("after_consistent"),
        Some(&WireJson::Bool(true)),
        "{rev:?}"
    );
    let delta_coords = rev
        .get("delta_coords")
        .and_then(|v| v.as_arr("delta_coords").ok())
        .expect("delta_coords");
    assert!(
        delta_coords.contains(&WireJson::Str("ch1.k".to_owned())),
        "{rev:?}"
    );
}

#[test]
fn rerun9_f2_triage_strong_kleene_refutation_with_candidate_and_missing() {
    let schema = r#"
schema R9F2Sch version 1 {
  entity Pair "pr" {
    m: Z "m";
    a: Z "a";
    b: Z "b";
  }
}
"#;
    let law = r#"
law R9F2Law using R9F2Sch {
  invariant required conj(p: Pair) {
    p.m >= 0 and p.a == p.b
  }
}
"#;
    let map = r#"
archmap R9F2Map using R9F2Sch {
  origin o1 observed via runtime_observation @ "r9f2_obs.rs:10";
  origin llm proposed via llm_candidate @ "r9f2_cand.rs:20";

  snapshot s1 by o1 {
    subject p1: Pair { m = missing; a = 1; b = missing; }
    candidate p1.b = 2 by llm;
  }
}
"#;
    let ir = compile_inline(schema, law, map);
    let ctrl = Control::unlimited();
    let ctx = mk_ctx(&ir, &ctrl);

    let (env, _) = compile_and_run_triage(
        &ctx,
        &TriageRequest {
            snapshot: Some("s1".to_owned()),
            targets: vec!["R9F2Law.conj".to_owned()],
            ..TriageRequest::default()
        },
    )
    .unwrap();
    assert_eq!(env.verdict, Verdict::Refuted, "{env:?}");
    assert_eq!(env.exit_code, 1);
    assert!(
        env.findings
            .iter()
            .any(|f| f.severity == Severity::Blocking),
        "{:?}",
        env.findings
    );
    assert!(
        !env.missing_slots.iter().any(|ms| ms.field == "b"),
        "candidate-covered field `b` must not appear in missing_slots: {:?}",
        env.missing_slots
    );
}

#[test]
fn rerun9_f3_diff_after_when_false_with_missing_field_established() {
    let schema = r#"
schema R9F3Sch version 1 {
  entity Ledger "led" {
    active: Bool "active";
    x: Z "x";
    m: Z "m";
  }
}
"#;
    let law = r#"
law R9F3Law using R9F3Sch {
  invariant required guarded(l: Ledger)
    when l.active == true
  {
    l.x >= 0 and l.m >= 0
  }
}
"#;
    let map = r#"
archmap R9F3Map using R9F3Sch {
  origin o1 observed via runtime_observation @ "r9f3.rs:10";

  snapshot v1 by o1 {
    subject l1: Ledger { active = true; x = 1; m = missing; }
  }
  snapshot v2 by o1 {
    subject l1: Ledger { active = false; x = 1; m = missing; }
  }
}
"#;
    let ir = compile_inline(schema, law, map);
    let ctrl = Control::unlimited();
    let ctx = mk_ctx(&ir, &ctrl);

    let (d_to_false, _) = compile_and_run_diff(
        &ctx,
        &DiffRequest {
            mode: DiffMode::Snapshots,
            base_snapshot: Some("v1".to_owned()),
            target_snapshot: Some("v2".to_owned()),
            targets: vec!["R9F3Law.guarded".to_owned()],
            ..DiffRequest::default()
        },
    )
    .unwrap();
    assert_eq!(d_to_false.verdict, Verdict::Established, "{d_to_false:?}");
    assert_eq!(d_to_false.exit_code, 0);

    // 逆向き（after が active=true かつ m=missing）は引き続き fail-closed Undetermined
    let (d_to_true, _) = compile_and_run_diff(
        &ctx,
        &DiffRequest {
            mode: DiffMode::Snapshots,
            base_snapshot: Some("v2".to_owned()),
            target_snapshot: Some("v1".to_owned()),
            targets: vec!["R9F3Law.guarded".to_owned()],
            ..DiffRequest::default()
        },
    )
    .unwrap();
    assert_eq!(d_to_true.verdict, Verdict::Undetermined, "{d_to_true:?}");
    assert_eq!(d_to_true.exit_code, 2);
}

#[test]
fn rerun9_f4_triage_aliases_compound_expose_reads_and_guarded_expose() {
    let schema = r#"
schema R9F4Sch version 1 {
  entity Svc "svc" {
    a: Z "a";
    b: Z "b";
  }
}
"#;
    let law = r#"
law R9F4Law using R9F4Sch {
  expose sum_only(s: Svc) {
    reads s.a + s.b;
  }
  expose guarded_ex(s: Svc)
    when s.a > 0
  {
    reads s.b;
  }
}
"#;
    let map = r#"
archmap R9F4Map using R9F4Sch {
  origin o1 observed via runtime_observation @ "r9f4.rs:10";
  origin llm proposed via llm_candidate @ "r9f4.rs:20";

  snapshot s_same_sum by o1 {
    subject s1: Svc { a = 1; b = 4; }
    subject s2: Svc { a = 2; b = 3; }
    candidate alias s1 == s2 by llm;
  }
  snapshot s_diff_sum by o1 {
    subject s1: Svc { a = 1; b = 4; }
    subject s2: Svc { a = 2; b = 4; }
    candidate alias s1 == s2 by llm;
  }
}
"#;
    let ir = compile_inline(schema, law, map);
    let ctrl = Control::unlimited();
    let ctx = mk_ctx(&ir, &ctrl);

    let (e_eq, _) = compile_and_run_triage(
        &ctx,
        &TriageRequest {
            snapshot: Some("s_same_sum".to_owned()),
            aliases: true,
            exposes: vec!["R9F4Law.sum_only".to_owned()],
            ..TriageRequest::default()
        },
    )
    .unwrap();
    assert_eq!(e_eq.verdict, Verdict::Established, "{e_eq:?}");

    let (e_neq, _) = compile_and_run_triage(
        &ctx,
        &TriageRequest {
            snapshot: Some("s_diff_sum".to_owned()),
            aliases: true,
            exposes: vec!["R9F4Law.sum_only".to_owned()],
            ..TriageRequest::default()
        },
    )
    .unwrap();
    assert_eq!(e_neq.verdict, Verdict::Refuted, "{e_neq:?}");

    let (e_guard, _) = compile_and_run_triage(
        &ctx,
        &TriageRequest {
            snapshot: Some("s_same_sum".to_owned()),
            aliases: true,
            exposes: vec!["R9F4Law.guarded_ex".to_owned()],
            ..TriageRequest::default()
        },
    )
    .unwrap();
    assert_eq!(e_guard.verdict, Verdict::Undetermined, "{e_guard:?}");
    assert_eq!(e_guard.exit_code, 2);
}

#[test]
fn rerun9_f5_observe_cost_does_not_leak_across_entities() {
    let schema = r#"
schema R9F5Sch version 1 {
  entity Alpha "alpha" {
    x: Z "x";
  }
  entity Beta "beta" {
    x: Z "x";
    y: Z "y";
  }
}
"#;
    let law = r#"
law R9F5Law using R9F5Sch {
  expose ex_a(a: Alpha) {
    reads a.x;
    observe_cost a.x = 10;
  }
  invariant required beta_eq(b: Beta) {
    b.x == b.y
  }
}
"#;
    let map = r#"
archmap R9F5Map using R9F5Sch {
  origin obs_o observed via runtime_observation @ "r9f5_obs.rs:5";
  origin c1 proposed via llm_candidate @ "r9f5_c1.rs:10";
  origin c2 proposed via llm_candidate @ "r9f5_c2.rs:15";

  snapshot s_beta by obs_o {
    subject b1: Beta { x = missing; y = 4; }
    candidate b1.x = 4 by c1;
    candidate b1.x = 99 by c2;
  }
}
"#;
    let ir = compile_inline(schema, law, map);
    let ctrl = Control::unlimited();
    let ctx = mk_ctx(&ir, &ctrl);

    let (env, _) = compile_and_run_triage(
        &ctx,
        &TriageRequest {
            snapshot: Some("s_beta".to_owned()),
            targets: vec!["R9F5Law.beta_eq".to_owned()],
            ..TriageRequest::default()
        },
    )
    .unwrap();
    let min_sup = env
        .candidates
        .iter()
        .find(|c| c.kind == "minimal_support")
        .expect("expected minimal_support candidate");
    assert_eq!(min_sup.cost.as_deref(), Some("1"), "{min_sup:?}");
}

#[test]
fn rerun10_f1_1param_quantified_reverse_ref_triage_and_diff() {
    let schema = r#"
schema R10F1Sch version 1 {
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
law R10F1Law using R10F1Sch {
  invariant required children_ok(p: Parent) {
    forall c: Child . (c.parent.tag == p.tag) implies (c.k <= p.cap)
  }
}
"#;
    let map = r#"
archmap R10F1Map using R10F1Sch {
  origin o1 observed via runtime_observation @ "r10f1_obs.rs:10";
  origin llm proposed via llm_candidate @ "r10f1_llm.rs:20";

  snapshot s_cand_viol by o1 {
    subject p1: Parent { tag = 1; cap = 5; }
    subject ch1: Child { parent = @s_cand_viol/p1; k = missing; }
    candidate ch1.k = 100 by llm;
  }

  snapshot v1 by o1 {
    subject p1: Parent { tag = 1; cap = 5; }
    subject ch1: Child { parent = @v1/p1; k = 3; }
  }
  snapshot v2 by o1 {
    subject p1: Parent { tag = 1; cap = 5; }
    subject ch1: Child { parent = @v2/p1; k = 4; }
  }
}
"#;
    let ir = compile_inline(schema, law, map);
    let ctrl = Control::unlimited();
    let ctx = mk_ctx(&ir, &ctrl);

    let (t_bad, _) = compile_and_run_triage(
        &ctx,
        &TriageRequest {
            snapshot: Some("s_cand_viol".to_owned()),
            targets: vec!["R10F1Law.children_ok".to_owned()],
            ..TriageRequest::default()
        },
    )
    .unwrap();
    assert_eq!(t_bad.verdict, Verdict::Refuted, "{t_bad:?}");
    assert_eq!(t_bad.exit_code, 1);

    let (d_env, d_ev) = compile_and_run_diff(
        &ctx,
        &DiffRequest {
            mode: DiffMode::Snapshots,
            base_snapshot: Some("v1".to_owned()),
            target_snapshot: Some("v2".to_owned()),
            targets: vec!["R10F1Law.children_ok".to_owned()],
            ..DiffRequest::default()
        },
    )
    .unwrap();
    assert_eq!(d_env.verdict, Verdict::Established, "{d_env:?}");
    let rev = d_ev.certificates["revision"].as_obj("revision").unwrap();
    let cone_coords = rev
        .get("invalidation_cone")
        .and_then(|v| v.as_arr("invalidation_cone").ok())
        .expect("invalidation_cone");
    assert!(
        cone_coords.contains(&WireJson::Str("ch1.k".to_owned()))
            && cone_coords.contains(&WireJson::Str("p1.cap".to_owned())),
        "coupled p1.cap and ch1.k must both be in invalidation_cone: {rev:?}"
    );
}

#[test]
fn rerun10_f2_triage_aliases_multiple_compound_reads_clauses() {
    let schema = r#"
schema R10F2Sch version 1 {
  entity Svc "svc" {
    a: Z "a";
    b: Z "b";
  }
}
"#;
    let law = r#"
law R10F2Law using R10F2Sch {
  expose stats(s: Svc) {
    reads s.a + s.b;
    reads s.a - s.b;
  }
}
"#;
    let map = r#"
archmap R10F2Map using R10F2Sch {
  origin o1 observed via runtime_observation @ "r10f2.rs:10";
  origin llm proposed via llm_candidate @ "r10f2.rs:20";

  snapshot s_diff by o1 {
    subject s1: Svc { a = 3; b = 2; }
    subject s2: Svc { a = 4; b = 1; }
    candidate alias s1 == s2 by llm;
  }
  snapshot s_eq by o1 {
    subject s1: Svc { a = 3; b = 2; }
    subject s2: Svc { a = 3; b = 2; }
    candidate alias s1 == s2 by llm;
  }
}
"#;
    let ir = compile_inline(schema, law, map);
    let ctrl = Control::unlimited();
    let ctx = mk_ctx(&ir, &ctrl);

    let (e_diff, _) = compile_and_run_triage(
        &ctx,
        &TriageRequest {
            snapshot: Some("s_diff".to_owned()),
            aliases: true,
            exposes: vec!["R10F2Law.stats".to_owned()],
            ..TriageRequest::default()
        },
    )
    .unwrap();
    assert_eq!(e_diff.verdict, Verdict::Refuted, "{e_diff:?}");
    assert_eq!(e_diff.exit_code, 1);

    let (e_eq, _) = compile_and_run_triage(
        &ctx,
        &TriageRequest {
            snapshot: Some("s_eq".to_owned()),
            aliases: true,
            exposes: vec!["R10F2Law.stats".to_owned()],
            ..TriageRequest::default()
        },
    )
    .unwrap();
    assert_eq!(e_eq.verdict, Verdict::Established, "{e_eq:?}");
    assert_eq!(e_eq.exit_code, 0);
}
