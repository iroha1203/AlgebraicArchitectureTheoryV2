//! Stage B-4 `$tool-review` Rerun 1 回帰テスト（Findings 1–7 全件）。

use archsig_common::control::Control;
use archsig_compiler::shigure_bridge::{CompileCtx, default_next_actions_for_undetermined};
use archsig_compiler::{
    DiffMode, DiffRequest, PlanObsMode, PlanObsRequest, TriageRequest, compile_and_run_diff,
    compile_and_run_plan_obs, compile_and_run_triage,
};
use archsig_ir::{
    FindingKind, InterruptKind, NextAction, SourceFreshness, UndeterminedCode, UnifiedIr, Verdict,
};
use archsig_lang::check::check_bundle;
use archsig_lang::parser::{
    archmap::parse_archmap_file, law::parse_law_file, schema::parse_schema_file,
    workspace::parse_workspace_file,
};
use archsig_lang::span::SourceFile;
use std::collections::BTreeMap;
use std::sync::Arc;
use std::sync::atomic::AtomicI32;

fn compile_inline(schema: &str, law: &str, map: &str) -> UnifiedIr {
    let ws = "workspace T {\n  root \".\";\n  schemas [\"a.atoms\"];\n  laws [\"a.law\"];\n  maps [\"a.archmap\"];\n}\n".to_owned();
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

#[test]
fn f1_f2_interp_established_change_mixed_ring_and_where_unobserved() {
    let schema = r#"
schema F12Sch version 1 {
  entity Cfg "cfg" {
    a: Z "a";
    b: Z "b";
    secret: Z "secret";
    guard_flag: Bool "guard_flag";
  }
  entity MixQ "mq" {
    x: Z "x";
    y: Q "y";
  }
}
"#;
    let law = r#"
law F12Law using F12Sch {
  invariant required sum_ok(c: Cfg) {
    c.a + c.b == 10
  }
  change fix_b(c: Cfg) {
    observe_cost c.secret = 4;
    allow c.b = 7 cost 1;
    allow c.b = 3 cost 2;
  }
}
"#;
    let map = r#"
archmap F12Map using F12Sch {
  origin o observed via static_analysis @ "f12.rs:1";
  origin p proposed via llm_candidate @ "f12.rs:2";

  snapshot s_all_good by o {
    subject c1: Cfg { a = 3; }
  }
  snapshot s_need_change by o {
    subject c1: Cfg { a = 3; }
  }
  snapshot s_mixed by o {
    subject m1: MixQ { x = 1; y = 1/2; }
  }

  interpretation all_pass on s_all_good {
    branch br1 by p { c1.b = 7; c1.secret = 1; c1.guard_flag = true; }
    branch br2 by p { c1.b = 7; c1.secret = 2; c1.guard_flag = true; }
  }

  interpretation where_false on s_all_good {
    branch br_f where false by p { c1.b = 7; c1.secret = 1; c1.guard_flag = true; }
  }

  interpretation param_branch on s_all_good {
    branch br_p(c: Cfg) where c.guard_flag by p { c1.b = 7; c1.secret = 1; }
  }

  interpretation mixed_ring on s_mixed {
    branch bm by p { m1.x = 1; }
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

    // 1. 全解釈枝が target 充足時に偽の Refuted に倒れず Established になる
    let (e_good, _) = compile_and_run_plan_obs(
        &ctx,
        &PlanObsRequest {
            mode: PlanObsMode::Interpretation,
            interpretation: Some("all_pass".to_owned()),
            targets: vec!["F12Law.sum_ok".to_owned()],
            ..PlanObsRequest::default()
        },
    )
    .unwrap();
    assert_eq!(e_good.verdict, Verdict::Established);

    // 2. --change 指定時も解決可能なら Established
    let (e_ch, _) = compile_and_run_plan_obs(
        &ctx,
        &PlanObsRequest {
            mode: PlanObsMode::Interpretation,
            interpretation: Some("all_pass".to_owned()),
            snapshot: Some("s_need_change".to_owned()),
            change: Some("F12Law.fix_b".to_owned()),
            targets: vec!["F12Law.sum_ok".to_owned()],
            ..PlanObsRequest::default()
        },
    )
    .unwrap();
    assert_eq!(e_ch.verdict, Verdict::Established);

    // 3. ground `where false` 全件除外 -> EmptyInterpretationFiber (vacuously_true_empty_fiber = true),
    //    および parametric branch -> ApplicabilityConditionNotMet
    let (e_wf, _) = compile_and_run_plan_obs(
        &ctx,
        &PlanObsRequest {
            mode: PlanObsMode::Interpretation,
            interpretation: Some("where_false".to_owned()),
            targets: vec!["F12Law.sum_ok".to_owned()],
            ..PlanObsRequest::default()
        },
    )
    .unwrap();
    assert_eq!(e_wf.verdict, Verdict::Undetermined);
    assert!(
        e_wf.proof_scope
            .as_ref()
            .unwrap()
            .vacuously_true_empty_fiber
    );
    assert!(
        e_wf.findings
            .iter()
            .any(|f| f.code == "empty_interpretation_fiber")
    );

    let (e_pb, _) = compile_and_run_plan_obs(
        &ctx,
        &PlanObsRequest {
            mode: PlanObsMode::Interpretation,
            interpretation: Some("param_branch".to_owned()),
            targets: vec!["F12Law.sum_ok".to_owned()],
            ..PlanObsRequest::default()
        },
    )
    .unwrap();
    assert_eq!(e_pb.verdict, Verdict::Undetermined);
    assert!(
        e_pb.findings
            .iter()
            .any(|f| f.code == "applicability_condition_not_met")
    );

    // 4. 混在 Z/Q 係数環 -> UnsupportedCoeffRing
    let (e_mix, _) = compile_and_run_plan_obs(
        &ctx,
        &PlanObsRequest {
            mode: PlanObsMode::Interpretation,
            interpretation: Some("mixed_ring".to_owned()),
            ..PlanObsRequest::default()
        },
    )
    .unwrap();
    assert_eq!(e_mix.verdict, Verdict::Undetermined);
    assert!(
        e_mix
            .findings
            .iter()
            .any(|f| f.code == "unsupported_coeff_ring")
    );
}

#[test]
fn f3_hankel_long_word_refutation_law_module_compare_and_mismatched_target() {
    let schema = r#"
schema H3Sch version 1 {
  entity Acc "acc" {
    bal: Z "bal";
  }
}
"#;
    let law_using = r#"
law H3Mod using H3Sch {
  operation inc(a: Acc) {
    a.bal' = a.bal;
  }
}
law AltMod using H3Sch {
  operation other_op(a: Acc) {
    a.bal' = a.bal;
  }
}
"#;
    let map = r#"
archmap H3Map using H3Sch {
  origin o observed via runtime_observation @ "h3.rs:1";
  snapshot s0 by o {
    subject a1: Acc { bal = 1; }
  }
  // N=1 -> 2N-1=1 までは bal'=bal (=1) に一致するが、長さ 2 語 [inc, inc] で出力 9 となり反証
  trace tr_long_bad on Acc observing Z by o {
    [ ] => 1;
    [ inc(1) ] => 1;
    [ inc(1), inc(1) ] => 9;
  }
  // 法則 H3Mod.inc と完全一致するトレース
  trace tr_iso_mod on Acc observing Z by o {
    [ ] => 1;
    [ inc(1) ] => 1;
  }
  // 異なる op 集合のトレース
  trace tr_diff_ops on Acc observing Z by o {
    [ ] => 1;
    [ other_op(1) ] => 1;
  }
}
"#;
    let ir = compile_inline(schema, law_using, map);
    let ctx = CompileCtx {
        ir: &ir,
        state_dir: None,
        control: &Control::unlimited(),
        no_cache: true,
        no_fsync: false,
        source_freshness: SourceFreshness::Fresh,
    };

    // 1. > 2N-1 長語の反例を捨てず Refuted (hankel_long_word_refutation) を返す
    let (e_long, _) = compile_and_run_plan_obs(
        &ctx,
        &PlanObsRequest {
            mode: PlanObsMode::FromTrace,
            trace: Some("tr_long_bad".to_owned()),
            max_state_dims: BTreeMap::from([("Acc".to_owned(), 1)]),
            ..PlanObsRequest::default()
        },
    )
    .unwrap();
    assert_eq!(
        e_long.verdict,
        Verdict::Refuted,
        "findings: {:?}, summary: {}",
        e_long.findings,
        e_long.summary
    );
    assert!(
        e_long
            .findings
            .iter()
            .any(|f| f.kind == FindingKind::Counterexample
                && f.code == "hankel_long_word_refutation")
    );

    // 2. --compare <LawModule> が実動し同型 Established を返す
    let (e_mod, _) = compile_and_run_plan_obs(
        &ctx,
        &PlanObsRequest {
            mode: PlanObsMode::FromTrace,
            trace: Some("tr_iso_mod".to_owned()),
            compare: Some("H3Mod".to_owned()),
            check_minimality: true,
            ..PlanObsRequest::default()
        },
    )
    .unwrap();
    assert_eq!(e_mod.verdict, Verdict::Established);

    // 3. ops 不一致の --compare が偽の Established にフォールバックせず Undetermined を返す
    let (e_bad_cmp, _) = compile_and_run_plan_obs(
        &ctx,
        &PlanObsRequest {
            mode: PlanObsMode::FromTrace,
            trace: Some("tr_iso_mod".to_owned()),
            compare: Some("tr_diff_ops".to_owned()),
            ..PlanObsRequest::default()
        },
    )
    .unwrap();
    assert_eq!(e_bad_cmp.verdict, Verdict::Undetermined);
    assert_eq!(e_bad_cmp.exit_code, 2);
}

#[test]
fn f4_f5_triage_non_scalar_missing_cost_and_aliases_unobserved() {
    let schema = r#"
schema T45Sch version 1 {
  entity Node "nd" {
    name: Text "name";
    tag: Z "tag";
    next: Ref<Node> "next";
  }
  entity Aux "aux" {
    aux_v: Z "aux_v";
  }
}
"#;
    let law = r#"
law T45Law using T45Sch {
  expose tag_view(n: Node) {
    reads n.tag;
    observe_cost n.tag = 4;
  }
  expose empty_iface(a: Aux) {
    reads a.aux_v;
    observe_cost a.aux_v = 2;
  }
  invariant required name_ok(n: Node) {
    n.name == "ok"
  }
  invariant required tag_ok(n: Node) {
    n.tag >= 0
  }
}
"#;
    let map = r#"
archmap T45Map using T45Sch {
  origin o1 observed via static_analysis @ "t45.rs:10";
  origin p1 proposed via llm_candidate @ "t45.rs:20";

  snapshot s_str_miss by o1 {
    subject n1: Node { tag = 1; }
  }
  snapshot s_alias_miss by o1 {
    subject n1: Node { tag = 1; }
    subject n2: Node { name = "ok"; }
    candidate alias n1 == n2 by p1;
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

    // 1. 非スカラー Missing (`name: Str`) が参照される場合は偽 Refuted でなく UnobservedDependency
    let (t_miss, _) = compile_and_run_triage(
        &ctx,
        &TriageRequest {
            snapshot: Some("s_str_miss".to_owned()),
            targets: vec!["T45Law.name_ok".to_owned()],
            ..TriageRequest::default()
        },
    )
    .unwrap();
    assert_eq!(t_miss.verdict, Verdict::Undetermined);
    assert!(
        t_miss
            .findings
            .iter()
            .any(|f| f.code == "unobserved_dependency")
    );
    assert!(
        t_miss
            .missing_slots
            .iter()
            .any(|m| m.subject == "n1" && m.field == "name")
    );

    // 2. --aliases で対象フィールド Missing -> 偽の衝突 Refuted でなく UnobservedDependency
    let (a_miss, _) = compile_and_run_triage(
        &ctx,
        &TriageRequest {
            snapshot: Some("s_alias_miss".to_owned()),
            aliases: true,
            targets: vec!["T45Law.tag_ok".to_owned()],
            ..TriageRequest::default()
        },
    )
    .unwrap();
    assert_eq!(a_miss.verdict, Verdict::Undetermined);
    assert!(
        a_miss
            .findings
            .iter()
            .any(|f| f.code == "unobserved_dependency")
    );

    // 3. reads 空の expose 指定時は全フィールド漏れ込みせず、観測不一致扱いにしない
    let (a_empty_ex, _) = compile_and_run_triage(
        &ctx,
        &TriageRequest {
            snapshot: Some("s_alias_miss".to_owned()),
            aliases: true,
            exposes: vec!["T45Law.empty_iface".to_owned()],
            ..TriageRequest::default()
        },
    )
    .unwrap();
    assert_eq!(a_empty_ex.verdict, Verdict::Established);
}

#[test]
fn f6_f7_diff_multisubject_degraded_interrupt_multi_target_and_next_actions() {
    let schema = r#"
schema D67Sch version 1 {
  entity Acc "acc" {
    pub_x: Z "pub_x";
    a: Z "a";
    b: Z "b";
  }
}
"#;
    let law = r#"
law D67Law using D67Sch {
  expose pub_iface(x: Acc) {
    reads x.pub_x;
  }
  invariant required sum_ok(x: Acc) {
    x.a + x.b == 10
  }
  invariant required a_pos(x: Acc) {
    x.a >= 1
  }
}
"#;
    let map = r#"
archmap D67Map using D67Sch {
  origin o observed via static_analysis @ "d67.rs:1";
  snapshot v_ok by o {
    subject x1: Acc { pub_x = 1; a = 5; b = 5; }
    subject x2: Acc { pub_x = 1; a = 2; b = 8; }
  }
  snapshot v_miss by o {
    subject x1: Acc { pub_x = 1; a = 5; b = 5; }
    subject x2: Acc { pub_x = 1; a = 2; }
  }
  snapshot v_ref by o {
    subject x1: Acc { pub_x = 1; a = 5; b = 5; }
    subject x2: Acc { pub_x = 1; a = 0; b = 8; }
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

    // 1. 第 2 subject のみ欠測 (Established -> Undetermined) を退行・Undetermined として報告
    let (d_deg, _) = compile_and_run_diff(
        &ctx,
        &DiffRequest {
            mode: DiffMode::Snapshots,
            base_snapshot: Some("v_ok".to_owned()),
            target_snapshot: Some("v_miss".to_owned()),
            targets: vec!["D67Law.sum_ok".to_owned()],
            ..DiffRequest::default()
        },
    )
    .unwrap();
    assert_eq!(d_deg.verdict, Verdict::Undetermined);
    assert_eq!(d_deg.exit_code, 2);

    // 2. 第 2 subject のみの違反 (v_ok -> v_ref) も見落とさず Refuted
    let (d_ref, _) = compile_and_run_diff(
        &ctx,
        &DiffRequest {
            mode: DiffMode::Snapshots,
            base_snapshot: Some("v_ok".to_owned()),
            target_snapshot: Some("v_ref".to_owned()),
            ..DiffRequest::default()
        },
    )
    .unwrap();
    assert_eq!(d_ref.verdict, Verdict::Refuted);
    assert_eq!(d_ref.exit_code, 1);

    // 3. --check-fibers で複数 --target の 2 つ目の違反を捕捉する
    let (fib_multi, _) = compile_and_run_plan_obs(
        &ctx,
        &PlanObsRequest {
            mode: PlanObsMode::CheckFibers,
            snapshot: Some("v_ref".to_owned()),
            exposes: vec!["D67Law.pub_iface".to_owned()],
            targets: vec!["D67Law.sum_ok".to_owned(), "D67Law.a_pos".to_owned()],
            ..PlanObsRequest::default()
        },
    )
    .unwrap();
    assert_eq!(fib_multi.verdict, Verdict::Refuted);
    assert!(
        fib_multi
            .findings
            .iter()
            .any(|f| f.id.contains("D67Law.a_pos"))
    );

    // 4. Control SIGINT が eval パスでも exit 130 (IrError 65 でない) を返す
    let sig_flag = Arc::new(AtomicI32::new(2));
    let sig_ctl = Control::from_signal_flag(sig_flag, 2, 15);
    let sig_ctx = CompileCtx {
        ir: &ir,
        state_dir: None,
        control: &sig_ctl,
        no_cache: true,
        no_fsync: false,
        source_freshness: SourceFreshness::Fresh,
    };
    let (int_env, _) = compile_and_run_diff(
        &sig_ctx,
        &DiffRequest {
            mode: DiffMode::Snapshots,
            base_snapshot: Some("v_ok".to_owned()),
            target_snapshot: Some("v_ref".to_owned()),
            ..DiffRequest::default()
        },
    )
    .unwrap();
    assert_eq!(int_env.verdict, Verdict::Interrupted);
    assert_eq!(int_env.interrupt_kind, Some(InterruptKind::Sigint));
    assert_eq!(int_env.exit_code, 130);

    // 5. NextAction: VisibilityInsufficient -> `archsig compose --visibility`
    let vis_acts =
        default_next_actions_for_undetermined(UndeterminedCode::VisibilityInsufficient, "gap");
    assert!(vis_acts.iter().any(|a| matches!(
        a,
        NextAction::RunCommand { command, .. } if command == "archsig compose --visibility"
    )));
    let snf_acts = default_next_actions_for_undetermined(
        UndeterminedCode::OperatorRevisionReuseRejected,
        "snf",
    );
    assert!(snf_acts.iter().any(|a| matches!(
        a,
        NextAction::RunCommand { command, .. } if command == "archsig diff <base> <current>"
    )));
}
