//! Stage B-4 `$tool-review` Rerun 7 指摘（F-1, F-2, F-3, M-1, M-2, M-3）の回帰テスト。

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
    let ws = "workspace R7 {\n  root \".\";\n  schemas [\"a.atoms\"];\n  laws [\"a.law\"];\n  maps [\"a.archmap\"];\n}\n".to_owned();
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
fn f1_check_fibers_multi_entity_per_target_zero_and_when_guard() {
    let schema = r#"
schema R7F1Sch version 1 {
  entity Svc "svc" {
    active: Bool "active";
    ok: Bool "ok";
    tag: Z "tag";
  }
  entity Other "oth" {
    v: Z "v";
  }
}
"#;
    let law = r#"
law R7F1Law using R7F1Sch {
  expose ex_tag(s: Svc) {
    reads s.tag;
  }
  invariant required svc_ok(s: Svc) {
    s.ok == true
  }
  invariant required svc_guarded(s: Svc)
    when s.active == true
  {
    s.ok == true
  }
  invariant required oth_ok(o: Other) {
    o.v == 0
  }
}
"#;
    let map = r#"
archmap R7F1Map using R7F1Sch {
  origin o1 observed via runtime_observation @ "r7f1.rs:10";

  // Svc と Other が混在（Other は 0 件のスナップショット s_mixed_no_other）
  snapshot s_multi by o1 {
    subject s1: Svc { active = true; ok = true; tag = 1; }
    subject o_extra: Other { v = 0; }
  }

  snapshot s_no_other by o1 {
    subject s1: Svc { active = true; ok = true; tag = 1; }
  }

  // s1 は when ガード不成立 (not_applicable), s2 のみ適合対象 (body 違反)
  snapshot s_when_guard by o1 {
    subject s1: Svc { active = false; ok = true; tag = 7; }
    subject s2: Svc { active = true; ok = false; tag = 7; }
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

    // 1a. 複数エンティティ混在スナップショットでも usage_error でクラッシュしない
    let (e_multi, _) = compile_and_run_plan_obs(
        &ctx,
        &PlanObsRequest {
            mode: PlanObsMode::CheckFibers,
            snapshot: Some("s_multi".to_owned()),
            targets: vec!["R7F1Law.svc_ok".to_owned()],
            exposes: vec!["R7F1Law.ex_tag".to_owned()],
            ..PlanObsRequest::default()
        },
    )
    .unwrap();
    assert_eq!(e_multi.verdict, Verdict::Established, "{e_multi:?}");

    // 1b. 複数 --target 指定時に片方 (oth_ok) の主体が 0 件なら fail-closed Undetermined
    // （また型不一致 observer は明示 Usage エラー）
    let (e_zero, _) = compile_and_run_plan_obs(
        &ctx,
        &PlanObsRequest {
            mode: PlanObsMode::CheckFibers,
            snapshot: Some("s_no_other".to_owned()),
            targets: vec!["R7F1Law.svc_ok".to_owned(), "R7F1Law.oth_ok".to_owned()],
            exposes: Vec::new(),
            ..PlanObsRequest::default()
        },
    )
    .unwrap();
    assert_eq!(e_zero.verdict, Verdict::Undetermined, "{e_zero:?}");
    assert_eq!(e_zero.exit_code, 2);
    assert!(
        e_zero
            .findings
            .iter()
            .any(|f| f.code == "applicability_condition_not_met"),
        "{:?}",
        e_zero.findings
    );

    let err_mismatch = compile_and_run_plan_obs(
        &ctx,
        &PlanObsRequest {
            mode: PlanObsMode::CheckFibers,
            snapshot: Some("s_multi".to_owned()),
            targets: vec!["R7F1Law.oth_ok".to_owned()],
            exposes: vec!["R7F1Law.ex_tag".to_owned()],
            ..PlanObsRequest::default()
        },
    )
    .unwrap_err();
    assert_eq!(
        err_mismatch.code, "observer_type_mismatch",
        "{err_mismatch:?}"
    );

    // 1c. when 不成立行 s1 はバケットに入らず s2 と偽反例を作らない
    let (e_when, _) = compile_and_run_plan_obs(
        &ctx,
        &PlanObsRequest {
            mode: PlanObsMode::CheckFibers,
            snapshot: Some("s_when_guard".to_owned()),
            targets: vec!["R7F1Law.svc_guarded".to_owned()],
            exposes: vec!["R7F1Law.ex_tag".to_owned()],
            ..PlanObsRequest::default()
        },
    )
    .unwrap();
    assert_eq!(e_when.verdict, Verdict::Established, "{e_when:?}");
}

#[test]
fn f2_diff_separates_removed_and_added_linear_subjects_and_emits_blocking_finding() {
    let schema = r#"
schema R7F2Sch version 1 {
  entity Ledger "led" {
    lhs: Z "lhs";
    rhs: Z "rhs";
    net: Z "net";
  }
}
"#;
    let law = r#"
law R7F2Law using R7F2Sch {
  invariant required balanced(l: Ledger) {
    l.lhs - l.rhs - l.net == 0
  }
}
"#;
    let map = r#"
archmap R7F2Map using R7F2Sch {
  origin o1 observed via runtime_observation @ "r7f2.rs:10";

  // v_bad: 違反主体 l1 と適法主体 l2
  snapshot v_bad by o1 {
    subject l1: Ledger { lhs = 100; rhs = 40; net = 70; }
    subject l2: Ledger { lhs = 50; rhs = 20; net = 30; }
  }

  // v_removed: l1 を削除 -> l2 のみ適合なので Established (exit 0) になるべき
  snapshot v_removed extends v_bad by o1 {
    remove subject l1;
  }

  // v_base -> v_added: 新規追加された線形主体 l2 が違反していれば Refuted + Blocking finding、
  // 変更された座標は invalidation_cone に乗る
  snapshot v_base by o1 {
    subject l1: Ledger { lhs = 50; rhs = 20; net = 30; }
  }

  snapshot v_added extends v_base by o1 {
    subject l2: Ledger { lhs = 80; rhs = 10; net = 70; }
  }

  snapshot v_added_bad extends v_base by o1 {
    subject l2: Ledger { lhs = 80; rhs = 10; net = 50; }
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

    // 2a. base の違反線形主体を after で削除 -> Established (exit 0)
    let (e_rem, _) = compile_and_run_diff(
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
    assert_eq!(e_rem.exit_code, 0);

    // 2b. after で線形主体を追加 -> l2 が after_extra_constraints に乗り invalidation_cone に含まれる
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
    let cone_str = format!("{:?}", ev_add.certificates["revision"]);
    assert!(
        cone_str.contains("l2.lhs"),
        "expected added subject coords in revision cone: {cone_str}"
    );

    // after で追加主体が違反 -> Refuted + Blocking finding が必ず付く
    let (e_bad, _) = compile_and_run_diff(
        &ctx,
        &DiffRequest {
            mode: DiffMode::Snapshots,
            base_snapshot: Some("v_base".to_owned()),
            target_snapshot: Some("v_added_bad".to_owned()),
            ..DiffRequest::default()
        },
    )
    .unwrap();
    assert_eq!(e_bad.verdict, Verdict::Refuted, "{e_bad:?}");
    assert!(
        e_bad
            .findings
            .iter()
            .any(|f| f.severity == Severity::Blocking),
        "{:?}",
        e_bad.findings
    );
}

#[test]
fn f3_triage_strong_kleene_does_not_short_circuit_after_missing_invariant() {
    let schema = r#"
schema R7F3Sch version 1 {
  entity Pair "pr" {
    m: Z "m";
    a: Z "a";
    b: Z "b";
    label: Text "label";
  }
}
"#;
    let law = r#"
law R7F3Law using R7F3Sch {
  // 辞書順で先に評価される欠測付き不変条件 aaa_miss
  invariant required aaa_miss(p: Pair) {
    p.m >= 0
  }
  // 後続の不変条件 zzz_scalar / zzz_text は既知値で違反 / 別スロット欠測
  invariant required zzz_scalar(p: Pair) {
    p.a == p.b
  }
  invariant required zzz_text(p: Pair) {
    p.label == "ok"
  }
}
"#;
    let map = r#"
archmap R7F3Map using R7F3Sch {
  origin o1 observed via runtime_observation @ "r7f3.rs:10";

  // 3a. 先行 aaa_miss が欠測でも後続の既知スカラー違反 (a != b) で Refuted
  snapshot s_scalar_viol by o1 {
    subject p1: Pair { m = missing; a = 1; b = 2; label = "ok"; }
  }

  // 3b. 先行 aaa_miss が欠測でも後続の非スカラー違反 (label == "bad") で Refuted
  snapshot s_text_viol by o1 {
    subject p1: Pair { m = missing; a = 1; b = 1; label = "bad"; }
  }

  // 3c. aaa_miss の m と zzz_text の label が両方 missing -> 両方の missing_slots を収集
  snapshot s_two_miss by o1 {
    subject p1: Pair { m = missing; a = 1; b = 1; label = missing; }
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

    let (e_sv, _) = compile_and_run_triage(
        &ctx,
        &TriageRequest {
            snapshot: Some("s_scalar_viol".to_owned()),
            targets: vec![
                "R7F3Law.aaa_miss".to_owned(),
                "R7F3Law.zzz_scalar".to_owned(),
            ],
            ..TriageRequest::default()
        },
    )
    .unwrap();
    assert_eq!(e_sv.verdict, Verdict::Refuted, "{e_sv:?}");
    assert_eq!(e_sv.exit_code, 1);

    let (e_tv, _) = compile_and_run_triage(
        &ctx,
        &TriageRequest {
            snapshot: Some("s_text_viol".to_owned()),
            targets: vec!["R7F3Law.aaa_miss".to_owned(), "R7F3Law.zzz_text".to_owned()],
            ..TriageRequest::default()
        },
    )
    .unwrap();
    assert_eq!(e_tv.verdict, Verdict::Refuted, "{e_tv:?}");
    assert_eq!(e_tv.exit_code, 1);

    let (e_tm, _) = compile_and_run_triage(
        &ctx,
        &TriageRequest {
            snapshot: Some("s_two_miss".to_owned()),
            targets: vec!["R7F3Law.aaa_miss".to_owned(), "R7F3Law.zzz_text".to_owned()],
            ..TriageRequest::default()
        },
    )
    .unwrap();
    assert_eq!(e_tm.verdict, Verdict::Undetermined, "{e_tm:?}");
    assert!(
        e_tm.missing_slots.iter().any(|m| m.field == "m")
            && e_tm.missing_slots.iter().any(|m| m.field == "label"),
        "expected missing slots from BOTH invariants, got {:?}",
        e_tm.missing_slots
    );
}

#[test]
fn m1_m2_bool_literal_target_and_interp_snapshot_override_inputs_doc() {
    let schema = r#"
schema R7M1Sch version 1 {
  entity Switch "sw" {
    on_flag: Bool "on_flag";
  }
}
"#;
    let law = r#"
law R7M1Law using R7M1Sch {
  invariant required must_be_on(s: Switch) {
    s.on_flag == true
  }
}
"#;
    let map = r#"
archmap R7M1Map using R7M1Sch {
  origin o1 observed via runtime_observation @ "r7m1.rs:10";

  snapshot s_base by o1 {
    subject sw1: Switch { on_flag = missing; }
  }

  snapshot s_override by o1 {
    subject sw1: Switch { on_flag = missing; }
  }

  interpretation i1 on s_base {
    branch br(flag: Bool) where flag == true by o1 {
      sw1.on_flag = flag;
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
            snapshot: Some("s_override".to_owned()),
            ..PlanObsRequest::default()
        },
    )
    .unwrap();
    assert_eq!(env.verdict, Verdict::Established, "{env:?}");
    assert_eq!(
        ev.inputs.as_obj("inputs").unwrap().get("snapshot"),
        Some(&WireJson::Str("s_override".to_owned()))
    );
}
