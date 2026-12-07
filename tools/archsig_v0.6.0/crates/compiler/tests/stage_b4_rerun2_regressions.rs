//! Stage B-4 `$tool-review` Rerun 2 指摘 6 件の回帰テスト（R2-F1..R2-F6）。

use archsig_common::control::Control;
use archsig_compiler::shigure_bridge::CompileCtx;
use archsig_compiler::{
    DiffMode, DiffRequest, PlanObsMode, PlanObsRequest, SolveRequest, TriageRequest,
    compile_and_run_diff, compile_and_run_plan_obs, compile_and_run_solve, compile_and_run_triage,
};
use archsig_ir::{BackendKind, SourceFreshness, UnifiedIr, Verdict};
use archsig_lang::check::check_bundle;
use archsig_lang::parser::{
    archmap::parse_archmap_file, law::parse_law_file, schema::parse_schema_file,
    workspace::parse_workspace_file,
};
use archsig_lang::span::SourceFile;
use std::collections::BTreeMap;
use std::fs;
use std::path::PathBuf;

struct TempDir {
    path: PathBuf,
}

impl TempDir {
    fn new(name: &str) -> Self {
        let nanos = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .map(|d| d.as_nanos())
            .unwrap_or(0);
        let dir = std::env::temp_dir().join(format!(
            "archsig_b4_r2_{name}_{}_{}",
            std::process::id(),
            nanos
        ));
        fs::create_dir_all(&dir).unwrap();
        Self { path: dir }
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.path);
    }
}

fn compile_inline(schema: &str, law: &str, map: &str) -> UnifiedIr {
    let ws = "workspace R2 {\n  root \".\";\n  schemas [\"a.atoms\"];\n  laws [\"a.law\"];\n  maps [\"a.archmap\"];\n}\n".to_owned();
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
fn r2_f1_interp_change_prunes_known_conflicting_branch_to_empty_fiber() {
    let schema = r#"
schema R2F1Sch version 1 {
  entity Cfg "cfg" {
    a: Z "a";
    b: Z "b";
  }
}
"#;
    let law = r#"
law R2F1Law using R2F1Sch {
  invariant required sum_ok(c: Cfg) {
    c.a + c.b == 15
  }
  change fix_b(c: Cfg) {
    allow c.b = 10 cost 1;
    allow c.b = 0 cost 2;
  }
  change guarded_c(c: Cfg) when true {
    allow c.b = 10 cost 1;
  }
}
"#;
    let map = r#"
archmap R2F1Map using R2F1Sch {
  origin o observed via static_analysis @ "r2f1.rs:10";

  snapshot s_known by o {
    subject c1: Cfg { b = 1; }
  }

  // Known の c1.b = 1 に矛盾する分岐のみ -> 空ファイバー N-12 (exit 2) へ落とす
  interpretation ip_conflict on s_known {
    branch bogus by o { c1.b = 999; c1.a = 5; }
  }

  interpretation ip_ok on s_known {
    branch lo by o { c1.a = 5; }
    branch hi by o { c1.a = 15; }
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

    // 1. Finding 1: --change と併用しても Known 観測と矛盾する分岐を除外し EmptyInterpretationFiber (N-12)
    let (e_empty, _) = compile_and_run_plan_obs(
        &ctx,
        &PlanObsRequest {
            mode: PlanObsMode::Interpretation,
            interpretation: Some("ip_conflict".to_owned()),
            targets: vec!["R2F1Law.sum_ok".to_owned()],
            change: Some("R2F1Law.fix_b".to_owned()),
            ..PlanObsRequest::default()
        },
    )
    .unwrap();
    assert_eq!(e_empty.verdict, Verdict::Undetermined, "{e_empty:?}");
    assert_eq!(e_empty.exit_code, 2);
    assert!(
        e_empty
            .findings
            .iter()
            .any(|f| f.code == "empty_interpretation_fiber")
    );
    assert!(
        e_empty
            .proof_scope
            .as_ref()
            .unwrap()
            .vacuously_true_empty_fiber
    );

    // 2. Finding 6.1: when ガード付き change は暗黙無視せずフェイルクローズ
    let (e_guarded_ch, _) = compile_and_run_plan_obs(
        &ctx,
        &PlanObsRequest {
            mode: PlanObsMode::Interpretation,
            interpretation: Some("ip_ok".to_owned()),
            targets: vec!["R2F1Law.sum_ok".to_owned()],
            change: Some("R2F1Law.guarded_c".to_owned()),
            ..PlanObsRequest::default()
        },
    )
    .unwrap();
    assert_eq!(e_guarded_ch.verdict, Verdict::Undetermined);
    assert_eq!(e_guarded_ch.exit_code, 2);
}

#[test]
fn r2_f2_hankel_compare_trace_rejects_long_word_refutation() {
    let schema = r#"
schema R2F2Sch version 1 {
  entity Acc "acc" {
    bal: Z "bal";
  }
}
"#;
    let law = r#"
law R2F2Law using R2F2Sch {
  operation inc(a: Acc) {
    a.bal' = a.bal;
  }
}
"#;
    let map = r#"
archmap R2F2Map using R2F2Sch {
  origin o observed via runtime_observation @ "r2f2.rs:10";

  snapshot s0 by o {
    subject a1: Acc { bal = 1; }
  }

  trace tr_ok on Acc observing Z by o {
    [ ] => 1;
    [ inc(1) ] => 1;
  }

  // N=1 -> 2N-1=1 までは 1 だが、長さ 2 語 [inc, inc] で 99 となり実現不可な比較トレース
  trace tr_cmp_long_bad on Acc observing Z by o {
    [ ] => 1;
    [ inc(1) ] => 1;
    [ inc(1), inc(1) ] => 99;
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

    let (env, _) = compile_and_run_plan_obs(
        &ctx,
        &PlanObsRequest {
            mode: PlanObsMode::FromTrace,
            trace: Some("tr_ok".to_owned()),
            compare: Some("tr_cmp_long_bad".to_owned()),
            max_state_dims: BTreeMap::from([("Acc".to_owned(), 1)]),
            ..PlanObsRequest::default()
        },
    )
    .unwrap();
    assert_eq!(env.verdict, Verdict::Undetermined, "{env:?}");
    assert_eq!(env.exit_code, 2);
    assert!(
        env.findings
            .iter()
            .any(|f| f.code == "applicability_condition_not_met")
    );
}

#[test]
fn r2_f3_q_bool_mixed_and_eval_undetermined_exit2_in_triage_and_diff() {
    let schema = r#"
schema R2F3Sch version 1 {
  entity Mixed "mx" {
    flag: Bool "flag";
    weight: Q "weight";
  }
  entity Bounded "bd" {
    v: Z "v";
  }
}
"#;
    let law = r#"
law R2F3Law using R2F3Sch {
  invariant required flag_and_q(m: Mixed) {
    m.flag and m.weight >= 1/2
  }
  invariant required bounded_eq(b: Bounded) {
    b.v >= 0
  }
}
"#;
    let map = r#"
archmap R2F3Map using R2F3Sch {
  origin o observed via static_analysis @ "r2f3.rs:10";

  snapshot s_mx_ok by o {
    subject m1: Mixed { flag = true; weight = 1/1; }
  }
  snapshot s_mx_bad by o {
    subject m1: Mixed { flag = false; weight = 1/1; }
  }
  // forall なしで Fp/Z/Q 以外の上限テスト用: Fp(7) なしの有限候補超過
  snapshot s_bd_a by o {
    subject b1: Bounded { v = 1; }
  }
  snapshot s_bd_b by o {
    subject b1: Bounded { v = 2; }
  }
}
"#;
    let mut ir = compile_inline(schema, law, map);
    let ctx = CompileCtx {
        ir: &ir,
        state_dir: None,
        control: &Control::unlimited(),
        no_cache: true,
        source_freshness: SourceFreshness::Fresh,
    };

    // 1. Q + Bool 混在スナップショットで scalar_to_ir_value が Bool を壊さず Established / Refuted 判定できる
    let (tr_ok, _) = compile_and_run_triage(
        &ctx,
        &TriageRequest {
            snapshot: Some("s_mx_ok".to_owned()),
            targets: vec!["R2F3Law.flag_and_q".to_owned()],
            ..TriageRequest::default()
        },
    )
    .unwrap();
    assert_eq!(tr_ok.verdict, Verdict::Established, "{tr_ok:?}");

    let (df_bad, _) = compile_and_run_diff(
        &ctx,
        &DiffRequest {
            mode: DiffMode::Snapshots,
            base_snapshot: Some("s_mx_ok".to_owned()),
            target_snapshot: Some("s_mx_bad".to_owned()),
            targets: vec!["R2F3Law.flag_and_q".to_owned()],
            ..DiffRequest::default()
        },
    )
    .unwrap();
    assert_eq!(df_bad.verdict, Verdict::Refuted, "{df_bad:?}");

    // 2. adaptive 時に obs_out が Undetermined (ResourceLimitExceeded) なら RepairObs 前に exit 2 で終了
    let ir_adaptive = {
        let s = r#"
schema AdLimSch version 1 {
  entity Cfg "cfg" {
    a: Z "a";
    b: Z "b";
  }
}
"#;
        let l = r#"
law AdLimLaw using AdLimSch {
  invariant required ok(c: Cfg) {
    c.a + c.b == 10
  }
}
"#;
        let m = r#"
archmap AdLimMap using AdLimSch {
  origin o observed via static_analysis @ "adlim.rs:10";
  snapshot s0 by o { subject c1: Cfg { } }
  interpretation ip on s0 {
    branch b1 by o { c1.a = 1; c1.b = 9; }
    branch b2 by o { c1.a = 2; c1.b = 1; }
  }
}
"#;
        let mut built = compile_inline(s, l, m);
        built.limits.max_enum_points = 0;
        built
    };
    let ad_ctx = CompileCtx {
        ir: &ir_adaptive,
        state_dir: None,
        control: &Control::unlimited(),
        no_cache: true,
        source_freshness: SourceFreshness::Fresh,
    };
    let (ad_lim, _) = compile_and_run_plan_obs(
        &ad_ctx,
        &PlanObsRequest {
            mode: PlanObsMode::Interpretation,
            interpretation: Some("ip".to_owned()),
            targets: vec!["AdLimLaw.ok".to_owned()],
            adaptive: true,
            ..PlanObsRequest::default()
        },
    )
    .unwrap();
    assert_eq!(ad_lim.verdict, Verdict::Undetermined);
    assert_eq!(ad_lim.exit_code, 2);
    assert!(
        !ad_lim
            .proof_scope
            .as_ref()
            .unwrap()
            .backends_used
            .contains(&BackendKind::RepairObs)
    );

    // 3. Fp なしの低上限設定で triage / diff 内の evaluate_invariants が Err(Undetermined) になっても exit 65 に化けない
    ir.limits.max_enum_points = 0;
    let lim_ctx = CompileCtx {
        ir: &ir,
        state_dir: None,
        control: &Control::unlimited(),
        no_cache: true,
        source_freshness: SourceFreshness::Fresh,
    };
    let (tr_lim, _) = compile_and_run_triage(
        &lim_ctx,
        &TriageRequest {
            snapshot: Some("s_bd_a".to_owned()),
            targets: vec!["R2F3Law.bounded_eq".to_owned()],
            ..TriageRequest::default()
        },
    )
    .unwrap();
    assert_eq!(tr_lim.verdict, Verdict::Undetermined);
    assert_eq!(tr_lim.exit_code, 2);

    let (df_lim, _) = compile_and_run_diff(
        &lim_ctx,
        &DiffRequest {
            mode: DiffMode::Snapshots,
            base_snapshot: Some("s_bd_a".to_owned()),
            target_snapshot: Some("s_bd_b".to_owned()),
            targets: vec!["R2F3Law.bounded_eq".to_owned()],
            ..DiffRequest::default()
        },
    )
    .unwrap();
    assert_eq!(df_lim.verdict, Verdict::Undetermined);
    assert_eq!(df_lim.exit_code, 2);
}

#[test]
fn r2_f4_f5_f6_cross_snap_diff_on_handle_aliases_cross_ref_and_ns_locations() {
    let tmp = TempDir::new("diff_cross");
    let schema = r#"
schema R2F456Sch version 1 {
  entity Pair "pr" {
    a: Z "a";
    b: Z "b";
  }
  entity TagOnly "to" {
    name: Text "name";
    target: Ref<Pair> "target";
  }
}
"#;
    let law = r#"
law R2F456Law using R2F456Sch {
  invariant required sum10(p: Pair) {
    p.a + p.b == 10
  }
  invariant required name_ok(t: TagOnly) {
    t.name == "ok"
  }
  change set_b(p: Pair) {
    allow p.b = 7 cost 1;
    allow p.b = 8 cost 2;
  }
}
"#;
    let map = r#"
archmap R2F456Map using R2F456Sch {
  origin o observed via static_analysis @ "r2f456.rs:10";
  origin p proposed via llm_candidate @ "r2f456.rs:20";

  snapshot s_a_fix_src by o {
    subject p1: Pair { a = 3; }
  }

  // s_a_fix_src 由来 handle (p1.b = 7) を cross-snapshot で s_b_broken_target に適用 -> Established へ修復
  snapshot s_b_broken_target by o {
    subject p1: Pair { a = 3; b = 1; }
  }

  // subject p1 が存在しないスナップショット -> snapshot_mismatch usage error
  snapshot s_no_p1 by o {
    subject p_other: Pair { a = 3; b = 7; }
  }

  // 別スナップショット参照 (@s_a_fix_src/p1 vs @s_b_broken_target/p1) を混同せず区別する
  snapshot s_cross_ref by o {
    subject t1: TagOnly { name = "ok"; target = @s_a_fix_src/p1; }
    subject t2: TagOnly { name = "ok"; target = @s_b_broken_target/p1; }
    candidate alias t1 == t2 by p;
  }

  // 非スカラー違反 + locations 確認
  snapshot s_ns_bad by o {
    subject t1: TagOnly { name = "bad"; target = @s_a_fix_src/p1; }
  }
}
"#;
    let ir = compile_inline(schema, law, map);
    let ctx = CompileCtx {
        ir: &ir,
        state_dir: Some(&tmp.path),
        control: &Control::unlimited(),
        no_cache: true,
        source_freshness: SourceFreshness::Fresh,
    };

    // 1. solve on s_a_fix_src で handle 生成 (p1.b = 7)
    let (sol_env, _) = compile_and_run_solve(
        &ctx,
        &SolveRequest {
            snapshot: Some("s_a_fix_src".to_owned()),
            targets: vec!["R2F456Law.sum10".to_owned()],
            change: "R2F456Law.set_b".to_owned(),
            ..SolveRequest::default()
        },
    )
    .unwrap();
    assert_eq!(sol_env.verdict, Verdict::Established, "{sol_env:?}");
    let handle_ref = format!("{}#0", sol_env.handle.unwrap());

    // 2. diff s_b_broken_target --on <s_a_fix_src の handle> -> overlay.snapshot_id 正規化で p1.b=7 が適用され Established
    let (df_cross, _) = compile_and_run_diff(
        &ctx,
        &DiffRequest {
            mode: DiffMode::Snapshots,
            base_snapshot: Some("s_b_broken_target".to_owned()),
            on_handle: Some(handle_ref.clone()),
            targets: vec!["R2F456Law.sum10".to_owned()],
            ..DiffRequest::default()
        },
    )
    .unwrap();
    assert_eq!(df_cross.verdict, Verdict::Established, "{df_cross:?}");

    // 3. p1 不在スナップショットへの --on は Err (usage snapshot_mismatch)
    let df_err = compile_and_run_diff(
        &ctx,
        &DiffRequest {
            mode: DiffMode::Snapshots,
            base_snapshot: Some("s_no_p1".to_owned()),
            on_handle: Some(handle_ref),
            targets: vec!["R2F456Law.sum10".to_owned()],
            ..DiffRequest::default()
        },
    );
    assert!(df_err.is_err(), "expected snapshot_mismatch error");

    // 4. triage --aliases が別スナップショット SubjectRef を分離する
    let (al_env, _) = compile_and_run_triage(
        &ctx,
        &TriageRequest {
            snapshot: Some("s_cross_ref".to_owned()),
            aliases: true,
            ..TriageRequest::default()
        },
    )
    .unwrap();
    assert_eq!(al_env.verdict, Verdict::Refuted, "{al_env:?}");

    // 5. non_scalar_invariant_violation に provenance 由来の locations が付く
    let (ns_env, _) = compile_and_run_triage(
        &ctx,
        &TriageRequest {
            snapshot: Some("s_ns_bad".to_owned()),
            targets: vec!["R2F456Law.name_ok".to_owned()],
            ..TriageRequest::default()
        },
    )
    .unwrap();
    assert_eq!(ns_env.verdict, Verdict::Refuted);
    let ns_finding = ns_env
        .findings
        .iter()
        .find(|f| f.code == "non_scalar_invariant_violation")
        .unwrap();
    assert!(!ns_finding.locations.is_empty(), "{ns_finding:?}");
}
