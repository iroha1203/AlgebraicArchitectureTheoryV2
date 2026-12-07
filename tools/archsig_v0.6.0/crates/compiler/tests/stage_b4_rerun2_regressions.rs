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
        no_fsync: false,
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
        no_fsync: false,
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
        no_fsync: false,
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
        no_fsync: false,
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
        no_fsync: false,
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
        no_fsync: false,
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

#[test]
fn r3_f1_to_f5_expose_order_compound_op_guard_scalar_param_change_fix_and_zero_scalar() {
    // 1. Finding 1 & 2: Law module --compare の expose 順序・複合式・when ガード、及び多引数/非スカラー op 拒否
    let schema_h = r#"
schema R3HSch version 1 {
  entity Pair "pr" {
    x: Z "x";
    y: Z "y";
    flag: Bool "flag";
  }
}
"#;
    let law_h = r#"
law FibLaw using R3HSch {
  expose rev_xy(p: Pair) {
    reads p.y, p.x;
    observe_cost p.x = 2;
  }
  expose lin_xy(p: Pair) {
    reads p.x + p.y, p.x - p.y;
  }
  expose guarded_xy(p: Pair) when p.x >= 0 {
    reads p.x;
  }
  operation tick(p: Pair) {
    p.x' = p.x + p.y;
    p.y' = p.x;
  }
}
law MultiOpLaw using R3HSch {
  expose xy(p: Pair) {
    reads p.x, p.y;
  }
  operation transfer(src: Pair, dst: Pair) {
    src.x' = src.x;
    dst.x' = 0;
  }
}
law BoolMutLaw using R3HSch {
  expose xy(p: Pair) {
    reads p.x, p.y;
  }
  operation touch_flag(p: Pair) {
    p.flag' = true;
  }
}
"#;
    let map_h = r#"
archmap R3HMap using R3HSch {
  origin o observed via runtime_observation @ "r3h.rs:10";

  snapshot s0 by o {
    subject p1: Pair { x = 0; y = 1; flag = false; }
  }

  // Fib (x=0,y=1) -> tick: (1,0) -> (1,1) -> (2,1).
  // (p.y, p.x) 順: []=>(1,0), [tick]=>(0,1), [tick^2]=>(1,1), [tick^3]=>(1,2)
  trace tr_yx on Pair observing (Z, Z) by o {
    [ ] => (1, 0);
    [ tick(1) ] => (0, 1);
    [ tick(1), tick(1) ] => (1, 1);
    [ tick(1), tick(1), tick(1) ] => (1, 2);
  }
  // (p.x, p.y) 逆順: rev_xy に対して non_isomorphic (Refuted) になること
  trace tr_xy on Pair observing (Z, Z) by o {
    [ ] => (0, 1);
    [ tick(1) ] => (1, 0);
    [ tick(1), tick(1) ] => (1, 1);
    [ tick(1), tick(1), tick(1) ] => (2, 1);
  }
  // 複合 (x+y, x-y): (1, -1), (1, 1), (2, 0), (3, 1)
  trace tr_lin on Pair observing (Z, Z) by o {
    [ ] => (1, -1);
    [ tick(1) ] => (1, 1);
    [ tick(1), tick(1) ] => (2, 0);
    [ tick(1), tick(1), tick(1) ] => (3, 1);
  }
  trace tr_multi_op on Pair observing (Z, Z) by o {
    [ ] => (0, 1);
    [ transfer(1) ] => (1, 0);
    [ transfer(1), transfer(1) ] => (1, 1);
    [ transfer(1), transfer(1), transfer(1) ] => (2, 1);
  }
  trace tr_bool_mut on Pair observing (Z, Z) by o {
    [ ] => (0, 1);
    [ touch_flag(1) ] => (1, 0);
    [ touch_flag(1), touch_flag(1) ] => (1, 1);
    [ touch_flag(1), touch_flag(1), touch_flag(1) ] => (2, 1);
  }
}
"#;
    let ir_h = compile_inline(schema_h, law_h, map_h);
    let ctx_h = CompileCtx {
        ir: &ir_h,
        state_dir: None,
        control: &Control::unlimited(),
        no_cache: true,
        no_fsync: false,
        source_freshness: SourceFreshness::Fresh,
    };

    // (y, x) トレースは rev_xy と一致し Established
    let (e_rev_ok, _) = compile_and_run_plan_obs(
        &ctx_h,
        &PlanObsRequest {
            mode: PlanObsMode::FromTrace,
            trace: Some("tr_yx".to_owned()),
            compare: Some("FibLaw".to_owned()),
            exposes: vec!["FibLaw.rev_xy".to_owned()],
            max_state_dims: BTreeMap::from([("Pair".to_owned(), 2)]),
            ..PlanObsRequest::default()
        },
    )
    .unwrap();
    assert_eq!(e_rev_ok.verdict, Verdict::Established, "{e_rev_ok:?}");

    // (x, y) トレースを rev_xy と比較すると座標順反転を検出して Refuted
    let (e_rev_bad, _) = compile_and_run_plan_obs(
        &ctx_h,
        &PlanObsRequest {
            mode: PlanObsMode::FromTrace,
            trace: Some("tr_xy".to_owned()),
            compare: Some("FibLaw".to_owned()),
            exposes: vec!["FibLaw.rev_xy".to_owned()],
            max_state_dims: BTreeMap::from([("Pair".to_owned(), 2)]),
            ..PlanObsRequest::default()
        },
    )
    .unwrap();
    assert_eq!(e_rev_bad.verdict, Verdict::Refuted, "{e_rev_bad:?}");

    // 複合線形 reads (p.x + p.y, p.x - p.y) は正対して Established、素の (x,y) は Refuted
    let (e_lin_ok, _) = compile_and_run_plan_obs(
        &ctx_h,
        &PlanObsRequest {
            mode: PlanObsMode::FromTrace,
            trace: Some("tr_lin".to_owned()),
            compare: Some("FibLaw".to_owned()),
            exposes: vec!["FibLaw.lin_xy".to_owned()],
            max_state_dims: BTreeMap::from([("Pair".to_owned(), 2)]),
            ..PlanObsRequest::default()
        },
    )
    .unwrap();
    assert_eq!(e_lin_ok.verdict, Verdict::Established, "{e_lin_ok:?}");

    let (e_lin_bad, _) = compile_and_run_plan_obs(
        &ctx_h,
        &PlanObsRequest {
            mode: PlanObsMode::FromTrace,
            trace: Some("tr_xy".to_owned()),
            compare: Some("FibLaw".to_owned()),
            exposes: vec!["FibLaw.lin_xy".to_owned()],
            max_state_dims: BTreeMap::from([("Pair".to_owned(), 2)]),
            ..PlanObsRequest::default()
        },
    )
    .unwrap();
    assert_eq!(e_lin_bad.verdict, Verdict::Refuted, "{e_lin_bad:?}");

    // when ガード付き expose はフェイルクローズ (exit 2)
    let (e_guard_ex, _) = compile_and_run_plan_obs(
        &ctx_h,
        &PlanObsRequest {
            mode: PlanObsMode::FromTrace,
            trace: Some("tr_xy".to_owned()),
            compare: Some("FibLaw".to_owned()),
            exposes: vec!["FibLaw.guarded_xy".to_owned()],
            max_state_dims: BTreeMap::from([("Pair".to_owned(), 2)]),
            ..PlanObsRequest::default()
        },
    )
    .unwrap();
    assert_eq!(e_guard_ex.verdict, Verdict::Undetermined);
    assert_eq!(e_guard_ex.exit_code, 2);

    // 多引数 operation と 非スカラー post_assign はフェイルクローズ (exit 2)
    for (tr_id, mod_id) in [("tr_multi_op", "MultiOpLaw"), ("tr_bool_mut", "BoolMutLaw")] {
        let (e_op, _) = compile_and_run_plan_obs(
            &ctx_h,
            &PlanObsRequest {
                mode: PlanObsMode::FromTrace,
                trace: Some(tr_id.to_owned()),
                compare: Some(mod_id.to_owned()),
                exposes: vec![format!("{mod_id}.xy")],
                max_state_dims: BTreeMap::from([("Pair".to_owned(), 2)]),
                ..PlanObsRequest::default()
            },
        )
        .unwrap();
        assert_eq!(e_op.verdict, Verdict::Undetermined, "{e_op:?}");
        assert_eq!(e_op.exit_code, 2);
    }

    // 2. Finding 3, 4, 5: --target 省略時 scalar_params、--change fix/多エンティティ、及びゼロスカラー解釈
    let schema_i = r#"
schema R3ISch version 1 {
  entity Cfg "cfg" {
    a: Z "a";
    b: Z "b";
  }
  entity TxtOnly "tx" {
    label: Text "label";
  }
}
"#;
    let law_i = r#"
law R3ILaw using R3ISch {
  invariant optional opt_a(c: Cfg) {
    c.a >= 0
  }
  invariant required bound_k(c: Cfg, k: Z) {
    c.a >= k
  }
  change fix_inv_ch(c: Cfg) {
    fix opt_a;
    allow c.b = 10 cost 1;
  }
  change move_ab(a: Cfg, b: Cfg) {
    allow a.b = b.b cost 1;
  }
}
"#;
    let map_i = r#"
archmap R3IMap using R3ISch {
  origin o observed via static_analysis @ "r3i.rs:10";

  snapshot s_cfg by o {
    subject c1: Cfg { a = 5; b = 1; }
    subject c2: Cfg { a = 5; b = 2; }
  }
  snapshot s_txt by o {
    subject t1: TxtOnly { label = "ok"; }
  }

  interpretation ip_cfg on s_cfg {
    branch b1 by o { c1.a = 5; }
  }
  interpretation ip_txt on s_txt {
    branch b1 by o { }
  }
}
"#;
    let ir_i = compile_inline(schema_i, law_i, map_i);
    let ctx_i = CompileCtx {
        ir: &ir_i,
        state_dir: None,
        control: &Control::unlimited(),
        no_cache: true,
        no_fsync: false,
        source_freshness: SourceFreshness::Fresh,
    };

    // Finding 3: --target 省略時でも required + scalar_params を黙って捨てず Undetermined (exit 2)
    let (e_sc_po, _) = compile_and_run_plan_obs(
        &ctx_i,
        &PlanObsRequest {
            mode: PlanObsMode::Interpretation,
            interpretation: Some("ip_cfg".to_owned()),
            ..PlanObsRequest::default()
        },
    )
    .unwrap();
    assert_eq!(e_sc_po.verdict, Verdict::Undetermined);
    assert_eq!(e_sc_po.exit_code, 2);

    let (e_sc_tr, _) = compile_and_run_triage(
        &ctx_i,
        &TriageRequest {
            snapshot: Some("s_cfg".to_owned()),
            ..TriageRequest::default()
        },
    )
    .unwrap();
    assert_eq!(e_sc_tr.verdict, Verdict::Undetermined);
    assert_eq!(e_sc_tr.exit_code, 2);
    assert!(
        e_sc_tr
            .findings
            .iter()
            .any(|f| f.code == "finite_enumeration_out_of_scope")
    );

    // Finding 4: --change の fix 句および多エンティティ参照は exit 65 でなく Undetermined (exit 2)
    for ch_name in ["R3ILaw.fix_inv_ch", "R3ILaw.move_ab"] {
        let (e_ch, _) = compile_and_run_plan_obs(
            &ctx_i,
            &PlanObsRequest {
                mode: PlanObsMode::Interpretation,
                interpretation: Some("ip_cfg".to_owned()),
                targets: vec!["R3ILaw.opt_a".to_owned()],
                change: Some(ch_name.to_owned()),
                ..PlanObsRequest::default()
            },
        )
        .unwrap();
        assert_eq!(e_ch.verdict, Verdict::Undetermined, "{ch_name}: {e_ch:?}");
        assert_eq!(e_ch.exit_code, 2);
    }

    // Finding 5: ゼロスカラー座標・ターゲットなし・非空分岐で vacuously_true_empty_fiber = false
    let schema_txt = r#"
schema R3TxtSch version 1 {
  entity TxtOnly "tx" {
    label: Text "label";
  }
}
"#;
    let law_txt = r#"
law R3TxtLaw using R3TxtSch {
  invariant optional label_ok(t: TxtOnly) {
    t.label == "ok"
  }
}
"#;
    let map_txt = r#"
archmap R3TxtMap using R3TxtSch {
  origin o observed via static_analysis @ "r3txt.rs:10";
  snapshot s_txt by o {
    subject t1: TxtOnly { label = "ok"; }
  }
  interpretation ip_txt on s_txt {
    branch b1 by o { }
  }
}
"#;
    let ir_txt = compile_inline(schema_txt, law_txt, map_txt);
    let ctx_txt = CompileCtx {
        ir: &ir_txt,
        state_dir: None,
        control: &Control::unlimited(),
        no_cache: true,
        no_fsync: false,
        source_freshness: SourceFreshness::Fresh,
    };
    let (e_zero_sc, _) = compile_and_run_plan_obs(
        &ctx_txt,
        &PlanObsRequest {
            mode: PlanObsMode::Interpretation,
            interpretation: Some("ip_txt".to_owned()),
            ..PlanObsRequest::default()
        },
    )
    .unwrap();
    assert_eq!(e_zero_sc.verdict, Verdict::Undetermined);
    assert_eq!(e_zero_sc.exit_code, 2);
    assert!(
        e_zero_sc
            .findings
            .iter()
            .any(|f| f.code == "applicability_condition_not_met"),
        "{e_zero_sc:?}"
    );
    assert!(
        !e_zero_sc
            .proof_scope
            .as_ref()
            .unwrap()
            .vacuously_true_empty_fiber
    );
}
