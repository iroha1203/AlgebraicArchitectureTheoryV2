//! SHIGURE 計算核・余代数混合・Fp-Gröbner・Hensel-Newton ソルバ統合の回帰テスト。

use crate::common;
use crate::common::compile_inline;
use archsig_common::control::Control;
use archsig_common::test_support::TempDir;
use archsig_compiler::ComposeRequest;
use archsig_compiler::PlanObsMode;
use archsig_compiler::PlanObsRequest;
use archsig_compiler::SolveMode;
use archsig_compiler::SolveRequest;
use archsig_compiler::VerifyMode;
use archsig_compiler::VerifyRequest;
use archsig_compiler::compile_and_run_compose;
use archsig_compiler::compile_and_run_plan_obs;
use archsig_compiler::compile_and_run_solve;
use archsig_compiler::compile_and_run_verify;
use archsig_ir::NextAction;
use archsig_ir::UndeterminedCode;
use archsig_ir::UnifiedIr;
use archsig_ir::Verdict;
use archsig_ir::WireJsonExt;
use std::path::Path;

// --- merged from issue6928_shigure_kernels ---

fn run_ver(
    ir: &archsig_ir::UnifiedIr,
    req: &VerifyRequest,
) -> (archsig_ir::ResponseEnvelope, archsig_ir::EvidenceDoc) {
    let _ctx_ctl = Control::unlimited();
    let ctx = common::test_ctx(ir, &_ctx_ctl);
    compile_and_run_verify(&ctx, req).expect("verify")
}

#[test]
fn ac1_open_domain_collection_owned_type_wide_and_affine_restriction() {
    let schema = r#"
schema Org version 1 {
  entity Dept "部門" { id: Z "ID"; }
  entity Emp owned by owner: Dept "社員" {
    dept: Ref<Dept> "部門";
    budget: Z "予算";
  }
}
"#;
    let law = r#"
law R using Org {
  invariant required all_positive(e: Emp) {
    forall x: Emp . x.budget >= 0
  }
  invariant required dept_positive(d: Ref<Dept>) {
    forall x: Emp . (x.dept == d) implies (x.budget >= 0)
  }
  invariant required owned_or_col(d: Dept) {
    (forall y in owned<Emp>(d) . y.budget >= 0) and
    (forall y in [d] . true)
  }
}
"#;
    let map_uncovered = r#"
archmap M using Org {
  origin o observed via static_analysis @ "org.rs:1-4";
  snapshot s0 by o {
    subject d1: Dept { id = 1; }
    subject e1: Emp owned by d1 { dept = d1; budget = 10; }
  }
}
"#;
    let ir_uncov = compile_inline(schema, law, map_uncovered);

    // 1. 型全体全称 (`all_positive`) で `complete Emp` が欠落 -> Undetermined (unobserved_dependency)
    let (env_uncov, ev_uncov) = run_ver(
        &ir_uncov,
        &VerifyRequest {
            snapshot: Some("s0".to_owned()),
            targets: vec!["R.all_positive".to_owned()],
            ..VerifyRequest::default()
        },
    );
    assert_eq!(env_uncov.verdict, Verdict::Undetermined);
    assert_eq!(
        env_uncov.findings[0].code,
        UndeterminedCode::UnobservedDependency.as_str()
    );
    assert!(env_uncov.next_actions.iter().any(|a| matches!(
        a,
        NextAction::RunCommand { command, .. } if command.contains("--complete")
    )));
    let od_uncov = ev_uncov.certificates["open_domain"]
        .as_obj("open_domain")
        .unwrap();
    assert!(od_uncov["has_type_wide_forall"].as_bool("b").unwrap());
    assert!(!od_uncov["all_covered"].as_bool("b").unwrap());
    assert!(
        !od_uncov["shigure_open_domain"].as_obj("sh").unwrap()["all_fibers_locally_exhaustive"]
            .as_bool("b")
            .unwrap()
    );

    // 2. フィルタ付き `dept_positive` で `complete Emp where dept == d1` 欠落 -> Undetermined, 記録後は Established
    let (env_fib_uncov, _) = run_ver(
        &ir_uncov,
        &VerifyRequest {
            snapshot: Some("s0".to_owned()),
            targets: vec!["R.dept_positive".to_owned()],
            ..VerifyRequest::default()
        },
    );
    assert_eq!(env_fib_uncov.verdict, Verdict::Undetermined);

    let map_covered = r#"
archmap M using Org {
  origin o observed via static_analysis @ "org.rs:1-4";
  snapshot s0 by o {
    subject d1: Dept { id = 1; }
    subject e1: Emp owned by d1 { dept = d1; budget = 10; }
    complete Emp by o @ "org.rs:1-4";
    complete Emp where dept == d1 by o @ "org.rs:1-4";
  }
}
"#;
    let ir_cov = compile_inline(schema, law, map_covered);
    let (env_cov, ev_cov) = run_ver(
        &ir_cov,
        &VerifyRequest {
            snapshot: Some("s0".to_owned()),
            targets: vec!["R.all_positive".to_owned(), "R.dept_positive".to_owned()],
            ..VerifyRequest::default()
        },
    );
    assert_eq!(env_cov.verdict, Verdict::Established, "cov={env_cov:?}");
    let od_cov = ev_cov.certificates["open_domain"]
        .as_obj("open_domain")
        .unwrap();
    assert!(od_cov["all_covered"].as_bool("b").unwrap());
    assert!(
        od_cov["shigure_open_domain"].as_obj("sh").unwrap()["all_fibers_locally_exhaustive"]
            .as_bool("b")
            .unwrap()
    );

    let (env_owned, ev_owned) = run_ver(
        &ir_uncov,
        &VerifyRequest {
            snapshot: Some("s0".to_owned()),
            targets: vec!["R.owned_or_col".to_owned()],
            ..VerifyRequest::default()
        },
    );
    assert_eq!(
        env_owned.verdict,
        Verdict::Established,
        "owned={env_owned:?}"
    );
    let od_owned = ev_owned.certificates["open_domain"]
        .as_obj("open_domain")
        .unwrap();
    assert_eq!(od_owned["collection_foralls"].as_u64("c").unwrap(), 1);
    assert_eq!(od_owned["owned_foralls"].as_u64("o").unwrap(), 1);

    // 3. 具体反例時は `complete` が無くても `Refuted` を保存する
    let map_refuted = r#"
archmap M using Org {
  origin o observed via static_analysis @ "org.rs:1-4";
  snapshot s_bad by o {
    subject d1: Dept { id = 1; }
    subject e1: Emp owned by d1 { dept = d1; budget = -5; }
  }
}
"#;
    let ir_ref = compile_inline(schema, law, map_refuted);
    let (env_ref, ev_ref) = run_ver(
        &ir_ref,
        &VerifyRequest {
            snapshot: Some("s_bad".to_owned()),
            targets: vec!["R.all_positive".to_owned()],
            ..VerifyRequest::default()
        },
    );
    assert_eq!(env_ref.verdict, Verdict::Refuted);
    let od_ref = ev_ref.certificates["open_domain"]
        .as_obj("open_domain")
        .unwrap();
    assert!(od_ref["refutation_preserved"].as_bool("b").unwrap());

    // 4. アフィン部分提示に `affine_restriction` が接続される
    let sch_aff = r#"
schema Aff version 1 {
  entity Cell "c" { x: Q "x"; y: Q "y"; }
}
"#;
    let law_aff = r#"
law AffLaw using Aff {
  invariant required sum_eq(c: Cell) { c.x + c.y == 10 }
}
"#;
    let map_aff = r#"
archmap AffMap using Aff {
  origin o observed via static_analysis @ "aff.rs:1";
  snapshot s by o {
    subject c1: Cell { x = 3; }
  }
}
"#;
    let ir_aff = compile_inline(sch_aff, law_aff, map_aff);
    let (env_aff, ev_aff) = run_ver(
        &ir_aff,
        &VerifyRequest {
            snapshot: Some("s".to_owned()),
            targets: vec!["AffLaw.sum_eq".to_owned()],
            ..VerifyRequest::default()
        },
    );
    assert_eq!(env_aff.verdict, Verdict::Undetermined);
    let p_cert = ev_aff.certificates["partial"].as_obj("partial").unwrap();
    let od_aff = p_cert
        .get("open_domain")
        .expect("affine open_domain present");
    assert!(
        od_aff
            .as_obj("od")
            .unwrap()
            .contains_key("affine_unique_repair_exists")
    );

    // 5. 欠測併存 (`partial` 経路) でも `complete` 欠落の型全体 `forall` は Established にならず Undetermined
    let sch_mix = r#"
schema OrgMix version 1 {
  entity Emp "社員" {
    active: Bool "有効";
    budget: Z "予算";
  }
}
"#;
    let law_mixed = r#"
law RMixed using OrgMix {
  invariant required flag_tautology(e: Emp) {
    e.active == true or e.active == false
  }
  invariant required all_positive(e: Emp) {
    forall x: Emp . x.budget >= 0
  }
  invariant required eq_false_exists(e: Emp) {
    (exists x: Emp . x.budget < 0) == false
  }
}
"#;
    let map_mixed = r#"
archmap MMixed using OrgMix {
  origin o observed via static_analysis @ "org.rs:1-4";
  snapshot s_part by o {
    subject e1: Emp { active = true; budget = 10; }
    subject e2: Emp { budget = 10; }
  }
  snapshot s_ground by o {
    subject e1: Emp { active = true; budget = 10; }
  }
}
"#;
    let ir_mixed = compile_inline(sch_mix, law_mixed, map_mixed);
    let (env_mixed, ev_mixed) = run_ver(
        &ir_mixed,
        &VerifyRequest {
            snapshot: Some("s_part".to_owned()),
            targets: vec![
                "RMixed.flag_tautology".to_owned(),
                "RMixed.all_positive".to_owned(),
            ],
            ..VerifyRequest::default()
        },
    );
    assert_eq!(env_mixed.verdict, Verdict::Undetermined);
    assert_eq!(
        env_mixed.findings[0].code,
        UndeterminedCode::UnobservedDependency.as_str()
    );
    assert!(ev_mixed.certificates.contains_key("open_domain"));
    assert!(env_mixed.next_actions.iter().any(|a| matches!(
        a,
        NextAction::RunCommand { command, .. } if command.contains("--origin <origin>")
    )));

    // 6. `(exists x: Emp . x.budget < 0) == false` は反転極性として type-wide universal に捕捉される
    let (env_eqf, _) = run_ver(
        &ir_mixed,
        &VerifyRequest {
            snapshot: Some("s_ground".to_owned()),
            targets: vec!["RMixed.eq_false_exists".to_owned()],
            ..VerifyRequest::default()
        },
    );
    assert_eq!(env_eqf.verdict, Verdict::Undetermined);
    assert_eq!(
        env_eqf.findings[0].code,
        UndeterminedCode::UnobservedDependency.as_str()
    );
    assert!(env_eqf.next_actions.iter().any(|a| matches!(
        a,
        NextAction::RunCommand { command, .. } if command.contains("--complete")
    )));

    // 7. フィルタ対象型 Dept が 0 件のときは complete Dept を要求し、追加後は Established
    let map_zero_dept = r#"
archmap MZero using Org {
  origin o observed via static_analysis @ "org.rs:1-4";
  snapshot s_zero by o {
    complete Emp by o @ "org.rs:1-4";
  }
}
"#;
    // Empty snapshot on Dept/Emp with no complete Dept when filter target type is 0 subjects
    let map_zero_need_dept = r#"
archmap MZeroDept using Org {
  origin o observed via static_analysis @ "org.rs:1-4";
  snapshot s_zero by o { }
}
"#;
    let ir_zero = compile_inline(schema, law, map_zero_need_dept);
    let (env_zero, _) = run_ver(
        &ir_zero,
        &VerifyRequest {
            snapshot: Some("s_zero".to_owned()),
            targets: vec!["R.dept_positive".to_owned()],
            ..VerifyRequest::default()
        },
    );
    assert_eq!(env_zero.verdict, Verdict::Undetermined);
    assert!(env_zero.next_actions.iter().any(|a| matches!(
        a,
        NextAction::RunCommand { command, .. } if command.contains("--complete Org.Dept") && command.contains("--origin")
    )));

    let map_zero_cov = r#"
archmap MZeroCov using Org {
  origin o observed via static_analysis @ "org.rs:1-4";
  snapshot s_zero by o {
    complete Org.Dept by o @ "org.rs:1-4";
  }
}
"#;
    let ir_zero_cov = compile_inline(schema, law, map_zero_cov);
    let (env_zero_cov, _) = run_ver(
        &ir_zero_cov,
        &VerifyRequest {
            snapshot: Some("s_zero".to_owned()),
            targets: vec!["R.dept_positive".to_owned()],
            ..VerifyRequest::default()
        },
    );
    assert_eq!(
        env_zero_cov.verdict,
        Verdict::Established,
        "zero_cov={env_zero_cov:?}"
    );

    // 8. 反証側開領域: `exists x: Emp . x.budget < 0`（全件 >= 0）で complete Emp 欠落時は Refuted にせず Undetermined、記録後は Refuted
    let law_neg = r#"
law RNeg using OrgMix {
  invariant required exists_neg(e: Emp) { exists x: Emp . x.budget < 0 }
  invariant required when_exists(e: Emp) when (exists x: Emp . x.budget >= 0) { e.active == true }
  view has_neg(e: Emp): Bool = exists x: Emp . x.budget < 0;
  invariant required view_eq(e: Emp) { has_neg(e) == has_neg(e) }
}
"#;
    let map_neg_uncov = r#"
archmap MNegUncov using OrgMix {
  origin o observed via static_analysis @ "org.rs:1";
  snapshot s0 by o { subject e1: Emp { active = true; budget = 5; } }
}
"#;
    let map_neg_cov = r#"
archmap MNegCov using OrgMix {
  origin o observed via static_analysis @ "org.rs:1";
  snapshot s0 by o {
    subject e1: Emp { active = true; budget = 5; }
    complete Emp by o @ "org.rs:1";
  }
}
"#;
    let ir_nu = compile_inline(sch_mix, law_neg, map_neg_uncov);
    let ir_nc = compile_inline(sch_mix, law_neg, map_neg_cov);
    assert_eq!(
        run_ver(
            &ir_nu,
            &VerifyRequest {
                snapshot: Some("s0".to_owned()),
                targets: vec!["RNeg.exists_neg".to_owned()],
                ..VerifyRequest::default()
            }
        )
        .0
        .verdict,
        Verdict::Undetermined
    );
    assert_eq!(
        run_ver(
            &ir_nc,
            &VerifyRequest {
                snapshot: Some("s0".to_owned()),
                targets: vec!["RNeg.exists_neg".to_owned()],
                ..VerifyRequest::default()
            }
        )
        .0
        .verdict,
        Verdict::Refuted
    );
    assert_eq!(
        run_ver(
            &ir_nu,
            &VerifyRequest {
                snapshot: Some("s0".to_owned()),
                targets: vec!["RNeg.when_exists".to_owned()],
                ..VerifyRequest::default()
            }
        )
        .0
        .verdict,
        Verdict::Undetermined
    );
    assert_eq!(
        run_ver(
            &ir_nu,
            &VerifyRequest {
                snapshot: Some("s0".to_owned()),
                targets: vec!["RNeg.view_eq".to_owned()],
                ..VerifyRequest::default()
            }
        )
        .0
        .verdict,
        Verdict::Undetermined
    );
    let _ = (ir_zero, map_zero_dept);
}

#[test]
fn ac2_quantifier_hierarchy_e_u_g_q_in_solve_plan_obs_and_verify() {
    let dir = TempDir::try_new("qh_4tier").unwrap();
    let schema = r#"
schema S version 1 {
  data Mode "mode" { Safe "safe"; Fast "fast"; }
  entity Node "node" {
    flag: Bool "flag";
    mode: Mode "mode";
    aux: Bool "aux";
  }
}
"#;
    let law = r#"
law L using S {
  invariant required ok_rule(n: Node) {
    (n.flag == true and n.mode == Mode.Safe) or (n.flag == false and n.mode == Mode.Fast)
  }
  invariant required unique_common(n: Node) {
    (n.flag == true or n.flag == false) and (n.mode == Mode.Safe)
  }
  invariant required impossible_all(n: Node) {
    n.flag == true and n.flag == false and (n.mode == Mode.Safe or n.mode == Mode.Fast)
  }
  change fix_mode(n: Node) {
    allow n.mode = Mode.Safe cost 1;
    allow n.mode = Mode.Fast cost 1;
    fix n.flag;
    fix n.aux;
  }
}
"#;
    let map = r#"
archmap M using S {
  origin o observed via static_analysis @ "n.rs:1";
  snapshot s by o {
    subject n1: Node { mode = Mode.Safe; }
  }
}
"#;
    let ir = compile_inline(schema, law, map);
    let _ctx_ctl = Control::unlimited();
    let ctx = common::test_ctx_with_state(&ir, Some(&dir.path), &_ctx_ctl);

    // 1. 分岐するケース (`ok_rule` + 未観測 `flag, aux`): E=true, U=true, G=false, Q=false, required_slot_sets 抽出
    let (env_cont, ev_cont) = compile_and_run_solve(
        &ctx,
        &SolveRequest {
            snapshot: Some("s".to_owned()),
            change: "L.fix_mode".to_owned(),
            targets: vec!["L.ok_rule".to_owned()],
            ..SolveRequest::default()
        },
    )
    .expect("solve contingent");
    assert_eq!(env_cont.verdict, Verdict::Undetermined);
    let qh = ev_cont.certificates["quantifier_hierarchy"]
        .as_obj("qh")
        .unwrap();
    assert!(qh["E"].as_bool("b").unwrap());
    assert!(!qh["Q"].as_bool("b").unwrap());
    assert!(qh["g_iff_u_and_q_verified"].as_bool("b").unwrap());
    let req_sets = qh["required_slot_sets"].as_arr("req").unwrap();
    assert!(!req_sets.is_empty());

    // 2. 全補完で共通一意解が存在 (`unique_common`) -> Q=true -> Established
    let (env_q, ev_q) = compile_and_run_solve(
        &ctx,
        &SolveRequest {
            snapshot: Some("s".to_owned()),
            change: "L.fix_mode".to_owned(),
            targets: vec!["L.unique_common".to_owned()],
            ..SolveRequest::default()
        },
    )
    .expect("solve unique_common");
    assert_eq!(env_q.verdict, Verdict::Established, "env_q={env_q:?}");
    assert_eq!(env_q.candidates.len(), 1);
    assert!(
        ev_q.certificates["quantifier_hierarchy"]
            .as_obj("qh")
            .unwrap()["Q"]
            .as_bool("b")
            .unwrap()
    );

    // 3. 全補完で修復不可 (`impossible_all`) -> Refuted
    let (env_imp, ev_imp) = compile_and_run_solve(
        &ctx,
        &SolveRequest {
            snapshot: Some("s".to_owned()),
            change: "L.fix_mode".to_owned(),
            targets: vec!["L.impossible_all".to_owned()],
            ..SolveRequest::default()
        },
    )
    .expect("solve impossible_all");
    assert_eq!(env_imp.verdict, Verdict::Refuted);
    assert!(
        !ev_imp.certificates["quantifier_hierarchy"]
            .as_obj("qh")
            .unwrap()["E"]
            .as_bool("b")
            .unwrap()
    );

    // 4. `plan-obs` でも `quantifier_hierarchy` 出力
    let (env_po, ev_po) = compile_and_run_plan_obs(
        &ctx,
        &PlanObsRequest {
            mode: PlanObsMode::Needed,
            snapshot: Some("s".to_owned()),
            targets: vec!["L.ok_rule".to_owned()],
            change: Some("L.fix_mode".to_owned()),
            ..PlanObsRequest::default()
        },
    )
    .expect("plan-obs");
    assert_eq!(env_po.verdict, Verdict::Established);
    assert!(
        ev_po.certificates["quantifier_hierarchy"]
            .as_obj("qh")
            .unwrap()["g_iff_u_and_q_verified"]
            .as_bool("b")
            .unwrap()
    );

    // 5. `verify` partial でも `partial.quantifier_hierarchy` 出力
    let (env_vp, ev_vp) = run_ver(
        &ir,
        &VerifyRequest {
            snapshot: Some("s".to_owned()),
            targets: vec!["L.ok_rule".to_owned()],
            ..VerifyRequest::default()
        },
    );
    assert_eq!(env_vp.verdict, Verdict::Undetermined, "env_vp={env_vp:?}");
    let partial_doc = ev_vp.certificates["partial"].as_obj("partial").unwrap();
    assert!(partial_doc.contains_key("quantifier_hierarchy"));
}

// --- merged from issue6928_shigure_kernels_compose ---

#[test]
fn ac3_compose_migrate_groupoid_equal_cost_and_protocol_direct_switch() {
    let schema = r#"
schema Svc version 1 {
  entity Server "srv" {
    busy: Q "busy";
    v: Q "v";
  }
}
"#;
    let law = r#"
law MigLaw using Svc {
  operation op_drain(s: Server) when s.busy == 1 {
    s.busy' = 0;
  }
  operation op_switch(s: Server) when s.busy == 0 {
    s.v' = s.v + 1;
  }
  operation op_fast_a(s: Server) { s.v' = s.v + 1; }
  operation op_fast_b(s: Server) { s.v' = s.v + 1; }

  // 等費用代替経路 + 並列同型ステップ
  migration multi_opt(s: Server) {
    max_steps 2;
    phase p0 resource 1;
    phase p1 resource 1;
    phase p2 resource 1;
    step path_a1 from p0 to p1 changes [s.v] cost 1 width 1;
    step path_a2 from p0 to p1 changes [s.busy] cost 1 width 1;
    step path_end from p1 to p2 changes [s.v] cost 1 width 1;
  }

  // 直接切替のみ（active: busy==1 -> idle: busy==0 を 1 ステップ恒等で切替しようとして違反）
  migration unsafe_direct(s: Server) {
    max_steps 1;
    phase active resource 1 when s.busy == 1;
    phase idle resource 1 when s.busy == 0;
    step direct_hop from active to idle changes [s.v] cost 1 width 1;
  }

  // 安全な 2 ステップ移行（active -> draining -> idle、ただし長さ 1 の直接切替は禁止検証される）
  migration safe_drain(s: Server) {
    max_steps 2;
    phase active resource 1 when s.busy == 1;
    phase draining resource 1;
    phase idle resource 1 when s.busy == 0;
    step do_drain from active to draining via op_drain changes [s.busy] cost 1 width 1;
    step do_switch from draining to idle via op_switch changes [s.v] cost 1 width 1;
  }
}
"#;
    let map = r#"
archmap M using Svc {
  origin o observed via static_analysis @ "srv.rs:1";
  snapshot s0 by o {
    subject srv0: Server { busy = 1; v = 0; }
  }
}
"#;
    let ir = compile_inline(schema, law, map);
    let _ctx_ctl = Control::unlimited();
    let ctx = common::test_ctx(&ir, &_ctx_ctl);

    // 1. 等費用代替最適経路 (`multi_opt`: path_a1->path_end と path_a2->path_end) + groupoid_verified
    let (env_opt, ev_opt) = compile_and_run_compose(
        &ctx,
        &ComposeRequest::Migrate {
            correspondences: Vec::new(),
            snapshots: Vec::new(),
            migration: Some("MigLaw.multi_opt".to_owned()),
            max_steps: Some(2),
            from_phase: None,
            to_phase: None,
            require_full_domain: false,
        },
    )
    .expect("migrate multi_opt");
    assert_eq!(env_opt.verdict, Verdict::Established, "opt={env_opt:?}");
    assert!(
        env_opt.candidates.len() >= 2,
        "expected >= 2 equal-cost optimal candidates, got {:?}",
        env_opt.candidates
    );
    let tg = ev_opt.certificates["migration_plan"].as_obj("mp").unwrap()["migration_plan"]
        .as_obj("mp_detail")
        .unwrap()["tree_groupoid"]
        .as_obj("tg")
        .unwrap();
    let grp = tg["groupoid"].as_obj("grp").unwrap();
    assert!(grp["groupoid_verified"].as_bool("b").unwrap());
    assert!(grp["cost_invariance_verified"].as_bool("b").unwrap());

    // 2. `unsafe_direct`: 稼働中直接切替違反を検知して Refuted
    let (env_bad, ev_bad) = compile_and_run_compose(
        &ctx,
        &ComposeRequest::Migrate {
            correspondences: Vec::new(),
            snapshots: Vec::new(),
            migration: Some("MigLaw.unsafe_direct".to_owned()),
            max_steps: Some(1),
            from_phase: None,
            to_phase: None,
            require_full_domain: false,
        },
    )
    .expect("migrate unsafe_direct");
    assert_eq!(env_bad.verdict, Verdict::Refuted, "bad={env_bad:?}");
    assert!(env_bad.findings.iter().any(
        |f| f.code == "protocol_direct_switch_rejected" || f.code == "migrate_protocol_refuted"
    ));
    assert!(
        ev_bad.certificates["protocol_direct_switch"]
            .as_obj("pds")
            .unwrap()["direct_switch_rejected"]
            .as_bool("b")
            .unwrap()
    );

    // 3. `safe_drain`: 1 ステップ直接切替は拒否されつつ、2 ステップ経路が Established
    let (env_safe, ev_safe) = compile_and_run_compose(
        &ctx,
        &ComposeRequest::Migrate {
            correspondences: Vec::new(),
            snapshots: Vec::new(),
            migration: Some("MigLaw.safe_drain".to_owned()),
            max_steps: Some(2),
            from_phase: None,
            to_phase: None,
            require_full_domain: false,
        },
    )
    .expect("migrate safe_drain");
    assert_eq!(env_safe.verdict, Verdict::Established, "safe={env_safe:?}");
    assert!(
        ev_safe.certificates["protocol_direct_switch"]
            .as_obj("pds")
            .unwrap()["direct_switch_rejected"]
            .as_bool("b")
            .unwrap()
    );

    // 4. 危険 1 段直接ステップと安全 2 段経路が併存する場合:
    //    Established かつ危険 1 段を候補から除外し、Warning `protocol_direct_switch_rejected` を出力
    let law_mixed_mig = r#"
law MixedMig using Svc {
  operation drain_step(s: Server) when s.busy == 1 { s.busy' = 0; }
  operation finish_idle(s: Server) when s.busy == 0 { s.busy' = 0; }
  operation keep_busy(s: Server) { s.busy' = s.busy; }

  migration mixed(s: Server) {
    max_steps 2;
    phase active resource 1 when s.busy == 1;
    phase drained resource 1 when s.busy == 0;
    phase idle resource 1 when s.busy == 0;
    step unsafe_direct from active to idle via keep_busy changes [s.busy] cost 1 width 1;
    step safe_drain from active to drained via drain_step changes [s.busy] cost 2 width 1;
    step safe_finish from drained to idle via finish_idle changes [s.busy] cost 2 width 1;
  }

  migration mid_violate(s: Server) {
    max_steps 2;
    phase active resource 1 when s.busy == 1;
    phase mid_req_zero resource 1 when s.busy == 0;
    phase idle resource 1 when s.busy == 0;
    step s1 from active to mid_req_zero via keep_busy changes [s.busy] cost 1 width 1;
    step s2 from mid_req_zero to idle via drain_step changes [s.busy] cost 1 width 1;
  }

  migration ineq_guard(s: Server) {
    max_steps 1;
    phase active resource 1 when s.busy >= 1;
    phase idle resource 1 when s.busy == 0;
    step hop from active to idle via drain_step changes [s.busy] cost 1 width 1;
  }
}
"#;
    let ir_mm = compile_inline(schema, law_mixed_mig, map);
    let _ctx_mm_ctl = Control::unlimited();
    let ctx_mm = common::test_ctx(&ir_mm, &_ctx_mm_ctl);

    let (env_mixed, _) = compile_and_run_compose(
        &ctx_mm,
        &ComposeRequest::Migrate {
            correspondences: Vec::new(),
            snapshots: Vec::new(),
            migration: Some("MixedMig.mixed".to_owned()),
            max_steps: Some(2),
            from_phase: None,
            to_phase: None,
            require_full_domain: false,
        },
    )
    .expect("migrate mixed");
    assert_eq!(
        env_mixed.verdict,
        Verdict::Established,
        "mixed={env_mixed:?}"
    );
    assert!(
        env_mixed
            .findings
            .iter()
            .any(|f| f.code == "protocol_direct_switch_rejected"
                && f.severity == archsig_ir::Severity::Warning)
    );
    assert!(!env_mixed.candidates.is_empty());
    for c in &env_mixed.candidates {
        assert!(
            !c.label.contains("unsafe_direct"),
            "dangerous direct step leaked into candidates: {:?}",
            c.label
        );
    }

    // 5. 中間フェーズ `when` 違反は検出されて Refuted
    let (env_mid, _) = compile_and_run_compose(
        &ctx_mm,
        &ComposeRequest::Migrate {
            correspondences: Vec::new(),
            snapshots: Vec::new(),
            migration: Some("MixedMig.mid_violate".to_owned()),
            max_steps: Some(2),
            from_phase: None,
            to_phase: None,
            require_full_domain: false,
        },
    )
    .expect("migrate mid_violate");
    assert_eq!(env_mid.verdict, Verdict::Refuted, "mid={env_mid:?}");

    // 6. 非多項式不等式 `when` ガードはサイレント脱落させず Undetermined (`ApplicabilityConditionNotMet`)
    let (env_ineq, _) = compile_and_run_compose(
        &ctx_mm,
        &ComposeRequest::Migrate {
            correspondences: Vec::new(),
            snapshots: Vec::new(),
            migration: Some("MixedMig.ineq_guard".to_owned()),
            max_steps: Some(1),
            from_phase: None,
            to_phase: None,
            require_full_domain: false,
        },
    )
    .expect("migrate ineq_guard");
    assert_eq!(env_ineq.verdict, Verdict::Undetermined, "ineq={env_ineq:?}");
    assert_eq!(
        env_ineq.findings[0].code,
        UndeterminedCode::ApplicabilityConditionNotMet.as_str()
    );
}

#[test]
fn ac4_closed_scope_multipatch_non_identity_transport_and_ambient_extension() {
    let schema = r#"
schema Coupled version 1 {
  entity Left "left" { x: Q "x"; }
  entity Right "right" { y: Q "y"; z: Q "z"; }
}
"#;
    let law_no_amb = r#"
law ClosedLaw using Coupled {
  expose patch_left(l: Left) {
    reads l.x;
  }
  expose patch_right(r: Right) {
    reads r.y;
  }
  invariant required sum_ok(l: Left, r: Right) {
    2 * l.x + 3 * r.y == 10
  }
  change only_fixed(l: Left, r: Right) {
    fix l.x;
    fix r.y;
  }
}
"#;
    let law_with_amb = r#"
law ClosedAmbLaw using Coupled {
  expose patch_left(l: Left) {
    reads l.x;
  }
  expose patch_right(r: Right) {
    reads r.y;
  }
  invariant required sum_ok(l: Left, r: Right) {
    2 * l.x + 3 * r.y == 10
  }
  invariant required amb_z_ok(r: Right) {
    5 * r.z == 15
  }
  change only_fixed(l: Left, r: Right) {
    allow r.z = 0 cost 1;
    fix l.x;
    fix r.y;
  }
}
"#;
    let map = r#"
archmap ClosedMap using Coupled {
  origin o observed via static_analysis @ "coupled.rs:1-5";
  snapshot s0 by o {
    subject l1: Left { x = 1; }
    subject r1: Right { y = 1; z = 1; }
  }
}
"#;
    // 1. 周囲不変条件なし -> ambient_pullback_verified は None (Null) で安易な恒真を返さない
    let ir_no_amb = compile_inline(schema, law_no_amb, map);
    let (env_na, ev_na) = run_ver(
        &ir_no_amb,
        &VerifyRequest {
            snapshot: Some("s0".to_owned()),
            targets: vec!["ClosedLaw.sum_ok".to_owned()],
            mode: VerifyMode::ClosedScope {
                exposes: vec![
                    "ClosedLaw.patch_left".to_owned(),
                    "ClosedLaw.patch_right".to_owned(),
                ],
                change: Some("ClosedLaw.only_fixed".to_owned()),
            },
            ..VerifyRequest::default()
        },
    );
    assert_eq!(env_na.verdict, Verdict::Refuted, "env_na={env_na:?}");
    assert!(!env_na.findings[0].locations.is_empty());
    let ci_na = ev_na.certificates["open_repair"].as_obj("or").unwrap()["closed_impossibility"]
        .as_obj("ci")
        .unwrap();
    assert!(ci_na["impossibility_confirmed"].as_bool("b").unwrap());
    assert!(
        !ci_na.contains_key("ambient_pullback_verified"),
        "expected absent ambient_pullback_verified when no ambient invariants exist: {ci_na:?}"
    );

    // 2. 実在の非公開周辺 `required invariant` がある場合 -> ambient_extension が実データから構成され引き戻し検証通過
    let ir_amb = compile_inline(schema, law_with_amb, map);
    let (env, ev) = run_ver(
        &ir_amb,
        &VerifyRequest {
            snapshot: Some("s0".to_owned()),
            targets: vec!["ClosedAmbLaw.sum_ok".to_owned()],
            mode: VerifyMode::ClosedScope {
                exposes: vec![
                    "ClosedAmbLaw.patch_left".to_owned(),
                    "ClosedAmbLaw.patch_right".to_owned(),
                ],
                change: Some("ClosedAmbLaw.only_fixed".to_owned()),
            },
            ..VerifyRequest::default()
        },
    );
    assert_eq!(env.verdict, Verdict::Refuted, "env={env:?}");
    assert!(!env.findings[0].locations.is_empty());
    let or = ev.certificates["open_repair"]
        .as_obj("open_repair")
        .unwrap();
    let ci = or["closed_impossibility"].as_obj("ci").unwrap();
    assert!(ci["impossibility_confirmed"].as_bool("b").unwrap());
    assert!(ci["ambient_pullback_verified"].as_bool("b").unwrap());
    assert!(
        ci["reevaluation"].as_obj("re").unwrap()["matched"]
            .as_bool("b")
            .unwrap()
    );

    // 3. 整数係数環 Z は closed-scope で早期に Undetermined (UnsupportedCoeffRing)
    let sch_z = r#"
schema CoupledZ version 1 {
  entity Left "left" { x: Z "x"; }
}
"#;
    let law_z = r#"
law ClosedZ using CoupledZ {
  expose patch_left(l: Left) { reads l.x; }
  invariant required eq_z(l: Left) { l.x == 10 }
  change fix_z(l: Left) { fix l.x; }
}
"#;
    let map_z = r#"
archmap MapZ using CoupledZ {
  origin o observed via static_analysis @ "cz.rs:1";
  snapshot s0 by o { subject l1: Left { x = 1; } }
}
"#;
    let ir_z = compile_inline(sch_z, law_z, map_z);
    let (env_z, _) = run_ver(
        &ir_z,
        &VerifyRequest {
            snapshot: Some("s0".to_owned()),
            targets: vec!["ClosedZ.eq_z".to_owned()],
            mode: VerifyMode::ClosedScope {
                exposes: vec!["ClosedZ.patch_left".to_owned()],
                change: Some("ClosedZ.fix_z".to_owned()),
            },
            ..VerifyRequest::default()
        },
    );
    assert_eq!(env_z.verdict, Verdict::Undetermined, "env_z={env_z:?}");
    assert_eq!(
        env_z.findings[0].code,
        UndeterminedCode::UnsupportedCoeffRing.as_str()
    );

    // 4. Bool 不変条件 (`ExprClass::Finite`) は closed-scope で UnsupportedCoeffRing ではなく ApplicabilityConditionNotMet
    //    `goal` 付き変更の可解時は誤 Established せず ApplicabilityConditionNotMet、未知 `--target` は Usage エラー
    let sch_fin = "schema FinS version 1 { entity F \"f\" { x: Q \"x\"; b: Bool \"b\"; } }\n";
    let law_fin = r#"
law FinL using FinS {
  expose obs(f: F) { reads f.x, f.b; }
  invariant required bool_inv(f: F) { f.b == true }
  invariant required q_ok(f: F) { f.x == 1 }
  change chg_goal(f: F) { allow f.x = 1 cost 1; goal f.x == 99; }
}
"#;
    let map_fin = r#"
archmap FinM using FinS {
  origin o observed via static_analysis @ "fin.rs:1";
  snapshot s0 by o { subject f1: F { x = 1; b = true; } }
}
"#;
    let ir_fin = compile_inline(sch_fin, law_fin, map_fin);
    let env_fin = run_ver(
        &ir_fin,
        &VerifyRequest {
            snapshot: Some("s0".to_owned()),
            targets: vec!["FinL.bool_inv".to_owned()],
            mode: VerifyMode::ClosedScope {
                exposes: vec!["FinL.obs".to_owned()],
                change: Some("FinL.chg_goal".to_owned()),
            },
            ..VerifyRequest::default()
        },
    )
    .0;
    assert_eq!(env_fin.verdict, Verdict::Undetermined);
    assert_eq!(
        env_fin.findings[0].code,
        UndeterminedCode::ApplicabilityConditionNotMet.as_str()
    );
    let env_goal = run_ver(
        &ir_fin,
        &VerifyRequest {
            snapshot: Some("s0".to_owned()),
            targets: vec!["FinL.q_ok".to_owned()],
            mode: VerifyMode::ClosedScope {
                exposes: vec!["FinL.obs".to_owned()],
                change: Some("FinL.chg_goal".to_owned()),
            },
            ..VerifyRequest::default()
        },
    )
    .0;
    assert_eq!(env_goal.verdict, Verdict::Undetermined);
    assert_eq!(
        env_goal.findings[0].code,
        UndeterminedCode::ApplicabilityConditionNotMet.as_str()
    );
    let err_unk = compile_and_run_verify(
        &common::test_ctx(&ir_fin, &Control::unlimited()),
        &VerifyRequest {
            snapshot: Some("s0".to_owned()),
            targets: vec!["FinL.q_ok".to_owned(), "FinL.does_not_exist".to_owned()],
            mode: VerifyMode::ClosedScope {
                exposes: vec!["FinL.obs".to_owned()],
                change: Some("FinL.chg_goal".to_owned()),
            },
            ..VerifyRequest::default()
        },
    );
    assert!(err_unk.is_err());
}

// --- merged from issue6930_algebra_kernels ---

fn run_solve(
    ir: &UnifiedIr,
    dir: &Path,
    change: &str,
    snap: &str,
) -> (archsig_ir::ResponseEnvelope, archsig_ir::EvidenceDoc) {
    let _ctx_ctl = Control::unlimited();
    let ctx = common::test_ctx_with_state(ir, Some(dir), &_ctx_ctl);
    compile_and_run_solve(
        &ctx,
        &SolveRequest {
            change: change.to_owned(),
            snapshot: Some(snap.to_owned()),
            mode: SolveMode::Standard {
                diagnose: false,
                rational_relax: false,
                max_candidates: Some(8),
            },
            ..SolveRequest::default()
        },
    )
    .unwrap()
}

fn verify_cand(ir: &UnifiedIr, dir: &Path, snap: &str, handle: &str, idx: usize) -> Verdict {
    let _ctx_ctl = Control::unlimited();
    let ctx = common::test_ctx_with_state(ir, Some(dir), &_ctx_ctl);
    let (env, _) = compile_and_run_verify(
        &ctx,
        &VerifyRequest {
            snapshot: Some(snap.to_owned()),
            on_handle: Some(format!("{handle}#{idx}")),
            ..VerifyRequest::default()
        },
    )
    .unwrap();
    env.verdict
}

#[test]
fn issue6930_mixed_discrete_coalgebra_solve_verify_empty_and_nonfinite() {
    let tmp = TempDir::new("issue6930_mix");
    let schema = r#"
schema Hybrid version 1 {
  data Tier "プラン" { Basic "基本"; Pro "上位"; }
  entity Config "設定" {
    tier: Tier "プラン";
    active: Bool "有効";
    limit: Q "上限";
    note: Text "メモ";
  }
}
"#;
    let law = r#"
law HybridLaw using Hybrid {
  invariant required active_limit(c: Config) {
    if c.active then c.limit >= 10 else c.limit == 0
  }

  change tune(c: Config, t: Tier, k: Q) {
    allow c.tier = t cost 1;
    allow c.active = true cost 1;
    allow c.limit = if c.tier == Tier.Basic then (if t == Tier.Pro then k * 2 else k) else 99 cost 1;
    goal c.limit' == 10;
  }

  change mixed_unsat(c: Config, t: Tier, k: Q) {
    allow c.tier = t cost 1;
    allow c.limit = k cost 1;
    goal k == 1 and k == 2;
  }

  change bad_text(c: Config, s: Text, k: Q) {
    allow c.note = s cost 1;
    allow c.limit = k cost 1;
    goal c.limit' == 10;
  }
}
"#;
    let map = r#"
archmap HybridMap using Hybrid {
  origin s observed via static_analysis @ "cfg.rs:1";
  snapshot v0 by s {
    subject cfg: Config { tier = Tier.Basic; active = false; limit = 0; note = "ok"; }
  }
}
"#;
    let ir = compile_inline(schema, law, map);

    // 1. Mixed discrete Tier + continuous Q solved cleanly and passes independent verify --on
    let (env_ok, ev_ok) = run_solve(&ir, &tmp.path, "HybridLaw.tune", "v0");
    assert_eq!(env_ok.verdict, Verdict::Established, "{env_ok:?}");
    assert_eq!(env_ok.candidates.len(), 2);
    assert!(ev_ok.certificates.contains_key("coalgebra_encoding"));
    let h = env_ok.handle.as_deref().unwrap();
    for i in 0..env_ok.candidates.len() {
        let label = &env_ok.candidates[i].label;
        assert!(
            !label.contains("__idem_"),
            "must hide internal indicators: {label}"
        );
        assert_eq!(
            verify_cand(&ir, &tmp.path, "v0", h, i),
            Verdict::Established
        );
    }

    // 2. Global emptiness across all discrete branches -> Refuted + coalgebra_empty_witness
    let (env_no, ev_no) = run_solve(&ir, &tmp.path, "HybridLaw.mixed_unsat", "v0");
    assert_eq!(env_no.verdict, Verdict::Refuted);
    assert!(ev_no.certificates.contains_key("coalgebra_empty_witness"));

    // 3. Mixing non-finite Text param with algebraic solver stays fail-closed Undetermined
    let (env_txt, _) = run_solve(&ir, &tmp.path, "HybridLaw.bad_text", "v0");
    assert_eq!(env_txt.verdict, Verdict::Undetermined);
}

#[test]
fn issue6930_fp_large_prime_groebner_established_and_refuted() {
    let tmp = TempDir::new("issue6930_fp");
    let schema = r#"
schema FpDom version 1 {
  entity Cell "c" {
    v: Fp(1000003) "val";
  }
}
"#;
    let law = r#"
law FpLaw using FpDom {
  change solve_quad(c: Cell, k: Fp(1000003)) {
    allow c.v = k cost 1;
    goal k^2 == (4 mod 1000003);
    invertible k - (2 mod 1000003);
  }

  change empty_quad(c: Cell, k: Fp(1000003)) {
    allow c.v = k cost 1;
    goal k^2 + (1 mod 1000003) == (0 mod 1000003);
  }
}
"#;
    let map = r#"
archmap FpMap using FpDom {
  origin s observed via static_analysis @ "fp.rs:1";
  snapshot v0 by s {
    subject c1: Cell { v = 0 mod 1000003; }
  }
}
"#;
    let ir = compile_inline(schema, law, map);

    // 1. k^2 == 4 (mod 1000003), k - 2 != 0 => unique k = 1000001 mod 1000003
    let (env_ok, ev_ok) = run_solve(&ir, &tmp.path, "FpLaw.solve_quad", "v0");
    assert_eq!(env_ok.verdict, Verdict::Established, "{env_ok:?}");
    assert!(ev_ok.certificates.contains_key("fp_groebner"));
    assert_eq!(env_ok.candidates.len(), 1);
    assert!(env_ok.candidates[0].label.contains("1000001"));
    let h = env_ok.handle.as_deref().unwrap();
    assert_eq!(
        verify_cand(&ir, &tmp.path, "v0", h, 0),
        Verdict::Established
    );

    // 2. k^2 + 1 == 0 (mod 1000003, 1000003 ≡ 3 mod 4) => Refuted
    let (env_no, ev_no) = run_solve(&ir, &tmp.path, "FpLaw.empty_quad", "v0");
    assert_eq!(env_no.verdict, Verdict::Refuted);
    assert!(ev_no.certificates.contains_key("empty_witness"));
}

#[test]
fn issue6930_hensel_newton_z_and_q_soundness_and_refutation() {
    let tmp = TempDir::new("issue6930_hensel");
    let schema_z = r#"
schema ZDom version 1 {
  entity ZBox "zb" { x: Z "x"; }
}
"#;
    let law_z = r#"
law ZLaw using ZDom {
  change obst(b: ZBox, k: Z) {
    allow b.x = k cost 1;
    goal k^2 + 1 == 0;
  }

  change big_root(b: ZBox, k: Z) {
    allow b.x = k cost 1;
    goal k^2 == 123454321;
  }

  change hasse(b: ZBox, k: Z) {
    allow b.x = k cost 1;
    goal (k^2 - 17) * (k^2 - 13) * (k^2 - 221) == 0;
  }
}
"#;
    let map_z = r#"
archmap ZMap using ZDom {
  origin s observed via static_analysis @ "z.rs:1";
  snapshot v0 by s {
    subject b1: ZBox { x = 11100; }
  }
}
"#;
    let ir_z = compile_inline(schema_z, law_z, map_z);

    // 1. k^2 + 1 = 0 over Z => Refuted with hensel_local_obstruction finding + cert
    let (env_obs, ev_obs) = run_solve(&ir_z, &tmp.path, "ZLaw.obst", "v0");
    assert_eq!(env_obs.verdict, Verdict::Refuted, "{env_obs:?}");
    assert!(
        env_obs
            .findings
            .iter()
            .any(|f| f.code == "hensel_local_obstruction")
    );
    assert!(ev_obs.certificates.contains_key("empty_witness"));

    // 2. k^2 == 123454321 from baseline 11100 => Established (±11111) + hensel_newton_lift cert
    let (env_root, ev_root) = run_solve(&ir_z, &tmp.path, "ZLaw.big_root", "v0");
    assert_eq!(env_root.verdict, Verdict::Established, "{env_root:?}");
    assert!(ev_root.certificates.contains_key("hensel_newton_lift"));
    let hz = env_root.handle.as_deref().unwrap();
    assert_eq!(
        verify_cand(&ir_z, &tmp.path, "v0", hz, 0),
        Verdict::Established
    );

    // 3. Hasse counterexample stays fail-closed Undetermined(NonlinearPointExistenceOutOfScope)
    let (env_hasse, _) = run_solve(&ir_z, &tmp.path, "ZLaw.hasse", "v0");
    assert_eq!(env_hasse.verdict, Verdict::Undetermined);
    assert!(
        env_hasse
            .findings
            .iter()
            .any(|f| f.code == UndeterminedCode::NonlinearPointExistenceOutOfScope.as_str()),
        "env_hasse={env_hasse:?}"
    );

    // 4. Q soundness: 4*k^2 - 1 = 0 must NOT falsely refute over Q, instead lifts ±1/2
    let schema_q = r#"
schema QDom version 1 {
  entity QBox "qb" { x: Q "x"; }
}
"#;
    let law_q = r#"
law QLaw using QDom {
  change solve_half(b: QBox, k: Q) {
    allow b.x = k cost 1;
    goal 4 * k^2 == 1;
  }
}
"#;
    let map_q = r#"
archmap QMap using QDom {
  origin s observed via static_analysis @ "q.rs:1";
  snapshot v0 by s {
    subject b1: QBox { x = 0; }
  }
}
"#;
    let ir_q = compile_inline(schema_q, law_q, map_q);
    let (env_q, ev_q) = run_solve(&ir_q, &tmp.path, "QLaw.solve_half", "v0");
    assert_eq!(env_q.verdict, Verdict::Established, "{env_q:?}");
    assert!(ev_q.certificates.contains_key("hensel_newton_lift"));
    let hq = env_q.handle.as_deref().unwrap();
    assert_eq!(
        verify_cand(&ir_q, &tmp.path, "v0", hq, 0),
        Verdict::Established
    );
}
