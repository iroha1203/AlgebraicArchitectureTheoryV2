//! Issue #6928: `compose --migrate`・閉作用域マルチパッチ輸送の SHIGURE 計算核統合テスト（AC3・AC4）。

use crate::common;

use archsig_common::control::Control;
use archsig_compiler::{
    ComposeRequest, VerifyMode, VerifyRequest, compile_and_run_compose, compile_and_run_verify,
};
use archsig_ir::{UndeterminedCode, Verdict, WireJsonExt};
use common::compile_inline;

fn run_ver(
    ir: &archsig_ir::UnifiedIr,
    req: &VerifyRequest,
) -> (archsig_ir::ResponseEnvelope, archsig_ir::EvidenceDoc) {
    let _ctx_ctl = Control::unlimited();
    let ctx = common::test_ctx(ir, &_ctx_ctl);
    compile_and_run_verify(&ctx, req).expect("verify")
}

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
