//! Issue #6933: コンパイラ統合テスト
//! - `compose --compare-reading --coeff-target`: モジュラ定義域膨張リーク（例 14.14）・値写像降下（命題 14.15）・平坦比較（命題 14.16）
//! - `solve --diagnose`: 複数ルール退化交差 $\mathrm{Tor}_1$（例 12.10）vs Koszul 横断交差
//! - `compose --compare-reading`: フレーム不変特性多項式スペクトル整合（構成 16.31・定理 16.32）
//! - `plan-obs --interpretation`: パラメータ付き線形遷移系のモノドロミー大域選択（命題 D.9・例 D.10）
//! - fail-closed リソース上限検査（`ResourceLimitExceeded`）

use crate::common;

use archsig_common::control::Control;
use archsig_compiler::{
    CompileCtx, ComposeRequest, PlanObsMode, PlanObsRequest, SolveMode, SolveRequest,
    compile_and_run_compose, compile_and_run_plan_obs, compile_and_run_solve,
};
use archsig_ir::{Severity, SourceFreshness, UndeterminedCode, Verdict, WireJsonExt};
use common::compile_inline;

fn ctx_for<'a>(ir: &'a archsig_ir::UnifiedIr, control: &'a Control) -> CompileCtx<'a> {
    CompileCtx {
        ir,
        state_dir: None,
        control,
        no_cache: true,
        no_fsync: true,
        source_freshness: SourceFreshness::Fresh,
    }
}

#[test]
fn issue6933_modular_domain_leak_and_prop_14_15_value_descent() {
    let schema = r#"
schema ModSch version 1 {
  entity Pair "pair" {
    x: Z "x";
    y: Z "y";
  }
  entity Cell "cell" {
    x: Z "x";
    out: Z "out";
  }
}
"#;
    let law = r#"
law CoarsePair using ModSch {
  operation op_u(s: Pair) when s.y == 0 {
    s.x' = s.x;
  }
}
law FinePair using ModSch {
  operation op_v(s: Pair) when 2 * s.x - s.y == 0 {
    s.x' = s.x;
  }
}
law EvenBad using ModSch {
  operation half_bad(s: Cell, k: Z) when s.x == 2 * k {
    s.out' = k;
  }
}
law EvenGood using ModSch {
  operation half_good(s: Cell, k: Z) when s.x == 2 * k {
    s.out' = 2 * k;
  }
}
"#;
    let map = r#"
archmap ModMap using ModSch {
  origin o1 observed via static_analysis @ "src/pair.rs:1-20";
  snapshot v0 by o1 {
    subject p0: Pair { x = 0; y = 0; }
    subject c0: Cell { x = 0; out = 0; }
  }
}
"#;
    let ir = compile_inline(schema, law, map);
    let ctrl = Control::unlimited();
    let ctx = ctx_for(&ir, &ctrl);

    // 1. 例 14.14: Z 上で U \cap V = 0 だが Fp(2) では (1, 0) が同時成立にリーク
    let req_fp2 = ComposeRequest::CompareReading {
        coarse: Some("CoarsePair".to_owned()),
        fine: Some("FinePair".to_owned()),
        correspondences: Vec::new(),
        snapshots: vec!["v0".to_owned()],
        coeff_target: Some("Fp(2)".to_owned()),
    };
    let (env_fp2, ev_fp2) = compile_and_run_compose(&ctx, &req_fp2).expect("fp2 run");
    env_fp2.validate(true).expect("env valid");
    assert_eq!(env_fp2.verdict, Verdict::Refuted);
    assert_eq!(env_fp2.findings.len(), 1, "{:?}", env_fp2.findings);
    let leak_f = env_fp2
        .findings
        .iter()
        .find(|f| f.code == "modular_domain_expansion_leak")
        .expect("leak finding");
    assert_eq!(leak_f.severity, Severity::Blocking);
    assert!(!leak_f.locations.is_empty());
    let f_json = leak_f.detail.to_canonical_json_line();
    assert!(f_json.contains("\"intersection_growth_dim\":1"), "{f_json}");
    assert!(f_json.contains("\"tor1_coker_dim\":1"), "{f_json}");
    assert!(f_json.contains("x=1, y=0"), "{f_json}");
    assert!(ev_fp2.certificates.contains_key("modular_domain_transport"));

    // 2. 平坦変更 Z -> Q（命題 14.16）では増分・リークともに 0
    let req_q = ComposeRequest::CompareReading {
        coarse: Some("CoarsePair".to_owned()),
        fine: Some("FinePair".to_owned()),
        correspondences: Vec::new(),
        snapshots: vec!["v0".to_owned()],
        coeff_target: Some("Q".to_owned()),
    };
    let (env_q, ev_q) = compile_and_run_compose(&ctx, &req_q).expect("q run");
    env_q.validate(true).expect("env valid");
    assert_eq!(env_q.verdict, Verdict::Established);
    assert!(env_q.findings.is_empty());
    let cert_q = ev_q.certificates["modular_domain_transport"].to_canonical_json_line();
    assert!(cert_q.contains("\"intersection_growth_dim\":0"), "{cert_q}");

    // 3. 命題 14.15 反例: s.x = 2k, s.out' = k は mod 2 で一意降下失敗
    let req_vfail = ComposeRequest::CompareReading {
        coarse: Some("EvenBad".to_owned()),
        fine: Some("EvenBad".to_owned()),
        correspondences: Vec::new(),
        snapshots: vec!["v0".to_owned()],
        coeff_target: Some("Fp(2)".to_owned()),
    };
    let (env_vf, _) = compile_and_run_compose(&ctx, &req_vfail).expect("vfail run");
    env_vf.validate(true).expect("env valid");
    assert_eq!(env_vf.verdict, Verdict::Refuted);
    let vf = env_vf
        .findings
        .iter()
        .find(|f| f.code == "modular_domain_expansion_leak")
        .expect("value descent fail finding");
    let vf_json = vf.detail.to_canonical_json_line();
    assert!(vf_json.contains("\"value_descent_failure\""), "{vf_json}");
    assert!(
        vf_json.contains("\"value_map_descends\":false"),
        "{vf_json}"
    );

    // 4. 命題 14.15 通過: s.out' = 2k は mod 2 でも一意に降下可能 + 平坦 Q では half_bad も通過
    let req_vok = ComposeRequest::CompareReading {
        coarse: Some("EvenGood".to_owned()),
        fine: Some("EvenGood".to_owned()),
        correspondences: Vec::new(),
        snapshots: vec!["v0".to_owned()],
        coeff_target: Some("Fp(2)".to_owned()),
    };
    let (env_ok, _) = compile_and_run_compose(&ctx, &req_vok).expect("vok run");
    assert_eq!(env_ok.verdict, Verdict::Established);

    let req_vq = ComposeRequest::CompareReading {
        coarse: Some("EvenBad".to_owned()),
        fine: Some("EvenBad".to_owned()),
        correspondences: Vec::new(),
        snapshots: vec!["v0".to_owned()],
        coeff_target: Some("Q".to_owned()),
    };
    let (env_vq, _) = compile_and_run_compose(&ctx, &req_vq).expect("vq run");
    assert_eq!(env_vq.verdict, Verdict::Established);
}

#[test]
fn issue6933_solve_diagnose_derived_tor1_degenerate_vs_koszul() {
    let schema = r#"
schema TorSch version 1 {
  entity Pt "pt" {
    t: Q "t";
    x: Q "x";
    y: Q "y";
  }
}
"#;
    let law_deg = r#"
law ModA using TorSch {
  invariant required r_a(p: Pt) { p.t == 0/1 }
  change fix_deg(p: Pt, vt: Q) {
    allow p.t = vt cost 1;
  }
}
law ModB using TorSch {
  invariant required r_b(p: Pt) { p.t == 0/1 }
}
"#;
    let map = r#"
archmap TorMap using TorSch {
  origin o1 observed via static_analysis @ "src/tor.rs:1-30";
  snapshot v0 by o1 {
    subject p0: Pt { t = 1/1; x = 1/1; y = 2/1; }
  }
}
"#;
    let ir_deg = compile_inline(schema, law_deg, map);
    let ctrl = Control::unlimited();
    let ctx_deg = ctx_for(&ir_deg, &ctrl);
    let req_deg = SolveRequest {
        change: "ModA.fix_deg".to_owned(),
        snapshot: Some("v0".to_owned()),
        mode: SolveMode::Standard {
            diagnose: true,
            rational_relax: false,
            max_candidates: None,
        },
        ..SolveRequest::default()
    };
    let (env_deg, ev_deg) = compile_and_run_solve(&ctx_deg, &req_deg).expect("solve diag deg");
    env_deg.validate(true).expect("env valid");
    assert_eq!(env_deg.verdict, Verdict::Established);
    let tor_f = env_deg
        .findings
        .iter()
        .find(|f| f.code == "derived_intersection_tor1_nonzero")
        .expect("tor1 warning expected");
    assert_eq!(tor_f.severity, Severity::Warning);
    let tj = tor_f.detail.to_canonical_json_line();
    assert!(tj.contains("\"common_solution_exists\":true"), "{tj}");
    assert!(tj.contains("\"verified\":true"), "{tj}");
    assert!(ev_deg.certificates.contains_key("derived_tor1"));

    // Koszul 横断交差: I_1 = (x), I_2 = (y) -> (I_1 \cap I_2)/(I_1 I_2) = 0
    let law_koszul = r#"
law ModX using TorSch {
  invariant required r_x(p: Pt) { p.x == 0/1 }
  change fix_koszul(p: Pt, vx: Q, vy: Q) {
    allow p.x = vx cost 1;
    allow p.y = vy cost 1;
  }
}
law ModY using TorSch {
  invariant required r_y(p: Pt) { p.y == 0/1 }
}
"#;
    let ir_k = compile_inline(schema, law_koszul, map);
    let ctx_k = ctx_for(&ir_k, &ctrl);
    let req_k = SolveRequest {
        change: "ModX.fix_koszul".to_owned(),
        snapshot: Some("v0".to_owned()),
        mode: SolveMode::Standard {
            diagnose: true,
            rational_relax: false,
            max_candidates: None,
        },
        ..SolveRequest::default()
    };
    let (env_k, ev_k) = compile_and_run_solve(&ctx_k, &req_k).expect("solve diag koszul");
    env_k.validate(true).expect("env valid");
    assert_eq!(env_k.verdict, Verdict::Established);
    assert!(
        !env_k
            .findings
            .iter()
            .any(|f| f.code == "derived_intersection_tor1_nonzero")
    );
    let cert_k = ev_k.certificates["derived_tor1"].to_canonical_json_line();
    assert!(cert_k.contains("\"tor1_nonzero\":false"), "{cert_k}");

    // Bool 離散分岐で互いに素な不変条件では偽陽性 derived_intersection_tor1_nonzero を出さない（Major #2 回帰防止）
    let law_disc = r#"
law ModDiscA using TorSch {
  invariant required r_da(p: Pt, b: Bool) { (not b) or (p.t == 0/1) }
  change fix_disc(p: Pt, b: Bool, vt: Q) {
    allow p.t = vt cost 1;
  }
}
law ModDiscB using TorSch {
  invariant required r_db(p: Pt, b: Bool) { b or (p.t == 0/1) }
}
"#;
    let ir_disc = compile_inline(schema, law_disc, map);
    let ctx_disc = ctx_for(&ir_disc, &ctrl);
    let req_disc = SolveRequest {
        change: "ModDiscA.fix_disc".to_owned(),
        snapshot: Some("v0".to_owned()),
        mode: SolveMode::Standard {
            diagnose: true,
            rational_relax: false,
            max_candidates: None,
        },
        ..SolveRequest::default()
    };
    let (env_disc, _) = compile_and_run_solve(&ctx_disc, &req_disc).expect("solve diag disc");
    env_disc.validate(true).expect("env valid");
    assert!(
        !env_disc
            .findings
            .iter()
            .any(|f| f.code == "derived_intersection_tor1_nonzero")
    );
}

#[test]
fn issue6933_spectral_patch_invariance_and_parametric_monodromy() {
    let schema = r#"
schema SpecSch version 1 {
  entity Vec2 "vec2" {
    x: Q "x";
    y: Q "y";
    gain: Q "gain";
  }
}
"#;
    // A = [[2, 1], [3, 4]], P = [[1, 1], [0, 1]] -> P^{-1} A P = [[-1, -4], [3, 7]], gain = 1 (unchanged)
    let law_patches = r#"
law PatchA using SpecSch {
  operation step_a(v: Vec2) {
    v.x' = 2/1 * v.x + v.y;
    v.y' = 3/1 * v.x + 4/1 * v.y;
  }
}
law PatchConj using SpecSch {
  operation step_conj(v: Vec2) {
    v.x' = -1/1 * v.x - 4/1 * v.y;
    v.y' = 3/1 * v.x + 7/1 * v.y;
  }
}
law PatchMismatch using SpecSch {
  operation step_bad(v: Vec2) {
    v.x' = v.x;
    v.y' = v.y;
  }
}
"#;
    let map_patches = r#"
archmap SpecMap using SpecSch {
  origin o1 observed via static_analysis @ "src/spec.rs:1-40";
  snapshot v0 by o1 {
    subject s0: Vec2 { x = 1/1; y = 0/1; gain = 1/1; }
  }
}
"#;
    let ir_sp = compile_inline(schema, law_patches, map_patches);
    let ctrl = Control::unlimited();
    let ctx_sp = ctx_for(&ir_sp, &ctrl);

    let req_match = ComposeRequest::CompareReading {
        coarse: Some("PatchA".to_owned()),
        fine: Some("PatchConj".to_owned()),
        correspondences: Vec::new(),
        snapshots: vec!["v0".to_owned()],
        coeff_target: None,
    };
    let (env_m, ev_m) = compile_and_run_compose(&ctx_sp, &req_match).expect("conj spectral");
    env_m.validate(true).expect("env valid");
    assert_eq!(env_m.verdict, Verdict::Established);
    assert!(ev_m.certificates.contains_key("spectral_comparison"));
    let cm = ev_m.certificates["spectral_comparison"].to_canonical_json_line();
    assert!(cm.contains("\"spectra_matched\":true"), "{cm}");

    let req_diff = ComposeRequest::CompareReading {
        coarse: Some("PatchA".to_owned()),
        fine: Some("PatchMismatch".to_owned()),
        correspondences: Vec::new(),
        snapshots: vec!["v0".to_owned()],
        coeff_target: None,
    };
    let (env_d, _) = compile_and_run_compose(&ctx_sp, &req_diff).expect("mismatch spectral");
    env_d.validate(true).expect("env valid");
    assert_eq!(env_d.verdict, Verdict::Refuted);
    assert!(
        env_d
            .findings
            .iter()
            .any(|f| f.code == "spectral_mode_mismatch")
    );

    // 例 D.10 モノドロミー: 分裂 (diag(0, t)) vs 交換 ([[0, 1], [t, 0]])
    let law_split = r#"
law SplitSys using SpecSch {
  operation evolve(v: Vec2) {
    v.x' = 0/1;
    v.y' = v.gain * v.y;
  }
}
"#;
    let law_swap = r#"
law SwapSys using SpecSch {
  operation evolve(v: Vec2) {
    v.x' = v.y;
    v.y' = v.gain * v.x;
  }
}
"#;
    let map_mono = r#"
archmap MonoMap using SpecSch {
  origin o1 observed via static_analysis @ "src/mono.rs:1-40";
  snapshot v0 by o1 {
    subject s0: Vec2 { x = 1/1; y = 1/1; gain = 1/1; }
  }
  interpretation i_param on v0 {
    branch br_t(t: Q) where t != 0/1 by o1 {
      s0.gain = t;
    }
  }
}
"#;
    let ir_split = compile_inline(schema, law_split, map_mono);
    let ctx_split = ctx_for(&ir_split, &ctrl);
    let req_po = PlanObsRequest {
        mode: PlanObsMode::Interpretation,
        interpretation: Some("i_param".to_owned()),
        snapshot: Some("v0".to_owned()),
        ..PlanObsRequest::default()
    };
    let (env_split, ev_split) = compile_and_run_plan_obs(&ctx_split, &req_po).expect("split mono");
    env_split.validate(true).expect("env valid");
    assert_eq!(env_split.verdict, Verdict::Established);
    assert!(
        !env_split
            .findings
            .iter()
            .any(|f| f.code == "spectral_monodromy_obstruction")
    );
    let cs = ev_split.certificates["spectral_monodromy"].to_canonical_json_line();
    assert!(cs.contains("\"global_mode_selectable\":true"), "{cs}");
    assert!(cs.contains("\"two_invertible_in_diag_ring\":true"), "{cs}");

    // 未観測フィールドに対する spectral モノドロミーおよび compose undet の fail-closed スキーマ整合
    let map_missing = r#"
archmap MonoMiss using SpecSch {
  origin o1 observed via static_analysis @ "src/mono.rs:1-40";
  snapshot v_miss by o1 {
    subject s0: Vec2 { x = 1/1; y = 1/1; gain = missing; }
  }
  interpretation i_miss on v_miss {
    branch br_t(t: Q) where t != 0/1 by o1 {
      s0.x = 1/1;
    }
  }
}
"#;
    let ir_miss = compile_inline(schema, law_swap, map_missing);
    let ctx_miss = ctx_for(&ir_miss, &ctrl);
    let req_miss = PlanObsRequest {
        mode: PlanObsMode::Interpretation,
        interpretation: Some("i_miss".to_owned()),
        snapshot: Some("v_miss".to_owned()),
        ..PlanObsRequest::default()
    };
    let (env_miss, _) = compile_and_run_plan_obs(&ctx_miss, &req_miss).expect("miss mono");
    env_miss.validate(true).expect("miss env valid");
    assert_eq!(env_miss.verdict, Verdict::Undetermined);
    assert!(!env_miss.missing_slots.is_empty());
    assert!(
        env_miss
            .findings
            .iter()
            .any(|f| f.code == UndeterminedCode::UnobservedDependency.as_str())
    );

    let ir_swap = compile_inline(schema, law_swap, map_mono);
    let ctx_swap = ctx_for(&ir_swap, &ctrl);
    let (env_swap, ev_swap) = compile_and_run_plan_obs(&ctx_swap, &req_po).expect("swap mono");
    env_swap.validate(true).expect("env valid");
    assert_eq!(env_swap.verdict, Verdict::Established);
    let mf = env_swap
        .findings
        .iter()
        .find(|f| f.code == "spectral_monodromy_obstruction")
        .expect("monodromy obstruction expected");
    let mj = mf.detail.to_canonical_json_line();
    assert!(mj.contains("\"global_mode_selectable\":false"), "{mj}");
    assert!(mj.contains("\"all_roots_split\":false"), "{mj}");
    assert!(ev_swap.certificates.contains_key("spectral_monodromy"));

    // Fail-closed resource limit 検査
    let mut ir_limited = ir_split;
    ir_limited.limits.max_bigint_bits = 1;
    let ctx_lim = ctx_for(&ir_limited, &ctrl);
    let (env_lim, _) = compile_and_run_plan_obs(&ctx_lim, &req_po).expect("limited mono");
    env_lim.validate(true).expect("env valid");
    assert_eq!(env_lim.verdict, Verdict::Undetermined);
    let f_lim = env_lim
        .findings
        .iter()
        .find(|f| f.code == UndeterminedCode::ResourceLimitExceeded.as_str())
        .expect("expected ResourceLimitExceeded finding");
    let d_lim = f_lim.detail.to_canonical_json_line();
    assert!(
        d_lim.contains("\"limit_name\":\"max_bigint_bits\"") && d_lim.contains("\"limit\":1"),
        "expected structured limit_name/limit in Finding.detail, got {d_lim}"
    );
    assert!(
        env_lim.next_actions.iter().any(|a| matches!(
            a,
            archsig_ir::NextAction::AdjustLimit {
                limit_name,
                current: 1,
                ..
            } if limit_name == "max_bigint_bits"
        )),
        "expected NextAction::AdjustLimit, got {:?}",
        env_lim.next_actions
    );
}
