//! `compose` 商区間正規化・Holonomy・モジュラ比較・Tor1・スペクトル・モノドロミー回帰テスト。

use crate::common::TempDir;
use crate::common::compile_inline;
use archsig_common::control::Control;
use archsig_compiler::CompileCtx;
use archsig_compiler::ComposeRequest;
use archsig_compiler::PlanObsMode;
use archsig_compiler::PlanObsRequest;
use archsig_compiler::SolveMode;
use archsig_compiler::SolveRequest;
use archsig_compiler::TriageRequest;
use archsig_compiler::compile_and_run_compose;
use archsig_compiler::compile_and_run_plan_obs;
use archsig_compiler::compile_and_run_solve;
use archsig_compiler::compile_and_run_triage;
use archsig_ir::Severity;
use archsig_ir::SourceFreshness;
use archsig_ir::UndeterminedCode;
use archsig_ir::Verdict;
use archsig_ir::WireJsonExt;

// --- merged from issue6932_quotient_norm_holonomy ---

fn run_triage(
    ir: &archsig_ir::UnifiedIr,
    snap: &str,
    exposes: Vec<String>,
) -> (archsig_ir::ResponseEnvelope, archsig_ir::EvidenceDoc) {
    let ctx = CompileCtx {
        ir,
        state_dir: None,
        control: &Control::unlimited(),
        no_cache: true,
        no_fsync: true,
        source_freshness: SourceFreshness::Fresh,
    };
    let req = TriageRequest {
        snapshot: Some(snap.to_owned()),
        aliases: true,
        exposes,
        ..TriageRequest::default()
    };
    let (env, ev) = compile_and_run_triage(&ctx, &req).expect("triage run");
    env.validate(true).expect("envelope valid");
    (env, ev)
}

fn run_merge_sym(
    ir: &archsig_ir::UnifiedIr,
    tmp: &TempDir,
    corr: &str,
    snap: &str,
) -> (archsig_ir::ResponseEnvelope, archsig_ir::EvidenceDoc) {
    let ctx = CompileCtx {
        ir,
        state_dir: Some(&tmp.path),
        control: &Control::unlimited(),
        no_cache: true,
        no_fsync: true,
        source_freshness: SourceFreshness::Fresh,
    };
    let req = ComposeRequest::Merge {
        handles: Vec::new(),
        exposes: Vec::new(),
        correspondences: vec![corr.to_owned()],
        snapshots: vec![snap.to_owned()],
        change: None,
        law_module: None,
    };
    let (env, ev) = compile_and_run_compose(&ctx, &req).expect("compose run");
    env.validate(true).expect("envelope valid");
    (env, ev)
}

#[test]
fn issue6932_triage_guarded_op_domain_conflict_and_examples_9_3_9_9_15_9() {
    // 1. Guarded partial operation domain conflict + Ex 9.3 + Ex 9.9 + Ex 15.9
    let schema = r#"
schema QNormSch version 1 {
  entity Ep "ep" {
    phase: Z "phase";
    obs: Text "obs";
  }
  entity Toggle "tog" {
    bit: Z "bit";
    obs: Text "obs";
  }
  entity Loss "loss" {
    tag: Z "tag";
    obs: Text "obs";
  }
}
"#;
    let law = r#"
law QNormLaw using QNormSch {
  expose ep_obs(e: Ep) { reads e.obs; }
  operation guarded_bump(e: Ep) when e.phase == 0 {
    e.phase' = 1;
  }
  operation collapse_9_3(e: Ep) {
    e.phase' = if e.phase == 0 then 0 else 2;
  }

  expose tog_obs(t: Toggle) { reads t.obs; }
  operation toggle(t: Toggle) {
    t.bit' = 1 - t.bit;
  }

  expose loss_obs(l: Loss) { reads l.obs; }
  operation norm_to_zero(l: Loss) {
    l.tag' = 0;
  }
}
"#;
    let map = r#"
archmap QNormMap using QNormSch {
  origin o observed via static_analysis @ "q.rs:10";
  origin p proposed via llm_candidate @ "q.rs:20";

  snapshot v_guarded_conflict by o {
    subject s0: Ep { phase = 0; obs = "ok"; }
    subject s1: Ep { phase = 1; obs = "ok"; }
    candidate alias s0 == s1 by p;
  }

  snapshot v_ex9_3_ok by o {
    subject s1: Ep { phase = 1; obs = "b"; }
    subject s2: Ep { phase = 2; obs = "b"; }
    candidate alias s1 == s2 by p;
  }

  snapshot v_ex9_9 by o {
    subject t0: Toggle { bit = 0; obs = "same"; }
    subject t1: Toggle { bit = 1; obs = "same"; }
    candidate alias t0 == t1 by p;
  }

  snapshot v_ex15_9 by o {
    subject x0: Loss { tag = 0; obs = "b"; }
    subject x1: Loss { tag = 1; obs = "b"; }
    subject x2: Loss { tag = 2; obs = "b"; }
    candidate alias x0 == x1 by p;
    candidate alias x1 == x2 by p;
  }

  snapshot v_missing by o {
    subject m0: Ep { phase = missing; obs = "ok"; }
    subject m1: Ep { phase = 1; obs = "ok"; }
    candidate alias m0 == m1 by p;
  }
}
"#;
    let ir = compile_inline(schema, law, map);

    // A. Guarded op domain conflict -> Refuted + guarded_op_domain_conflict
    let (env_g, ev_g) = run_triage(
        &ir,
        "v_guarded_conflict",
        vec!["QNormLaw.ep_obs".to_owned()],
    );
    assert_eq!(env_g.verdict, Verdict::Refuted);
    assert!(
        env_g
            .proof_scope
            .as_ref()
            .is_some_and(|s| s.reevaluation_verified)
    );
    let cf = env_g
        .findings
        .iter()
        .find(|f| f.code == "guarded_op_domain_conflict")
        .expect("guarded_op_domain_conflict finding");
    let detail_json = cf.detail.to_canonical_json_line();
    assert!(
        detail_json.contains("guard_domain_mismatch"),
        "{detail_json}"
    );
    assert!(ev_g.certificates.contains_key("totalized_quotient"));

    // B. Ex 9.3 quotient admissible + canonical rep (when collapse_9_3 keeps 1 -> 2, wait: guarded_bump is on Ep too;
    // wait: for s1 (phase=1) vs s2 (phase=2), guarded_bump has when false on BOTH 1 and 2!)
    let (env_9_3, ev_9_3) = run_triage(&ir, "v_ex9_3_ok", vec!["QNormLaw.ep_obs".to_owned()]);
    assert_eq!(env_9_3.verdict, Verdict::Established);
    assert!(
        env_9_3
            .candidates
            .iter()
            .any(|c| c.kind == "normalization_representatives")
    );
    assert!(ev_9_3.certificates.contains_key("totalized_quotient"));
    assert!(ev_9_3.certificates.contains_key("normalization_section"));

    // C. Ex 9.9 quotient exists, normalization section missing
    let (env_9_9, ev_9_9) = run_triage(&ir, "v_ex9_9", vec!["QNormLaw.tog_obs".to_owned()]);
    assert_eq!(env_9_9.verdict, Verdict::Established);
    assert!(
        env_9_9
            .findings
            .iter()
            .any(|f| f.code == "normalization_section_missing")
    );
    let norm_json = ev_9_9.certificates["normalization_section"].to_canonical_json_line();
    assert!(
        norm_json.contains("\"section_exists\":false"),
        "{norm_json}"
    );

    // D. Ex 15.9 info loss |K_Y| = 2
    let (env_15_9, _) = run_triage(&ir, "v_ex15_9", vec!["QNormLaw.loss_obs".to_owned()]);
    assert_eq!(env_15_9.verdict, Verdict::Established);
    let il = env_15_9
        .findings
        .iter()
        .find(|f| f.code == "normalization_info_loss")
        .expect("normalization_info_loss finding");
    let il_json = il.detail.to_canonical_json_line();
    assert!(il_json.contains("\"kernel_size\":2"), "{il_json}");

    // E. Fail-closed missing `?` slot -> Undetermined(UnobservedDependency)
    let (env_m, _) = run_triage(&ir, "v_missing", vec!["QNormLaw.ep_obs".to_owned()]);
    assert_eq!(env_m.verdict, Verdict::Undetermined);
    assert!(!env_m.missing_slots.is_empty());
    assert!(
        env_m
            .findings
            .iter()
            .any(|f| f.code == UndeterminedCode::UnobservedDependency.as_str())
    );
}

#[test]
fn issue6932_compose_holonomy_and_h2_failover_unsplit_split_and_missing_slot() {
    let tmp = TempDir::new("issue6932_holonomy");
    let schema = r#"
schema FailoverSch version 1 {
  entity Node "nd" {
    role: Text "role";
    bit: Z "bit";
  }
}
"#;
    let law_unsplit = r#"
law FailoverUnsplit using FailoverSch {
  operation fwd(n: Node) when n.role == "primary" {
    n.role' = "standby";
  }
  operation bwd(n: Node) when n.role == "standby" {
    n.role' = "primary";
    n.bit' = 1 - n.bit;
  }
  correspondence c_sym(a: Node -> b: Node) {
    map a.role -> b.role;
    map a.bit -> b.bit;
    symmetry swap {
      primary -> standby;
      standby -> primary;
      fwd -> bwd;
      bwd -> fwd;
    }
  }
}
"#;
    let map = r#"
archmap FailoverMap using FailoverSch {
  origin o observed via static_analysis @ "fo.rs:10";
  snapshot v_ok by o {
    subject n0: Node { role = "primary"; bit = 0; }
    subject n1: Node { role = "primary"; bit = 1; }
  }
  snapshot v_missing by o {
    subject n0: Node { role = "primary"; bit = missing; }
    subject n1: Node { role = "primary"; bit = 1; }
  }
}
"#;
    let ir_unsplit = compile_inline(schema, law_unsplit, map);
    let (env_bad, ev_bad) = run_merge_sym(&ir_unsplit, &tmp, "FailoverUnsplit.c_sym", "v_ok");
    assert_eq!(env_bad.verdict, Verdict::Refuted);
    assert!(
        env_bad
            .proof_scope
            .as_ref()
            .is_some_and(|s| s.reevaluation_verified)
    );
    let f = env_bad
        .findings
        .iter()
        .find(|f| f.code == "symmetry_lift_h2_obstruction")
        .expect("symmetry_lift_h2_obstruction finding");
    let f_json = f.detail.to_canonical_json_line();
    assert!(f_json.contains("\"h2_cocycle_obstruction\""), "{f_json}");
    assert!(f_json.contains("[\"swap\",\"swap\"]"), "{f_json}");
    assert!(ev_bad.certificates.contains_key("holonomy_h2"));

    // Missing slot `?` -> fail-closed Undetermined(UnobservedDependency)
    let (env_undet, _) = run_merge_sym(&ir_unsplit, &tmp, "FailoverUnsplit.c_sym", "v_missing");
    assert_eq!(env_undet.verdict, Verdict::Undetermined);
    assert!(!env_undet.missing_slots.is_empty());
    assert!(
        env_undet
            .findings
            .iter()
            .any(|f| f.code == UndeterminedCode::UnobservedDependency.as_str())
    );

    // Split-succeeding failover (T_fwd = id, T_bwd = id -> trivial cocycle)
    let law_split = r#"
law FailoverSplit using FailoverSch {
  operation fwd(n: Node) when n.role == "primary" {
    n.role' = "standby";
  }
  operation bwd(n: Node) when n.role == "standby" {
    n.role' = "primary";
  }
  correspondence c_sym(a: Node -> b: Node) {
    map a.role -> b.role;
    map a.bit -> b.bit;
    symmetry swap {
      primary -> standby;
      standby -> primary;
      fwd -> bwd;
      bwd -> fwd;
    }
  }
}
"#;
    let ir_split = compile_inline(schema, law_split, map);
    let (env_ok, ev_ok) = run_merge_sym(&ir_split, &tmp, "FailoverSplit.c_sym", "v_ok");
    assert_eq!(env_ok.verdict, Verdict::Established);
    assert!(
        env_ok
            .proof_scope
            .as_ref()
            .is_some_and(|s| s.reevaluation_verified)
    );
    assert!(
        env_ok
            .candidates
            .iter()
            .any(|c| c.kind == "symmetry_group_section")
    );
    assert!(ev_ok.certificates.contains_key("holonomy_h2"));
}

#[test]
fn issue6932_triage_obs_mismatch_compound_expose_and_assemble_migrate_symmetry() {
    let tmp = TempDir::new("issue6932_extra");
    // 1. Compound expose reads (`e.a + e.b`) and ObservationMismatch in `triage --aliases`
    let schema = r#"
schema CompoundSch version 1 {
  entity Pair "pr" {
    a: Z "a";
    b: Z "b";
  }
  entity ObsSt "os" {
    step: Z "step";
    obs: Text "obs";
  }
  entity Node "nd" {
    role: Text "role";
    bit: Z "bit";
  }
}
"#;
    let law = r#"
law CompLaw using CompoundSch {
  expose sum_view(p: Pair) { reads p.a + p.b; }
  expose raw_a_unused(p: Pair) { reads p.a; }
  operation swap_ab(p: Pair) {
    p.a' = p.b;
    p.b' = p.a;
  }

  expose obs_view(o: ObsSt) { reads o.obs; }
  operation step_obs(o: ObsSt) {
    o.step' = if o.step == 0 then 2 else 2;
    o.obs' = if o.step == 0 then "diff" else o.obs;
  }

  operation fwd(n: Node) when n.role == "primary" {
    n.role' = "standby";
  }
  operation bwd_bad(n: Node) when n.role == "standby" {
    n.role' = "primary";
    n.bit' = 1 - n.bit;
  }
  correspondence c_sym(a: Node -> b: Node) {
    map a.role -> b.role;
    map a.bit -> b.bit;
    symmetry swap {
      primary -> standby;
      standby -> primary;
      fwd -> bwd_bad;
      bwd_bad -> fwd;
    }
  }
  migration roll(n: Node) {
    max_steps 2;
    phase p0 resource 1;
    phase p1 resource 1;
    step hop from p0 to p1 changes [n.role] cost 1 width 1;
  }
}
"#;
    let map = r#"
archmap CompMap using CompoundSch {
  origin o observed via static_analysis @ "c.rs:10";
  origin p proposed via llm_candidate @ "c.rs:20";

  snapshot v_compound by o {
    subject x0: Pair { a = 1; b = 2; }
    subject x1: Pair { a = 2; b = 1; }
    candidate alias x0 == x1 by p;
  }

  snapshot v_obs_mismatch by o {
    subject s0: ObsSt { step = 0; obs = "same"; }
    subject s1: ObsSt { step = 1; obs = "same"; }
    candidate alias s0 == s1 by p;
  }

  snapshot v_sym_ok by o {
    subject n0: Node { role = "primary"; bit = 0; }
    subject n1: Node { role = "primary"; bit = 1; }
  }

  snapshot v_sym_ok_b by o {
    subject m0: Node { role = "primary"; bit = 0; }
    subject m1: Node { role = "primary"; bit = 1; }
  }

  snapshot v_sym_miss by o {
    subject n0: Node { role = "primary"; bit = missing; }
    subject n1: Node { role = "primary"; bit = 1; }
  }
}
"#;
    let ir = compile_inline(schema, law, map);

    // Explicit compound expose `sum_view` does not leak unrequested `raw_a_unused`
    let (env_comp, _) = run_triage(&ir, "v_compound", vec!["CompLaw.sum_view".to_owned()]);
    assert_eq!(env_comp.verdict, Verdict::Established);

    // ObservationMismatch under unary op step (`step_obs`) -> Refuted + non-empty locations
    let (env_om, _) = run_triage(&ir, "v_obs_mismatch", vec!["CompLaw.obs_view".to_owned()]);
    assert_eq!(env_om.verdict, Verdict::Refuted);
    let cf = env_om
        .findings
        .iter()
        .find(|f| f.code == "guarded_op_domain_conflict")
        .expect("observation_mismatch conflict");
    assert!(
        cf.detail
            .to_canonical_json_line()
            .contains("observation_mismatch"),
        "{}",
        cf.detail.to_canonical_json_line()
    );
    assert!(!cf.locations.is_empty());

    // compose --assemble with symmetry (Refuted + locations, and Missing -> clean Undetermined)
    let ctx = CompileCtx {
        ir: &ir,
        state_dir: Some(&tmp.path),
        control: &Control::unlimited(),
        no_cache: true,
        no_fsync: true,
        source_freshness: SourceFreshness::Fresh,
    };
    let (env_asm_bad, _) = compile_and_run_compose(
        &ctx,
        &ComposeRequest::Assemble {
            correspondences: vec!["CompLaw.c_sym".to_owned()],
            snapshots: vec!["v_sym_ok".to_owned(), "v_sym_ok_b".to_owned()],
            joins: Vec::new(),
        },
    )
    .expect("assemble bad");
    env_asm_bad.validate(true).expect("valid envelope");
    assert_eq!(env_asm_bad.verdict, Verdict::Refuted);
    let sym_f = env_asm_bad
        .findings
        .iter()
        .find(|f| f.code == "symmetry_lift_h2_obstruction")
        .expect("assemble symmetry obstruction");
    assert!(!sym_f.locations.is_empty());

    let (env_asm_miss, _) = compile_and_run_compose(
        &ctx,
        &ComposeRequest::Assemble {
            correspondences: vec!["CompLaw.c_sym".to_owned()],
            snapshots: vec!["v_sym_ok_b".to_owned(), "v_sym_miss".to_owned()],
            joins: Vec::new(),
        },
    )
    .expect("assemble missing slot must not crash validate");
    env_asm_miss
        .validate(true)
        .expect("valid undetermined envelope");
    assert_eq!(env_asm_miss.verdict, Verdict::Undetermined);
    assert!(!env_asm_miss.missing_slots.is_empty());
    assert!(
        env_asm_miss
            .findings
            .iter()
            .any(|f| f.code == UndeterminedCode::UnobservedDependency.as_str())
    );

    // compose --migrate with symmetry (Refuted and Missing -> clean Undetermined)
    let (env_mig_bad, _) = compile_and_run_compose(
        &ctx,
        &ComposeRequest::Migrate {
            correspondences: vec!["CompLaw.c_sym".to_owned()],
            snapshots: vec!["v_sym_ok".to_owned()],
            migration: Some("CompLaw.roll".to_owned()),
            max_steps: Some(2),
            from_phase: None,
            to_phase: None,
            require_full_domain: false,
        },
    )
    .expect("migrate bad");
    env_mig_bad.validate(true).expect("valid envelope");
    assert_eq!(env_mig_bad.verdict, Verdict::Refuted);

    let (env_mig_miss, _) = compile_and_run_compose(
        &ctx,
        &ComposeRequest::Migrate {
            correspondences: vec!["CompLaw.c_sym".to_owned()],
            snapshots: vec!["v_sym_miss".to_owned()],
            migration: Some("CompLaw.roll".to_owned()),
            max_steps: Some(2),
            from_phase: None,
            to_phase: None,
            require_full_domain: false,
        },
    )
    .expect("migrate missing slot must not crash validate");
    env_mig_miss
        .validate(true)
        .expect("valid undetermined envelope");
    assert_eq!(env_mig_miss.verdict, Verdict::Undetermined);
    assert!(!env_mig_miss.missing_slots.is_empty());
}

// --- merged from issue6933_modular_tor1_spectral ---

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
