//! Issue #6932: コンパイラ統合テスト
//! - `triage --aliases`: ガード付き単項操作の全域化商区間・`guarded_op_domain_conflict`・正規化切断（例 9.3, 例 9.9）
//! - 端点観測核 $K_Y$ 情報損失（例 15.9）・欠測スロット fail-closed
//! - `compose --merge`: 可逆プロトコル＋`symmetry` の Holonomy / $H^2(H, K)$ 群切断（例 9.16 往復失敗 & 分裂成功）

use crate::common;

use archsig_common::control::Control;
use archsig_compiler::{
    CompileCtx, ComposeMode, ComposeRequest, TriageRequest, compile_and_run_compose,
    compile_and_run_triage,
};
use archsig_ir::{SourceFreshness, UndeterminedCode, Verdict, WireJsonExt};
use common::{TempDir, compile_inline};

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
    let req = ComposeRequest {
        mode: ComposeMode::Merge,
        correspondences: vec![corr.to_owned()],
        snapshots: vec![snap.to_owned()],
        ..ComposeRequest::default()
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
        &ComposeRequest {
            mode: ComposeMode::Assemble,
            correspondences: vec!["CompLaw.c_sym".to_owned()],
            snapshots: vec!["v_sym_ok".to_owned(), "v_sym_ok_b".to_owned()],
            ..ComposeRequest::default()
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
        &ComposeRequest {
            mode: ComposeMode::Assemble,
            correspondences: vec!["CompLaw.c_sym".to_owned()],
            snapshots: vec!["v_sym_ok_b".to_owned(), "v_sym_miss".to_owned()],
            ..ComposeRequest::default()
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
        &ComposeRequest {
            mode: ComposeMode::Migrate,
            migration: Some("CompLaw.roll".to_owned()),
            correspondences: vec!["CompLaw.c_sym".to_owned()],
            snapshots: vec!["v_sym_ok".to_owned()],
            max_steps: Some(2),
            ..ComposeRequest::default()
        },
    )
    .expect("migrate bad");
    env_mig_bad.validate(true).expect("valid envelope");
    assert_eq!(env_mig_bad.verdict, Verdict::Refuted);

    let (env_mig_miss, _) = compile_and_run_compose(
        &ctx,
        &ComposeRequest {
            mode: ComposeMode::Migrate,
            migration: Some("CompLaw.roll".to_owned()),
            correspondences: vec!["CompLaw.c_sym".to_owned()],
            snapshots: vec!["v_sym_miss".to_owned()],
            max_steps: Some(2),
            ..ComposeRequest::default()
        },
    )
    .expect("migrate missing slot must not crash validate");
    env_mig_miss
        .validate(true)
        .expect("valid undetermined envelope");
    assert_eq!(env_mig_miss.verdict, Verdict::Undetermined);
    assert!(!env_mig_miss.missing_slots.is_empty());
}
