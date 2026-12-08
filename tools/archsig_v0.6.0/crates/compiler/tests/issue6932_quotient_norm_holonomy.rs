//! Issue #6932: コンパイラ統合テスト
//! - `triage --aliases`: ガード付き単項操作の全域化商区間・`guarded_op_domain_conflict`・正規化切断（例 9.3, 例 9.9）
//! - 端点観測核 $K_Y$ 情報損失（例 15.9）・欠測スロット fail-closed
//! - `compose --merge`: 可逆プロトコル＋`symmetry` の Holonomy / $H^2(H, K)$ 群切断（例 9.16 往復失敗 & 分裂成功）

mod common;

use archsig_common::control::Control;
use archsig_compiler::{
    CompileCtx, ComposeMode, ComposeRequest, TriageRequest, compile_and_run_compose,
    compile_and_run_triage,
};
use archsig_ir::{SourceFreshness, UndeterminedCode, Verdict, WireJsonExt};
use common::{TempDir, compile_inline};

fn run_triage(ir: &archsig_ir::UnifiedIr, snap: &str, exposes: Vec<String>) -> (archsig_ir::ResponseEnvelope, archsig_ir::EvidenceDoc) {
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
    assert!(detail_json.contains("guard_domain_mismatch"), "{detail_json}");
    assert!(ev_g.certificates.contains_key("totalized_quotient"));

    // B. Ex 9.3 quotient admissible + canonical rep (when collapse_9_3 keeps 1 -> 2, wait: guarded_bump is on Ep too;
    // wait: for s1 (phase=1) vs s2 (phase=2), guarded_bump has when false on BOTH 1 and 2!)
    let (env_9_3, ev_9_3) =
        run_triage(&ir, "v_ex9_3_ok", vec!["QNormLaw.ep_obs".to_owned()]);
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
    assert!(norm_json.contains("\"section_exists\":false"), "{norm_json}");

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
