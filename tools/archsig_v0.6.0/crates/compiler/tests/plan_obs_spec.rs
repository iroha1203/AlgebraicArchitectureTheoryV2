//! Stage B-4 統合テスト: `plan-obs`（`--from` / `--check-fibers` / `--interpretation` + N-12 / `--from-trace` Hankel）。

use archsig_common::control::Control;
use archsig_compiler::shigure_bridge::CompileCtx;
use archsig_compiler::{
    PlanObsMode, PlanObsRequest, VerifyRequest, compile_and_run_plan_obs, compile_and_run_verify,
};
use archsig_ir::{BackendKind, FindingKind, SourceFreshness, UnifiedIr, Verdict};
use archsig_lang::check::check_bundle;
use archsig_lang::parser::{
    archmap::parse_archmap_file, law::parse_law_file, schema::parse_schema_file,
    workspace::parse_workspace_file,
};
use archsig_lang::span::SourceFile;
use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};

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
            "archsig_planobs_spec_{name}_{}_{}",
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

fn run_plan_obs(
    ir: &UnifiedIr,
    state_dir: Option<&Path>,
    req: &PlanObsRequest,
) -> (archsig_ir::ResponseEnvelope, archsig_ir::EvidenceDoc) {
    let ctx = CompileCtx {
        ir,
        state_dir,
        control: &Control::unlimited(),
        no_cache: true,
        no_fsync: false,
        source_freshness: SourceFreshness::Fresh,
    };
    compile_and_run_plan_obs(&ctx, req).unwrap()
}

#[test]
fn plan_obs_from_handle_needed_and_check_fibers() {
    let tmp = TempDir::new("from_and_fibers");
    let schema = r#"
schema ObsSch version 1 {
  entity Acc "acc" {
    pub_tag: Z "pub_tag";
    hidden_fee: Z "hidden_fee";
    cap: Z "cap";
  }
}
"#;
    let law = r#"
law ObsLaw using ObsSch {
  expose pub_only(a: Acc) {
    reads a.pub_tag;
  }
  expose pub_and_fee(a: Acc) {
    reads a.pub_tag;
    reads a.hidden_fee;
  }
  view read_fee(a: Acc): Z observe_cost 3 = a.hidden_fee;
  invariant required fee_ok(a: Acc) {
    a.hidden_fee <= a.cap
  }
}
"#;
    let map = r#"
archmap ObsMap using ObsSch {
  origin o observed via static_analysis @ "obs.rs:1";
  snapshot s_miss by o {
    subject a1: Acc { pub_tag = 1; cap = 10; }
  }
  snapshot s_gap by o {
    subject a_pass: Acc { pub_tag = 1; hidden_fee = 5; cap = 10; }
    subject a_fail: Acc { pub_tag = 1; hidden_fee = 20; cap = 10; }
  }
}
"#;
    let ir = compile_inline(schema, law, map);

    // 1. verify -> Undetermined (missing_slots), そこから plan-obs --from <handle>
    let vctx = CompileCtx {
        ir: &ir,
        state_dir: Some(&tmp.path),
        control: &Control::unlimited(),
        no_cache: true,
        no_fsync: false,
        source_freshness: SourceFreshness::Fresh,
    };
    let (venv, _) = compile_and_run_verify(
        &vctx,
        &VerifyRequest {
            snapshot: Some("s_miss".to_owned()),
            ..VerifyRequest::default()
        },
    )
    .unwrap();
    assert_eq!(venv.verdict, Verdict::Undetermined);
    let h = venv.handle.unwrap();

    let (penv, _) = run_plan_obs(
        &ir,
        Some(&tmp.path),
        &PlanObsRequest {
            mode: PlanObsMode::FromHandle,
            from_handle: Some(h),
            ..PlanObsRequest::default()
        },
    );
    assert_eq!(penv.verdict, Verdict::Established);
    assert_eq!(
        penv.proof_scope.as_ref().unwrap().backends_used,
        vec![BackendKind::Needed, BackendKind::Observe]
    );
    assert!(
        penv.missing_slots
            .iter()
            .any(|s| s.subject == "a1" && s.field == "hidden_fee")
    );
    assert!(!penv.next_actions.is_empty());

    // 2. --check-fibers: pub_only -> Refuted (VisibilityGap), pub_and_fee -> Established
    let (f_bad, _) = run_plan_obs(
        &ir,
        Some(&tmp.path),
        &PlanObsRequest {
            mode: PlanObsMode::CheckFibers,
            snapshot: Some("s_gap".to_owned()),
            targets: vec!["ObsLaw.fee_ok".to_owned()],
            exposes: vec!["ObsLaw.pub_only".to_owned()],
            ..PlanObsRequest::default()
        },
    );
    assert_eq!(f_bad.verdict, Verdict::Refuted);
    assert_eq!(
        f_bad.proof_scope.as_ref().unwrap().backends_used,
        vec![BackendKind::CheckFibers]
    );
    assert!(
        f_bad
            .findings
            .iter()
            .any(|f| f.kind == FindingKind::VisibilityGap)
    );

    let (f_ok, _) = run_plan_obs(
        &ir,
        Some(&tmp.path),
        &PlanObsRequest {
            mode: PlanObsMode::CheckFibers,
            snapshot: Some("s_gap".to_owned()),
            targets: vec!["ObsLaw.fee_ok".to_owned()],
            exposes: vec!["ObsLaw.pub_and_fee".to_owned()],
            ..PlanObsRequest::default()
        },
    );
    assert_eq!(f_ok.verdict, Verdict::Established);
}

#[test]
fn plan_obs_interpretation_robust_adaptive_and_n12_empty_fiber() {
    let tmp = TempDir::new("interp");
    let schema = r#"
schema InterpSch version 1 {
  entity Cfg "cfg" {
    base_rate: Z "base_rate";
    secret_tax: Z "secret_tax";
    mode_flag: Z "mode_flag";
  }
}
"#;
    let law = r#"
law InterpLaw using InterpSch {
  view inspect_tax(c: Cfg): Z observe_cost 2 = c.secret_tax;
  view inspect_mode(c: Cfg): Z observe_cost 5 = c.mode_flag;
  invariant required tax_bounded(c: Cfg) {
    c.base_rate + c.secret_tax <= 15
  }
}
"#;
    let map = r#"
archmap InterpMap using InterpSch {
  origin o observed via static_analysis @ "interp.rs:1";
  origin p proposed via llm_candidate @ "interp.rs:10";

  snapshot s1 by o {
    subject c1: Cfg { base_rate = 10; }
  }

  interpretation mixed_tax on s1 {
    branch b_low by p {
      c1.base_rate = 10;
      c1.secret_tax = 3;
      c1.mode_flag = 1;
    }
    branch b_high by p {
      c1.base_rate = 10;
      c1.secret_tax = 9;
      c1.mode_flag = 2;
    }
  }

  interpretation empty_fiber_case on s1 {
    branch b_mismatch by p {
      c1.base_rate = 999;
      c1.secret_tax = 1;
      c1.mode_flag = 1;
    }
  }
}
"#;
    let ir = compile_inline(schema, law, map);

    // 1. 複数解釈分岐（mixed）＋ --adaptive: Robustness + Chevalley + Observations + RepairObs
    let (env_mixed, ev_mixed) = run_plan_obs(
        &ir,
        Some(&tmp.path),
        &PlanObsRequest {
            mode: PlanObsMode::Interpretation,
            interpretation: Some("mixed_tax".to_owned()),
            targets: vec!["InterpLaw.tax_bounded".to_owned()],
            adaptive: true,
            ..PlanObsRequest::default()
        },
    );
    assert_eq!(env_mixed.verdict, Verdict::Refuted);
    let scope_mixed = env_mixed.proof_scope.as_ref().unwrap();
    assert!(scope_mixed.backends_used.contains(&BackendKind::Robustness));
    assert!(
        scope_mixed
            .backends_used
            .contains(&BackendKind::Observations)
    );
    assert!(scope_mixed.backends_used.contains(&BackendKind::RepairObs));
    assert!(ev_mixed.certificates.contains_key("robustness"));
    assert!(ev_mixed.certificates.contains_key("observations"));
    assert!(ev_mixed.certificates.contains_key("repair_obs"));
    assert!(
        env_mixed
            .candidates
            .iter()
            .any(|c| c.kind == "minimal_observation_set"
                && !c.label.is_empty()
                && c.cost.as_deref() == Some("2"))
    );

    // 2. N-12: 空解釈ファイバは vacuous Established ではなく Undetermined(empty_interpretation_fiber)
    let (env_empty, _) = run_plan_obs(
        &ir,
        Some(&tmp.path),
        &PlanObsRequest {
            mode: PlanObsMode::Interpretation,
            interpretation: Some("empty_fiber_case".to_owned()),
            targets: vec!["InterpLaw.tax_bounded".to_owned()],
            ..PlanObsRequest::default()
        },
    );
    assert_eq!(env_empty.verdict, Verdict::Undetermined);
    assert_eq!(env_empty.exit_code, 2);
    assert!(
        env_empty
            .proof_scope
            .as_ref()
            .unwrap()
            .vacuously_true_empty_fiber
    );
    assert!(
        env_empty
            .findings
            .iter()
            .any(|f| f.code == "empty_interpretation_fiber")
    );
}

#[test]
fn plan_obs_from_trace_hankel_realization_minimality_and_compare() {
    let tmp = TempDir::new("hankel");
    let schema = r#"
schema TrSch version 1 {
  entity Acc "acc" {
    bal: Z "bal";
  }
}
"#;
    let law = r#"
law TrLaw using TrSch {
  operation inc(a: Acc) {
    a.bal' = a.bal + 1;
  }
}
"#;
    let map = r#"
archmap TrMap using TrSch {
  origin o observed via runtime_observation @ "tr.rs:1";
  snapshot s0 by o {
    subject a1: Acc { bal = 1; }
  }
  // 1-dim accumulator: [] => 1, [inc] => 2
  trace fsm_a on Acc observing Z by o {
    [ ] => 1;
    [ inc(1) ] => 2;
  }
  // Equivalent 1-dim trace: [] => 1, [inc] => 2
  trace fsm_same on Acc observing Z by o {
    [ ] => 1;
    [ inc(1) ] => 2;
  }
  // Distinct 1-dim trace: [] => 1, [inc] => 5
  trace fsm_diff on Acc observing Z by o {
    [ ] => 1;
    [ inc(1) ] => 5;
  }
  // Incomplete trace (missing length-2 & length-3 entries for N=2 -> 2N-1=3)
  trace fsm_incomplete on Acc observing Z by o {
    [ ] => 1;
    [ inc(1) ] => 2;
  }
}
"#;
    let ir = compile_inline(schema, law, map);

    // 1. 合成 ＋ --check-minimality ＋ 同型 --compare
    let (env_iso, ev_iso) = run_plan_obs(
        &ir,
        Some(&tmp.path),
        &PlanObsRequest {
            mode: PlanObsMode::FromTrace,
            trace: Some("fsm_a".to_owned()),
            default_max_state_dim: Some(1),
            compare: Some("fsm_same".to_owned()),
            check_minimality: true,
            ..PlanObsRequest::default()
        },
    );
    assert_eq!(env_iso.verdict, Verdict::Established);
    assert_eq!(
        env_iso.proof_scope.as_ref().unwrap().backends_used,
        vec![BackendKind::HankelRealization]
    );
    assert!(env_iso.proof_scope.as_ref().unwrap().bounded);
    assert!(ev_iso.certificates.contains_key("hankel_realization"));
    assert!(
        env_iso
            .findings
            .iter()
            .any(|f| f.kind == FindingKind::Realization)
    );

    // 2. 非同型比較 -> Refuted + Counterexample separating word
    let (env_diff, _) = run_plan_obs(
        &ir,
        Some(&tmp.path),
        &PlanObsRequest {
            mode: PlanObsMode::FromTrace,
            trace: Some("fsm_a".to_owned()),
            max_state_dims: BTreeMap::from([("TrSch.Acc".to_owned(), 1)]),
            compare: Some("fsm_diff".to_owned()),
            ..PlanObsRequest::default()
        },
    );
    assert_eq!(env_diff.verdict, Verdict::Refuted);
    assert!(
        env_diff
            .findings
            .iter()
            .any(|f| f.kind == FindingKind::Counterexample
                && f.code == "non_isomorphic_realizations")
    );

    // 3. 2N-1 未達欠測トレース -> Undetermined (unobserved_dependency)
    let (env_inc, _) = run_plan_obs(
        &ir,
        Some(&tmp.path),
        &PlanObsRequest {
            mode: PlanObsMode::FromTrace,
            trace: Some("fsm_incomplete".to_owned()),
            default_max_state_dim: Some(2),
            ..PlanObsRequest::default()
        },
    );
    assert_eq!(env_inc.verdict, Verdict::Undetermined);
    assert_eq!(env_inc.exit_code, 2);
}
