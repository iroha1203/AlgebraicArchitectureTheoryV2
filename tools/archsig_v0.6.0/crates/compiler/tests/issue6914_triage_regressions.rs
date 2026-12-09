//! Issue #6914 回帰テスト: `triage` singleton 座標射影・`varying_rev_reachable` 枝刈り等価性。

use crate::common;

use archsig_common::control::Control;
use archsig_compiler::CompileCtx;
use archsig_compiler::{TriageRequest, compile_and_run_triage_with_jobs};
use archsig_ir::{SourceFreshness, Verdict, WireJsonExt};
use common::compile_inline;

#[test]
fn issue6914_triage_singleton_projection_preserves_verdict_conflicts_and_support_goal() {
    let schema = r#"
schema S version 1 {
  entity Service "svc" {
    cap: Z "cap";
  }
  entity Node "nd" {
    load: Z "load";
    owner: Ref<Service> "owner";
  }
}
"#;
    let law = r#"
law L using S {
  invariant required svc_ok(s: Service) {
    (s.cap >= 10) and (forall m: Node . m.load <= s.cap)
  }
}
"#;

    // Case 1: s_1..s_3 are singleton-satisfied; candidate s_0.cap = 5 violates svc_ok.
    let map_conflict = r#"
archmap M1 using S {
  origin o_sa observed via static_analysis @ "m.rs:1";
  origin o_llm proposed via llm_candidate @ "m.rs:2";
  snapshot v1 by o_sa {
    subject s_0: Service by o_sa { cap = 20; }
    subject n_0: Node by o_sa { load = 10; owner = @v1/s_0; }
    subject s_1: Service by o_sa { cap = 20; }
    subject n_1: Node by o_sa { load = 10; owner = @v1/s_1; }
    subject s_2: Service by o_sa { cap = 20; }
    subject n_2: Node by o_sa { load = 10; owner = @v1/s_2; }
    candidate s_0.cap = 5 by o_llm;
  }
}
"#;
    let ir1 = compile_inline(schema, law, map_conflict);
    let ctrl = Control::unlimited();
    let ctx1 = CompileCtx {
        ir: &ir1,
        control: &ctrl,
        state_dir: None,
        no_cache: true,
        no_fsync: false,
        source_freshness: SourceFreshness::Fresh,
    };
    let (env1, ev1) = compile_and_run_triage_with_jobs(
        &ctx1,
        &TriageRequest {
            snapshot: Some("v1".to_owned()),
            ..TriageRequest::default()
        },
        1,
    )
    .unwrap();
    let (env1_j4, ev1_j4) = compile_and_run_triage_with_jobs(
        &ctx1,
        &TriageRequest {
            snapshot: Some("v1".to_owned()),
            ..TriageRequest::default()
        },
        4,
    )
    .unwrap();
    assert_eq!(env1.verdict, Verdict::Refuted);
    assert_eq!(env1_j4.verdict, Verdict::Refuted);
    let codes1: Vec<&str> = env1.findings.iter().map(|f| f.code.as_str()).collect();
    let codes1_j4: Vec<&str> = env1_j4.findings.iter().map(|f| f.code.as_str()).collect();
    assert_eq!(codes1, codes1_j4);
    assert!(codes1.contains(&"multisource_conflict") && codes1.contains(&"conflict_set"));
    let ms1 = ev1.certificates["multisource"]
        .as_obj("multisource")
        .unwrap();
    assert!(ms1.contains_key("support_goal"));
    assert_eq!(
        ev1.certificates["multisource"],
        ev1_j4.certificates["multisource"]
    );

    // Case 2: All singleton invariants satisfied + singleton_tautology fallback keeps support_goal.
    let map_ok = r#"
archmap M2 using S {
  origin o_sa observed via static_analysis @ "m.rs:1";
  origin o_llm proposed via llm_candidate @ "m.rs:2";
  snapshot v1 by o_sa {
    subject s_0: Service by o_sa { cap = 20; }
    subject n_0: Node by o_sa { load = 10; owner = @v1/s_0; }
    subject s_1: Service by o_sa { cap = 20; }
    subject n_1: Node by o_sa { load = 10; owner = @v1/s_1; }
    candidate s_0.cap = 20 by o_llm;
  }
}
"#;
    let ir2 = compile_inline(schema, law, map_ok);
    let ctx2 = CompileCtx {
        ir: &ir2,
        control: &ctrl,
        state_dir: None,
        no_cache: true,
        no_fsync: false,
        source_freshness: SourceFreshness::Fresh,
    };
    let (env2, ev2) = compile_and_run_triage_with_jobs(
        &ctx2,
        &TriageRequest {
            snapshot: Some("v1".to_owned()),
            ..TriageRequest::default()
        },
        1,
    )
    .unwrap();
    assert_eq!(env2.verdict, Verdict::Established, "{env2:?}");
    let ms2 = ev2.certificates["multisource"]
        .as_obj("multisource")
        .unwrap();
    assert!(ms2.contains_key("support_goal"));

    // Case 3: Singleton observed violation on s_1 produces Refuted even with consistent s_0.
    let map_violated = r#"
archmap M3 using S {
  origin o_sa observed via static_analysis @ "m.rs:1";
  origin o_llm proposed via llm_candidate @ "m.rs:2";
  snapshot v1 by o_sa {
    subject s_0: Service by o_sa { cap = 20; }
    subject n_0: Node by o_sa { load = 10; owner = @v1/s_0; }
    subject s_1: Service by o_sa { cap = 5; }
    subject n_1: Node by o_sa { load = 10; owner = @v1/s_1; }
    candidate s_0.cap = 25 by o_llm;
  }
}
"#;
    let ir3 = compile_inline(schema, law, map_violated);
    let ctx3 = CompileCtx {
        ir: &ir3,
        control: &ctrl,
        state_dir: None,
        no_cache: true,
        no_fsync: false,
        source_freshness: SourceFreshness::Fresh,
    };
    let (env3, _) = compile_and_run_triage_with_jobs(
        &ctx3,
        &TriageRequest {
            snapshot: Some("v1".to_owned()),
            ..TriageRequest::default()
        },
        1,
    )
    .unwrap();
    assert_eq!(env3.verdict, Verdict::Refuted, "{env3:?}");
}
