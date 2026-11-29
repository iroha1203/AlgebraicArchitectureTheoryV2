use super::*;
use crate::convert::{ShigureBindings, SubjectTarget};
use crate::ir::change::PointDomain;
use crate::ir::result::{SilenceReason, Verdict};
use crate::solver::{ShigureQueryKind, execute_shigure_task, solve_revision_task};
use archsig_common::control::Control;
use archsig_input::definition::check_definitions;
use archsig_input::input::{InputSources, check_inputs};

const ACCT_DEF: &str = r#"{
  "format": "archsig.atom-definition/1",
  "semantics": "archsig/0.6.0",
  "vocabularies": [{
    "semantics": "archsig/0.6.0",
    "namespace": "Ledger",
    "version": "1",
    "dependencies": [],
    "declarations": [{
      "kind": "entity", "name": "Ledger.Account", "meaning": "勘定",
      "parameters": [],
      "fields": [
        {"name": "checking", "type": "Q", "meaning": "当座"},
        {"name": "savings", "type": "Q", "meaning": "貯蓄"}
      ],
      "alignments": []
    }]
  }]
}"#;

fn acct_digest() -> String {
    let checked = check_definitions(&[("d0", ACCT_DEF.as_bytes())]).unwrap();
    checked
        .vocabularies()
        .values()
        .next()
        .map(|v| {
            format!(
                "sha256:{}",
                v.digest.strip_prefix("sha256:").unwrap_or(&v.digest)
            )
        })
        .unwrap()
}

fn empty_archmap(digest: &str) -> String {
    format!(
        r#"{{
  "format": "archsig.archmap/2",
  "semantics": "archsig/0.6.0",
  "vocabularies": [{{"namespace": "Ledger", "version": "1", "digest": "{digest}"}}],
  "sources": [{{"id": "src1", "uri": "file://acct.rs", "revision": "r1", "digest": "sha256:0000000000000000000000000000000000000000000000000000000000000001"}}],
  "origins": [{{"id": "o_rt", "mode": "observed", "kind": "runtime_observation", "method": "rt", "locations": [{{"source": "src1", "path": "src/acct.rs", "span": [0, 10]}}], "note": "rt"}}],
  "snapshots": []
}}"#
    )
}

#[test]
fn bridge_lowers_polynomial_reading_to_established_refuted_and_solve() {
    let digest = acct_digest();
    let law = format!(
        r#"law "archsig.law/2" semantics "archsig/0.6.0";
reading AcctOps {{
  use vocabulary Ledger version "1" digest "{digest}";
  view total(a: Account): Q = a.checking + a.savings;
  law required fixed_reserve(a: Account): a.checking + a.savings = 100;
  change move_to_savings(a: Account, delta: Q) = a with {{
    checking = a.checking - delta,
    savings = a.savings + delta
  }};
  change bump_checking(a: Account, eps: Q) = a with {{
    checking = a.checking + eps,
    savings = a.savings
  }};
  change bad_bump(a: Account) = a with {{
    checking = a.checking + 1,
    savings = a.savings
  }};
}}
"#
    );
    let inputs = check_inputs(
        InputSources::from_bytes(
            vec![ACCT_DEF.as_bytes().to_vec()],
            law.into_bytes(),
            empty_archmap(&digest).into_bytes(),
        ),
        &Control::unlimited(),
    )
    .unwrap();

    // total(a) and fixed_reserve(a) are invariant under move_to_savings
    let task_ok = lower_reading_task(
        &inputs,
        "AcctOps.move_to_savings",
        None,
        &ShigureBindings::default(),
    )
    .unwrap();
    let out_ok = execute_shigure_task(&task_ok, ShigureQueryKind::SemanticPreservation);
    assert_eq!(out_ok.verdict, Verdict::Established);

    // bad_bump unconditionally breaks total and fixed_reserve -> Refuted
    let task_uncond_bad =
        lower_reading_task(&inputs, "bad_bump", None, &ShigureBindings::default()).unwrap();
    let out_uncond_bad =
        execute_shigure_task(&task_uncond_bad, ShigureQueryKind::SemanticPreservation);
    assert_eq!(out_uncond_bad.verdict, Verdict::Refuted);

    // bump_checking(a, eps) solves conditional preservation restoring eps = 0
    let task_bad =
        lower_reading_task(&inputs, "bump_checking", None, &ShigureBindings::default()).unwrap();
    let out_solve = execute_shigure_task(&task_bad, ShigureQueryKind::ConditionalSolutionSpace);
    assert_eq!(out_solve.verdict, Verdict::Established);
    let restored = out_solve.restored.expect("eps = 0 restored");
    assert_eq!(
        restored
            .parameter_assignments
            .get("eps")
            .map(String::as_str),
        Some("0")
    );
}

#[test]
fn bridge_rejects_inequality_if_and_guard_with_explicit_undetermined() {
    let digest = acct_digest();
    let law_nonpoly = format!(
        r#"law "archsig.law/2" semantics "archsig/0.6.0";
reading Guarded {{
  use vocabulary Ledger version "1" digest "{digest}";
  law required nonneg(a: Account): a.checking >= 0;
  change bump(a: Account, k: Q) when k != 0 = a with {{
    checking = a.checking + k
  }};
}}
"#
    );
    let inputs = check_inputs(
        InputSources::from_bytes(
            vec![ACCT_DEF.as_bytes().to_vec()],
            law_nonpoly.into_bytes(),
            empty_archmap(&digest).into_bytes(),
        ),
        &Control::unlimited(),
    )
    .unwrap();
    let res = lower_reading_task(&inputs, "Guarded.bump", None, &ShigureBindings::default());
    assert!(matches!(
        res,
        BridgeOutcome::Unsupported(SilenceReason::ApplicabilityConditionNotMet { .. })
    ));

    let law_ineq = format!(
        r#"law "archsig.law/2" semantics "archsig/0.6.0";
reading IneqLaw {{
  use vocabulary Ledger version "1" digest "{digest}";
  law required nonneg(a: Account): a.checking >= 0;
  change bump(a: Account, k: Q) = a with {{
    checking = a.checking + k
  }};
}}
"#
    );
    let inputs2 = check_inputs(
        InputSources::from_bytes(
            vec![ACCT_DEF.as_bytes().to_vec()],
            law_ineq.into_bytes(),
            empty_archmap(&digest).into_bytes(),
        ),
        &Control::unlimited(),
    )
    .unwrap();
    assert!(matches!(
        lower_reading_task(&inputs2, "IneqLaw", None, &ShigureBindings::default()),
        BridgeOutcome::Unsupported(SilenceReason::ApplicabilityConditionNotMet { .. })
    ));
}

#[test]
fn bridge_revision_and_subject_binding_preserve_snf_and_unobserved() {
    let digest = acct_digest();
    let law = format!(
        r#"law "archsig.law/2" semantics "archsig/0.6.0";
reading LinearAcct {{
  use vocabulary Ledger version "1" digest "{digest}";
  law required sum_rule(a: Account): a.checking + a.savings = 100;
  law required diff_rule(a: Account): a.checking - a.savings = 20;
}}
"#
    );
    let map = format!(
        r#"{{
  "format": "archsig.archmap/2",
  "semantics": "archsig/0.6.0",
  "vocabularies": [{{"namespace": "Ledger", "version": "1", "digest": "{digest}"}}],
  "sources": [{{"id": "src1", "uri": "file://acct.rs", "revision": "r1", "digest": "sha256:0000000000000000000000000000000000000000000000000000000000000001"}}],
  "origins": [{{"id": "o_rt", "mode": "observed", "kind": "runtime_observation", "method": "rt", "locations": [{{"source": "src1", "path": "src/acct.rs", "span": [0, 10]}}], "note": "rt"}}],
  "snapshots": [
    {{
      "id": "s1", "origin": "o_rt",
      "subjects": [
        {{"id": "acc1", "type": "Ledger.Account", "origin": "o_rt"}},
        {{"id": "acc2", "type": "Ledger.Account", "origin": "o_rt"}}
      ],
      "atoms": [
        {{"id": "a1", "subject": "acc1", "field": "Ledger.Account.checking", "value": ["60", "1"], "origin": "o_rt"}},
        {{"id": "a2", "subject": "acc1", "field": "Ledger.Account.savings", "value": ["40", "1"], "origin": "o_rt"}},
        {{"id": "a3", "subject": "acc2", "field": "Ledger.Account.checking", "value": ["60", "1"], "origin": "o_rt"}}
      ]
    }}
  ]
}}"#
    );
    let inputs = check_inputs(
        InputSources::from_bytes(
            vec![ACCT_DEF.as_bytes().to_vec()],
            law.into_bytes(),
            map.into_bytes(),
        ),
        &Control::unlimited(),
    )
    .unwrap();

    let mut bind_ok = ShigureBindings::default();
    bind_ok.subject_bindings.insert(
        "Account".into(),
        SubjectTarget {
            snapshot: "s1".into(),
            subject: "acc1".into(),
        },
    );
    let rev_task =
        lower_reading_revision_single(&inputs, "LinearAcct", "s1", "s1", &bind_ok).unwrap();
    let rev_out = solve_revision_task(&rev_task);
    assert_eq!(rev_out.verdict, Verdict::Established);
    let snf = rev_out.revision.unwrap().snf_reuse.unwrap();
    assert!(snf.reused_snf);
    assert!(snf.reeval.matched);

    // acc2 has missing savings -> UnobservedDependency (no silent 0 completion)
    let mut bind_missing = ShigureBindings::default();
    bind_missing.subject_bindings.insert(
        "Account".into(),
        SubjectTarget {
            snapshot: "s1".into(),
            subject: "acc2".into(),
        },
    );
    let rev_miss =
        lower_reading_revision_single(&inputs, "LinearAcct", "s1", "s1", &bind_missing).unwrap();
    let miss_out = solve_revision_task(&rev_miss);
    assert!(matches!(
        miss_out.verdict,
        Verdict::Undetermined(SilenceReason::UnobservedDependency { .. })
    ));
}

#[test]
fn bridge_lowers_polynomial_reading_to_interaction_order() {
    let digest = acct_digest();
    let law = format!(
        r#"law "archsig.law/2" semantics "archsig/0.6.0";
reading AcctInteract {{
  use vocabulary Ledger version "1" digest "{digest}";
  view total(a: Account): Q = a.checking + a.savings;
  law required fixed_reserve(a: Account): a.checking + a.savings = 100;
  change cross_bump(a: Account, p: Q, q: Q) = a with {{
    checking = a.checking + p * q,
    savings = a.savings
  }};
}}
"#
    );
    let inputs = check_inputs(
        InputSources::from_bytes(
            vec![ACCT_DEF.as_bytes().to_vec()],
            law.into_bytes(),
            empty_archmap(&digest).into_bytes(),
        ),
        &Control::unlimited(),
    )
    .unwrap();

    let task = lower_reading_task_for_query(
        &inputs,
        "AcctInteract.cross_bump",
        None,
        &ShigureBindings::default(),
        ShigureQueryKind::InteractionAnalysis,
    )
    .unwrap();
    let out = execute_shigure_task(&task, ShigureQueryKind::InteractionAnalysis);
    assert_eq!(out.verdict, Verdict::Established);
    assert_eq!(out.point_domain, PointDomain::UniversalRing);
    let summary = out.interaction.expect("interaction summary");
    assert_eq!(summary.parameters, vec!["p".to_owned(), "q".to_owned()]);
    assert_eq!(summary.min_interacting_variables, Some(2));
    assert_eq!(summary.max_vanishing_subset_size, Some(1));
    assert_eq!(
        summary.minimal_failing_subsets,
        vec![vec!["p".to_owned(), "q".to_owned()]]
    );
}
