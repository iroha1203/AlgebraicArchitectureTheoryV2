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

#[test]
fn bridge_lowers_rat_constants_in_q_reading_and_rejects_other_builtins() {
    let digest = acct_digest();
    let law = format!(
        r#"law "archsig.law/2" semantics "archsig/0.6.0";
reading RatOps {{
  use vocabulary Ledger version "1" digest "{digest}";
  view shifted_total(a: Account): Q = a.checking + a.savings - rat(1, 2);
  law required target_sum(a: Account): a.checking + a.savings = rat(3, 2);
  law required half_unit(a: Account): a.checking - a.checking + rat(2, 4) = rat(1, 2);
  change move_exact(a: Account, delta: Q) = a with {{
    checking = a.checking - delta,
    savings = a.savings + delta
  }};
  change bump_half(a: Account, eps: Q) = a with {{
    checking = a.checking + eps - rat(1, 2),
    savings = a.savings
  }};
  change cross_rat(a: Account, p: Q, q: Q) = a with {{
    checking = a.checking + rat(1, 2) * p * q,
    savings = a.savings
  }};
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
  "snapshots": [{{
    "id": "s1", "origin": "o_rt",
    "subjects": [{{"id": "acc1", "type": "Ledger.Account", "origin": "o_rt"}}],
    "atoms": [
      {{"id": "a1", "subject": "acc1", "field": "Ledger.Account.checking", "value": ["1", "1"], "origin": "o_rt"}},
      {{"id": "a2", "subject": "acc1", "field": "Ledger.Account.savings", "value": ["1", "2"], "origin": "o_rt"}}
    ]
  }}]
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

    // 1. SemanticPreservation with rat(3, 2), rat(2, 4), rat(1, 2)
    let task_pres = lower_reading_task(
        &inputs,
        "RatOps.move_exact",
        None,
        &ShigureBindings::default(),
    )
    .unwrap();
    let out_pres = execute_shigure_task(&task_pres, ShigureQueryKind::SemanticPreservation);
    assert_eq!(out_pres.verdict, Verdict::Established);

    // 2. ConditionalSolutionSpace: bump_half adds (eps - 1/2), so eps = 1/2 restores invariant
    let task_solve = lower_reading_task(
        &inputs,
        "RatOps.bump_half",
        None,
        &ShigureBindings::default(),
    )
    .unwrap();
    let out_solve = execute_shigure_task(&task_solve, ShigureQueryKind::ConditionalSolutionSpace);
    assert_eq!(out_solve.verdict, Verdict::Established);
    let restored = out_solve.restored.expect("eps = 1/2 restored");
    assert_eq!(
        restored
            .parameter_assignments
            .get("eps")
            .map(String::as_str),
        Some("1/2")
    );

    // 3. InteractionAnalysis with rat(1, 2) coefficient
    let task_inter = lower_reading_task_for_query(
        &inputs,
        "RatOps.cross_rat",
        None,
        &ShigureBindings::default(),
        ShigureQueryKind::InteractionAnalysis,
    )
    .unwrap();
    let out_inter = execute_shigure_task(&task_inter, ShigureQueryKind::InteractionAnalysis);
    assert_eq!(out_inter.verdict, Verdict::Established);
    let inter = out_inter.interaction.expect("interaction summary");
    assert_eq!(
        inter.minimal_failing_subsets,
        vec![vec!["p".to_owned(), "q".to_owned()]]
    );

    // 4. Revision lowering with rat(3, 2) constant and negative -rat(1, 2)
    let rev_task = lower_reading_revision_single(
        &inputs,
        "RatOps",
        "s1",
        "s1",
        &ShigureBindings::default(),
    )
    .unwrap();
    let rev_out = solve_revision_task(&rev_task);
    assert_eq!(rev_out.verdict, Verdict::Established);

    // 5. Negative rat (-rat(1, 2)) also lowers accurately
    let law_neg = format!(
        r#"law "archsig.law/2" semantics "archsig/0.6.0";
reading NegRat {{
  use vocabulary Ledger version "1" digest "{digest}";
  law required neg_sum(a: Account): a.checking + a.savings = -rat(1, 2);
  change fix_neg(a: Account, eps: Q) = a with {{
    checking = a.checking + eps + -rat(1, 2),
    savings = a.savings
  }};
}}
"#
    );
    let inputs_neg = check_inputs(
        InputSources::from_bytes(
            vec![ACCT_DEF.as_bytes().to_vec()],
            law_neg.into_bytes(),
            empty_archmap(&digest).into_bytes(),
        ),
        &Control::unlimited(),
    )
    .unwrap();
    let task_neg = lower_reading_task(
        &inputs_neg,
        "NegRat.fix_neg",
        None,
        &ShigureBindings::default(),
    )
    .unwrap();
    let out_neg = execute_shigure_task(&task_neg, ShigureQueryKind::ConditionalSolutionSpace);
    assert_eq!(out_neg.verdict, Verdict::Established);
    assert_eq!(
        out_neg
            .restored
            .expect("eps = 1/2 restored")
            .parameter_assignments
            .get("eps")
            .map(String::as_str),
        Some("1/2")
    );

    // 6. Non-rat non-view function call (lambda value call) remains outside bridge_polynomial_subset
    let law_non_rat_call = format!(
        r#"law "archsig.law/2" semantics "archsig/0.6.0";
reading NonRatCall {{
  use vocabulary Ledger version "1" digest "{digest}";
  law required via_fn(a: Account): a.checking = (let id = fn(x: Q) => x in id(a.savings));
  change noop(a: Account) = a with {{
    checking = a.checking,
    savings = a.savings
  }};
}}
"#
    );
    let inputs_non_rat = check_inputs(
        InputSources::from_bytes(
            vec![ACCT_DEF.as_bytes().to_vec()],
            law_non_rat_call.into_bytes(),
            empty_archmap(&digest).into_bytes(),
        ),
        &Control::unlimited(),
    )
    .unwrap();
    assert!(matches!(
        lower_reading_task(
            &inputs_non_rat,
            "NonRatCall.noop",
            None,
            &ShigureBindings::default()
        ),
        BridgeOutcome::Unsupported(SilenceReason::ApplicabilityConditionNotMet { ref condition, .. })
            if condition == "bridge_polynomial_subset"
    ));
}
