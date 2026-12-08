//! Issue #6918 Pillar 1: `findings[].detail` の統一スキーマと fail-closed 実行時検証テスト。

use archsig_ir::finding_detail::{
    anchor_drift_detail, detail_text, guarded_ops_detail, handle_candidate_detail,
    invariant_violated_detail, partial_refuted_detail, subset_certificate_detail,
    undetermined_detail, unobserved_dependency_detail, why_not_allow_detail, why_not_fix_detail,
    why_not_goal_detail, why_not_invariant_detail,
};
use archsig_ir::{
    Finding, FindingKind, RESPONSE_FORMAT, RESPONSE_SEMANTICS, ResponseEnvelope, Severity,
    UndeterminedCode, Verdict, WireJson, validate_finding_detail,
};
use std::collections::BTreeMap;

fn mk_finding(kind: FindingKind, code: &str, detail: WireJson) -> Finding {
    Finding {
        id: "f_test".to_owned(),
        kind,
        severity: Severity::Blocking,
        code: code.to_owned(),
        title: "test finding".to_owned(),
        detail,
        locations: Vec::new(),
    }
}

fn minimal_envelope(
    cmd: &str,
    verdict: Verdict,
    exit_code: u8,
    findings: Vec<Finding>,
) -> ResponseEnvelope {
    ResponseEnvelope {
        format: RESPONSE_FORMAT.to_owned(),
        semantics: RESPONSE_SEMANTICS.to_owned(),
        command: cmd.to_owned(),
        verdict,
        exit_code,
        interrupt_kind: None,
        handle: Some("h_ver_0123456789ab".to_owned()),
        summary: "summary".to_owned(),
        findings,
        candidates: Vec::new(),
        missing_slots: Vec::new(),
        next_actions: Vec::new(),
        proof_scope: None,
        evidence_ref: Some(".archsig/evidence/h_ver_0123456789ab.json".to_owned()),
        issues: Vec::new(),
    }
}

#[test]
fn all_26_undetermined_codes_pass_with_builders_and_fail_on_missing_fields() {
    for &uc in &UndeterminedCode::ALL {
        let valid = match uc {
            UndeterminedCode::UnobservedDependency => {
                unobserved_dependency_detail("missing s.f", vec!["v1/s.f".to_owned()], &[])
            }
            UndeterminedCode::GuardedOperationRequiresModelCheck => {
                guarded_ops_detail("guarded op", vec!["L.step".to_owned()], Some("v1"))
            }
            other => undetermined_detail(other, format!("reason: {}", other.as_str())),
        };
        let f = mk_finding(FindingKind::UndeterminedReason, uc.as_str(), valid);
        validate_finding_detail(&f).unwrap_or_else(|e| panic!("failed for {}: {e}", uc.as_str()));

        // 非 Object (`null`) は必ず拒否される。
        let f_null = mk_finding(FindingKind::UndeterminedReason, uc.as_str(), WireJson::Null);
        assert!(validate_finding_detail(&f_null).is_err());

        // `detail.code` 不一致は拒否される。
        let mismatch = WireJson::obj([
            ("code", WireJson::Str("wrong_code".to_owned())),
            ("detail", WireJson::Str("x".to_owned())),
        ]);
        let f_mis = mk_finding(FindingKind::UndeterminedReason, uc.as_str(), mismatch);
        assert!(validate_finding_detail(&f_mis).is_err());
    }

    // `unobserved_dependency` で `missing_slots` 欠落は拒否。
    let bad_unobs = undetermined_detail(UndeterminedCode::UnobservedDependency, "no slots");
    assert!(
        validate_finding_detail(&mk_finding(
            FindingKind::Missing,
            UndeterminedCode::UnobservedDependency.as_str(),
            bad_unobs,
        ))
        .is_err()
    );

    // `guarded_operation_requires_model_check` で `guarded_operations` 欠落は拒否。
    let bad_guard = undetermined_detail(
        UndeterminedCode::GuardedOperationRequiresModelCheck,
        "no ops",
    );
    assert!(
        validate_finding_detail(&mk_finding(
            FindingKind::UndeterminedReason,
            UndeterminedCode::GuardedOperationRequiresModelCheck.as_str(),
            bad_guard,
        ))
        .is_err()
    );
}

#[test]
fn domain_finding_builders_and_negative_validations() {
    let binds = BTreeMap::from([("n".to_owned(), "@v1/s1".to_owned())]);
    let samples = vec![
        mk_finding(
            FindingKind::Violation,
            "invariant_violated",
            invariant_violated_detail("L.inv", &binds, "violated"),
        ),
        mk_finding(
            FindingKind::Violation,
            "partial_refuted",
            partial_refuted_detail("L.inv", "refuted under partial eval"),
        ),
        mk_finding(
            FindingKind::Obstruction,
            "syzygy_lift_diagnosis",
            subset_certificate_detail(
                1,
                2,
                WireJson::obj([("status", WireJson::Str("ok".to_owned()))]),
            ),
        ),
        mk_finding(
            FindingKind::CandidateSolution,
            "handle_candidate",
            handle_candidate_detail(0, "repair", "set x=1", Some("1"), WireJson::Null),
        ),
        mk_finding(
            FindingKind::Regression,
            "line_shifted",
            anchor_drift_detail("src/main.rs", "1-3", Some("o1")),
        ),
        mk_finding(
            FindingKind::Conflict,
            "merge_slot_conflict",
            detail_text("conflicting candidates"),
        ),
        mk_finding(
            FindingKind::Violation,
            "why_not_fix_violated",
            why_not_fix_detail("field", "n.tag", "fixed field modified"),
        ),
        mk_finding(
            FindingKind::Violation,
            "why_not_allow_out_of_scope",
            why_not_allow_detail(
                "value_out_of_range",
                "n",
                "mode",
                "Mode.C",
                Some(vec!["Mode.A".to_owned()]),
                "not in finite allow domain",
            ),
        ),
        mk_finding(
            FindingKind::Violation,
            "why_not_goal_violated",
            why_not_goal_detail("goal", "n.tag == 1", "goal evaluates to false"),
        ),
        mk_finding(
            FindingKind::Violation,
            "why_not_invariant_violated",
            why_not_invariant_detail("L.inv", &binds, "invariant evaluates to false"),
        ),
    ];

    for f in &samples {
        validate_finding_detail(f).unwrap_or_else(|e| panic!("failed for {}: {e}", f.code));
    }

    // 未知コードは fail-closed で拒否される。
    let unknown = mk_finding(
        FindingKind::Violation,
        "totally_unknown_custom_code",
        detail_text("msg"),
    );
    assert!(validate_finding_detail(&unknown).is_err());

    // 空オブジェクト `{}` は非空規約により fail-closed で拒否される。
    let empty_obj = mk_finding(
        FindingKind::Counterexample,
        "interpretation_robustness_refuted",
        WireJson::Obj(archsig_ir::WireJsonObject::new()),
    );
    assert!(validate_finding_detail(&empty_obj).is_err());

    // `ResponseEnvelope::validate` が不正 Finding を JSON シリアライズ前に拒否する。
    let bad_env = minimal_envelope(
        "verify",
        Verdict::Refuted,
        1,
        vec![mk_finding(
            FindingKind::Violation,
            "invariant_violated",
            WireJson::obj([(
                "detail",
                WireJson::Str("missing invariant/bindings".to_owned()),
            )]),
        )],
    );
    assert!(bad_env.validate(true).is_err());

    // `explain` コマンド封筒と `explain_*` 4 コードは `validate` を通過する。
    let explain_env = minimal_envelope(
        "explain",
        Verdict::Established,
        0,
        vec![
            mk_finding(
                FindingKind::Realization,
                "explain_observed_facts",
                WireJson::obj([
                    ("handle", WireJson::Str("h_ver_0123456789ab".to_owned())),
                    ("command", WireJson::Str("verify".to_owned())),
                    ("stored_verdict", WireJson::Str("established".to_owned())),
                    ("ir_digest", WireJson::Str("sha256:abc".to_owned())),
                    ("ir_sync", WireJson::Str("matched".to_owned())),
                    ("fact_count", WireJson::Nat(0)),
                    ("total_fact_count", WireJson::Nat(0)),
                    ("truncated", WireJson::Bool(false)),
                    ("omitted_count", WireJson::Nat(0)),
                    ("missing_fact_count", WireJson::Nat(0)),
                    ("facts_scope", WireJson::Str("snapshot_wide".to_owned())),
                    ("facts", WireJson::Arr(Vec::new())),
                ]),
            ),
            mk_finding(
                FindingKind::Realization,
                "explain_applicability",
                WireJson::obj([
                    ("applicability_satisfied", WireJson::Bool(true)),
                    (
                        "scope_kind",
                        WireJson::Str("exact_algebraic_model".to_owned()),
                    ),
                    ("source_freshness", WireJson::Str("fresh".to_owned())),
                    ("bounded", WireJson::Bool(false)),
                    ("vacuously_true_empty_fiber", WireJson::Bool(false)),
                    ("checks", WireJson::Arr(Vec::new())),
                ]),
            ),
            mk_finding(
                FindingKind::Realization,
                "explain_backend_and_evidence",
                WireJson::obj([
                    (
                        "backends_used",
                        WireJson::Arr(vec![WireJson::Str("direct_eval".to_owned())]),
                    ),
                    ("backend_reasons", WireJson::Arr(Vec::new())),
                    ("certificate_keys", WireJson::Arr(Vec::new())),
                    (
                        "certificate_summaries",
                        WireJson::Obj(archsig_ir::WireJsonObject::new()),
                    ),
                    ("caveat", WireJson::Str(String::new())),
                ]),
            ),
            mk_finding(
                FindingKind::Realization,
                "explain_reevaluation",
                WireJson::obj([
                    ("reevaluation_verified", WireJson::Bool(true)),
                    ("reevaluation", WireJson::Null),
                    ("stored_verdict", WireJson::Str("established".to_owned())),
                    ("candidate_count", WireJson::Nat(0)),
                    ("findings_count", WireJson::Nat(0)),
                    ("missing_slots_count", WireJson::Nat(0)),
                ]),
            ),
        ],
    );
    assert!(explain_env.validate(false).is_ok());

    for code in [
        "migrate_protocol_refuted",
        "protocol_direct_switch_rejected",
    ] {
        let f = mk_finding(
            FindingKind::Obstruction,
            code,
            WireJson::obj([("detail", WireJson::Str("protocol violation".to_owned()))]),
        );
        validate_finding_detail(&f).unwrap_or_else(|e| panic!("failed for {code}: {e}"));
        let f_empty = mk_finding(
            FindingKind::Obstruction,
            code,
            WireJson::Obj(archsig_ir::WireJsonObject::new()),
        );
        assert!(validate_finding_detail(&f_empty).is_err());
    }

    let lim1_f = mk_finding(
        FindingKind::Obstruction,
        "tower_lim1_obstruction",
        WireJson::obj([
            ("kind", WireJson::Str("tower_lim1_obstruction".to_owned())),
            ("math_clause", WireJson::Str("aat:ch13:prop13.7".to_owned())),
            ("period", WireJson::Nat(2)),
            ("finite_stages_solvable", WireJson::Bool(true)),
            ("mittag_leffler_holds", WireJson::Bool(false)),
            ("prime", WireJson::Nat(2)),
            ("cech_torsion_order", WireJson::Nat(3)),
            ("residue_class", WireJson::Str("-1/3".to_owned())),
            ("verified", WireJson::Bool(true)),
        ]),
    );
    validate_finding_detail(&lim1_f).unwrap();
    let lim1_bad = mk_finding(
        FindingKind::Obstruction,
        "tower_lim1_obstruction",
        WireJson::Obj(archsig_ir::WireJsonObject::new()),
    );
    assert!(validate_finding_detail(&lim1_bad).is_err());

    let issue6932_cases = [
        (
            "guarded_op_domain_conflict",
            WireJson::obj([
                ("lhs_state", WireJson::Str("s0".to_owned())),
                ("rhs_state", WireJson::Str("s1".to_owned())),
                ("reason", WireJson::Str("guard_domain_mismatch".to_owned())),
                (
                    "word",
                    WireJson::Arr(vec![WireJson::Str("bump".to_owned())]),
                ),
                ("lhs_defined", WireJson::Bool(true)),
                ("rhs_defined", WireJson::Bool(false)),
                ("verified", WireJson::Bool(true)),
            ]),
        ),
        (
            "normalization_section_missing",
            WireJson::obj([
                ("class_index", WireJson::Nat(0)),
                (
                    "candidate_states",
                    WireJson::Arr(vec![
                        WireJson::Str("a".to_owned()),
                        WireJson::Str("b".to_owned()),
                    ]),
                ),
                ("op_name", WireJson::Str("toggle".to_owned())),
                ("detail", WireJson::Str("no fixed point".to_owned())),
                ("verified", WireJson::Bool(true)),
            ]),
        ),
        (
            "normalization_info_loss",
            WireJson::obj([
                ("fiber_class_index", WireJson::Nat(0)),
                ("fixed_rep", WireJson::Str("canonical".to_owned())),
                ("kernel_size", WireJson::Nat(2)),
                ("detail", WireJson::Str("non-trivial K_Y".to_owned())),
                ("verified", WireJson::Bool(true)),
            ]),
        ),
        (
            "symmetry_lift_h2_obstruction",
            WireJson::obj([
                ("kind", WireJson::Str("h2_cocycle_obstruction".to_owned())),
                (
                    "failing_pair",
                    WireJson::Arr(vec![WireJson::Str("g".to_owned())]),
                ),
                (
                    "failing_word",
                    WireJson::Arr(vec![WireJson::Str("g".to_owned())]),
                ),
                ("vertical_group_order", WireJson::Nat(2)),
                ("vertical_group_abelian", WireJson::Bool(true)),
                ("detail", WireJson::Str("unsplit extension".to_owned())),
                ("verified", WireJson::Bool(true)),
            ]),
        ),
        (
            "modular_domain_expansion_leak",
            WireJson::obj([
                ("kind", WireJson::Str("intersection_growth".to_owned())),
                ("target_domain", WireJson::Str("Fp(2)".to_owned())),
                ("intersection_growth_dim", WireJson::Nat(1)),
                ("tor1_coker_dim", WireJson::Nat(1)),
                (
                    "leaked_witness_vectors",
                    WireJson::Arr(vec![WireJson::Str("[1, 0]".to_owned())]),
                ),
                ("value_map_descends", WireJson::Bool(true)),
                ("verified", WireJson::Bool(true)),
            ]),
        ),
        (
            "derived_intersection_tor1_nonzero",
            WireJson::obj([
                ("math_clause", WireJson::Str("aat:ch12:thm12.9".to_owned())),
                ("vars", WireJson::Arr(vec![WireJson::Str("t".to_owned())])),
                ("common_solution_exists", WireJson::Bool(true)),
                ("intersection_gb_len", WireJson::Nat(1)),
                ("product_gb_len", WireJson::Nat(1)),
                (
                    "witness_polys",
                    WireJson::Arr(vec![WireJson::Str("t".to_owned())]),
                ),
                ("verified", WireJson::Bool(true)),
            ]),
        ),
        (
            "spectral_mode_mismatch",
            WireJson::obj([
                ("math_clause", WireJson::Str("aat:ch16:thm16.32".to_owned())),
                ("coarse_char_poly", WireJson::Str("z - 1".to_owned())),
                ("fine_char_poly", WireJson::Str("z - 2".to_owned())),
                ("coarse_sqfree", WireJson::Str("z - 1".to_owned())),
                ("fine_sqfree", WireJson::Str("z - 2".to_owned())),
                ("spectra_matched", WireJson::Bool(false)),
                ("sqfree_matched", WireJson::Bool(false)),
                ("verified", WireJson::Bool(true)),
            ]),
        ),
        (
            "spectral_monodromy_obstruction",
            WireJson::obj([
                ("math_clause", WireJson::Str("aat:appd:propD.9".to_owned())),
                ("param_var", WireJson::Str("t".to_owned())),
                ("total_degree_z", WireJson::Nat(2)),
                ("separable_degree_z", WireJson::Nat(2)),
                ("discriminant", WireJson::Str("4*t".to_owned())),
                ("global_section_count", WireJson::Nat(0)),
                ("global_mode_selectable", WireJson::Bool(false)),
                ("all_roots_split", WireJson::Bool(false)),
                ("verified", WireJson::Bool(true)),
            ]),
        ),
    ];
    for (code, ok_detail) in issue6932_cases {
        let ok_f = mk_finding(FindingKind::Obstruction, code, ok_detail);
        validate_finding_detail(&ok_f).unwrap_or_else(|e| panic!("failed for {code}: {e}"));
        let bad_f = mk_finding(
            FindingKind::Obstruction,
            code,
            WireJson::Obj(archsig_ir::WireJsonObject::new()),
        );
        assert!(validate_finding_detail(&bad_f).is_err());
    }
}
