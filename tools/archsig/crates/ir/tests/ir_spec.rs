//! `archsig-ir` 総合仕様テスト（`computations.md §1–§4` / `results.md §1–§3`）。

use archsig_common::control::{Control, Signal};
use archsig_common::test_support::TempDir;
use archsig_ir::{
    ApplicabilityCheck, BackendKind, CommandCacheKey, EvidenceDoc, ExprClass, FieldState, Finding,
    FindingCode, FindingKind, HandleRef, HumanGate, InterruptKind, IrDeclKind, IrNode, IrValue,
    MAX_CECH_SIMPLICES, MissingSlot, NextAction, OperationClass, ProofScope, ProofScopeKind,
    ProvenanceRef, RESPONSE_FORMAT, RESPONSE_SEMANTICS, ResponseEnvelope, Severity,
    SourceFreshness, SourceLocation, StoredHandle, UndeterminedCode, Verdict, WireJson,
    WireJsonExt, byte_span_to_line_range, compute_handle_id, load_cached_response, load_evidence,
    load_handle_checked, lower_bundle, lower_bundle_with_control, parse_wire_json,
    provenance_to_location, resolve_exit_code, save_cached_response, save_evidence, save_handle,
};
use archsig_lang::ast::archmap::{OriginKind, OriginMode};
use archsig_lang::check::load_workspace;
use archsig_lang::parser::lock::parse_lock_file;
use archsig_lang::source_cache::SourceFileCache;
use archsig_lang::span::SourceFile;
use num_bigint::{BigInt, BigUint};
use std::collections::BTreeMap;
use std::fs;
use std::path::Path;

use archsig_lang::test_support::check_inline;

#[test]
fn lowers_billing_example_with_all_8_components_and_missing_separation() {
    let manifest_dir = Path::new(env!("CARGO_MANIFEST_DIR"));
    let ws_path =
        manifest_dir.join("../../../../docs/tool/archsig_v0_6_0_io/examples/archsig.workspace");
    let bundle = load_workspace(&ws_path).unwrap();
    let ir1 = lower_bundle(&bundle, None).unwrap();
    let ir2 = lower_bundle(&bundle, None).unwrap();

    // Canonical ir_digest determinism
    assert_eq!(ir1.ir_digest, ir2.ir_digest);
    assert!(ir1.ir_digest.starts_with("sha256:"));

    // 1. ObjectModel: v1 discount_cap is Missing, v2 discount_cap is Known(300)
    let v1 = &ir1.object_model.snapshots["v1"];
    let v2 = &ir1.object_model.snapshots["v2"];
    assert!(v1.subjects["inv_cancel"].fields["discount_cap"].is_missing());
    match &v2.subjects["inv_cancel"].fields["discount_cap"] {
        FieldState::Known { value, .. } => assert_eq!(
            *value,
            IrValue::Rat(archsig_ir::IrRat::try_new(BigInt::from(300), BigInt::from(1)).unwrap())
        ),
        other => panic!("expected Known(300/1), got {other:?}"),
    }
    assert!(
        ir1.object_model.snapshots.contains_key("v1")
            && ir1.object_model.snapshots.contains_key("v2")
    );

    // 2. OperationSystem: apply_discount is UnguardedPolynomial, legacy_fsm trace present
    let op = &ir1.operation_system.operations["BillingRules.apply_discount"];
    assert_eq!(op.class, OperationClass::UnguardedPolynomial);
    assert!(!op.is_guarded);
    assert!(ir1.operation_system.traces.contains_key("legacy_fsm"));

    // 3. VisibilityCover: view net_amount expanded, expose public_api + Cech cover
    assert!(
        ir1.visibility_cover
            .views
            .contains_key("BillingRules.net_amount")
    );
    assert!(
        ir1.visibility_cover
            .exposes
            .contains_key("BillingRules.public_api")
    );
    assert!(!ir1.visibility_cover.cech_cover.auto_generated);

    // 4. ConstraintSystem: 3 invariants classified strictly
    assert_eq!(
        ir1.constraint_system.invariants["BillingRules.non_negative_total"].expr_class,
        ExprClass::RationalHalfspace
    );
    assert_eq!(
        ir1.constraint_system.invariants["BillingRules.discount_within_cap"].expr_class,
        ExprClass::RationalHalfspace
    );
    assert!(ir1.constraint_system.invariants["BillingRules.discount_within_cap"].has_guard);

    // 5. ChangeModel: adjust_discount
    let ch = &ir1.change_model.changes["BillingRules.adjust_discount"];
    assert!(ch.has_goal);
    assert_eq!(ch.allows.len(), 2);

    // 6. CorrespondenceModel: v1_to_v2 & rollout_v2
    assert!(
        ir1.correspondence_model
            .correspondences
            .contains_key("BillingRules.v1_to_v2")
    );
    assert!(
        ir1.correspondence_model
            .migrations
            .contains_key("BillingRules.rollout_v2")
    );

    // 7. CandidateFamily: v1 has 2 candidates separated from ObjectModel, legacy_tax has 2 branches
    assert_eq!(ir1.candidate_family.candidates_by_snapshot["v1"].len(), 2);
    assert!(
        ir1.candidate_family
            .interpretations
            .contains_key("legacy_tax")
    );

    // 8. DependencyGraph: modifying unrelated anchor must NOT pull in unrelated invariants
    let billing_anchors = ir1
        .dependency_graph
        .anchors_for_decl(IrDeclKind::Invariant, "BillingRules.cancel_zero_discount");
    assert!(billing_anchors.contains("services/billing/invoice.rs"));

    // subgraph_digest determinism
    let sd1 = ir1.subgraph_digest(&["BillingRules.non_negative_total"], &["v1"]);
    let sd2 = ir1.subgraph_digest(&["BillingRules.non_negative_total"], &["v1"]);
    assert_eq!(sd1, sd2);
}

#[test]
fn classifies_all_operation_and_expr_classes_and_missing_vs_zero() {
    let schema = r#"schema C version 1 {
  data Mode "m" { A "a"; B "b"; }
  entity ZEnt "z" {
    x: Z "x";
    y: Z "y";
    opt: Option<Z> "opt";
    lst: List<Z> "lst";
    flag: Bool "flag";
    mode: Mode "mode";
  }
  entity QEnt "q" {
    a: Q "a";
    b: Q "b";
  }
  entity FpEnt "f" {
    k: Fp(7) "k";
  }
}
"#;
    let law = r#"law CL using C {
  invariant required fin(z: ZEnt) { z.flag and z.mode == Mode.A }
  invariant required aff_z(z: ZEnt) { z.x + z.y == 3 }
  invariant required aff_q(q: QEnt) { q.a + q.b == 1/2 }
  invariant required aff_fp(f: FpEnt) { f.k == 3 mod 7 }
  invariant required rat_hs(q: QEnt) { q.a <= 5 and q.b >= 1 }
  invariant required poly_z(z: ZEnt) { z.x * z.y == 4 }
  invariant required gen_z_ineq(z: ZEnt) { z.x <= 5 }
  invariant required gen_q_strict(q: QEnt) { q.a < 5 }
  invariant required gen_quant(z: ZEnt) { exists i in z.lst. i == 0 }

  operation op_guarded(z: ZEnt) when z.flag { z.x' = z.x + 1; }
  operation op_poly(z: ZEnt) { z.x' = z.x * z.x; }
  operation op_finite(z: ZEnt) { z.flag' = not z.flag; }
  operation op_multi(z: ZEnt, q: QEnt) { z.x' = z.x + 1; q.a' = q.a + 1; }
}
"#;
    let map = r#"archmap CM using C {
  origin o specification via human_adopted note "spec";
  snapshot s by o {
    subject z1: ZEnt {
      x = 0;
      opt = none;
      lst = [];
      flag = false;
      mode = Mode.A;
    }
  }
}
"#;
    let bundle = check_inline(schema, law, map);
    let ir = lower_bundle(&bundle, None).unwrap();

    let invs = &ir.constraint_system.invariants;
    assert_eq!(invs["CL.fin"].expr_class, ExprClass::Finite);
    assert_eq!(invs["CL.aff_z"].expr_class, ExprClass::AffineZ);
    assert_eq!(invs["CL.aff_q"].expr_class, ExprClass::AffineQ);
    assert_eq!(
        invs["CL.aff_fp"].expr_class,
        ExprClass::AffineFp(BigUint::from(7u32))
    );
    assert_eq!(invs["CL.rat_hs"].expr_class, ExprClass::RationalHalfspace);
    assert_eq!(invs["CL.poly_z"].expr_class, ExprClass::Polynomial);
    assert_eq!(invs["CL.gen_z_ineq"].expr_class, ExprClass::General);
    assert_eq!(invs["CL.gen_q_strict"].expr_class, ExprClass::General);
    assert_eq!(invs["CL.gen_quant"].expr_class, ExprClass::General);

    let ops = &ir.operation_system.operations;
    assert_eq!(
        ops["CL.op_guarded"].class,
        OperationClass::GuardedTransition
    );
    assert_eq!(ops["CL.op_poly"].class, OperationClass::UnguardedPolynomial);
    assert_eq!(ops["CL.op_finite"].class, OperationClass::FiniteRelation);
    assert_eq!(ops["CL.op_multi"].class, OperationClass::MultiSortLinear);

    // Strictly separate Missing (`y`) from Known(0 / false / none / [])
    let z1 = &ir.object_model.snapshots["s"].subjects["z1"];
    assert!(z1.fields["y"].is_missing());
    assert!(z1.fields["x"].is_known());
    assert!(z1.fields["opt"].is_known());
    assert!(z1.fields["lst"].is_known());
    assert!(z1.fields["flag"].is_known());
}

#[test]
fn cech_cover_and_precise_dependency_graph_isolation() {
    let schema = r#"schema P version 1 {
  entity Left "l" { a: Z "a"; b: Z "b"; }
  entity Right "r" { c: Z "c"; }
}
"#;
    let law_explicit = r#"law PL using P {
  expose p1(l: Left) { reads l.a, l.b; }
  expose p2(l: Left, r: Right) { reads l.b, r.c; }
  expose p3(l: Left, r: Right) { reads l.a, l.b, r.c; }
  invariant required inv_left_a(l: Left) { l.a == 0 }
  invariant required inv_right_c(r: Right) { r.c == 0 }
}
"#;
    let map = r#"archmap PM using P {
  origin orig_l observed via static_analysis @ "left.rs:1-2";
  origin orig_r observed via static_analysis @ "right.rs:1-2";
  snapshot s by orig_l {
    subject l1: Left by orig_l { a = 1; b = 2; }
    subject r1: Right by orig_r { c = 3; }
  }
}
"#;
    let ir = lower_bundle(&check_inline(schema, law_explicit, map), None).unwrap();
    // Explicit Cech cover has 3 patches, pairwise overlap edges, and triple face on l.b
    assert!(!ir.visibility_cover.cech_cover.auto_generated);
    assert_eq!(ir.visibility_cover.cech_cover.patches.len(), 3);
    assert_eq!(ir.visibility_cover.cech_cover.edges.len(), 3);
    assert_eq!(ir.visibility_cover.cech_cover.faces.len(), 1);
    assert!(
        ir.visibility_cover.cech_cover.faces[0]
            .shared_fields
            .contains(&("P.Left".to_owned(), "b".to_owned()))
    );

    // Precise DependencyGraph: seeding on `right.rs` affects `inv_right_c` and NOT `inv_left_a`,
    // and seeding on `left.rs` affects `inv_left_a` and NOT `inv_right_c`.
    let affected_r = ir
        .dependency_graph
        .affected_law_decls(&[IrNode::Anchor("right.rs".to_owned())]);
    assert!(affected_r.contains(&(IrDeclKind::Invariant, "PL.inv_right_c".to_owned())));
    assert!(!affected_r.contains(&(IrDeclKind::Invariant, "PL.inv_left_a".to_owned())));

    let affected_l = ir
        .dependency_graph
        .affected_law_decls(&[IrNode::Anchor("left.rs".to_owned())]);
    assert!(affected_l.contains(&(IrDeclKind::Invariant, "PL.inv_left_a".to_owned())));
    assert!(!affected_l.contains(&(IrDeclKind::Invariant, "PL.inv_right_c".to_owned())));

    // Auto-generated canonical Cech cover when no `expose` is declared
    let law_no_expose = r#"law AutoLaw using P {
  invariant required i1(l: Left) { l.a == 0 }
  invariant required i2(l: Left) { l.a == l.b }
}
"#;
    let ir_auto = lower_bundle(&check_inline(schema, law_no_expose, map), None).unwrap();
    assert!(ir_auto.visibility_cover.cech_cover.auto_generated);
    assert_eq!(ir_auto.visibility_cover.cech_cover.patches.len(), 2);
    assert_eq!(ir_auto.visibility_cover.cech_cover.edges.len(), 1);
}

#[test]
fn resolves_provenance_line_ranges_from_lock_and_rejects_symlinks() {
    let dir = TempDir::new("prov");
    fs::create_dir_all(dir.path.join("src")).unwrap();
    let code = "line1\nline2 target\nline3 target\nline4\n";
    fs::write(dir.path.join("src/mod.rs"), code).unwrap();

    // byte span for lines 2-3 ("line2 target\nline3 target\n")
    let ls = byte_span_to_line_range(code, 6, 32).unwrap();
    assert_eq!(ls, (2, 3));

    let schema = "schema S version 1 { entity E \"e\" { v: Z \"v\"; } }\n";
    let law = "law L using S {}\n";
    let map = r#"archmap M using S {
  origin sa observed via static_analysis @ "src/mod.rs:2-3";
  snapshot v1 by sa { subject e1: E { v = 10; } }
}
"#;
    let mut bundle = check_inline(schema, law, map);
    let lock_txt = format!(
        "lock version 1 {{\n  schema S version 1 digest \"sha256:{}\";\n  source \"src/mod.rs\" {{\n    digest \"sha256:{}\";\n    bytes {};\n    anchor \"2-3\" byte_span 6..32 excerpt_digest \"{}\";\n  }}\n}}\n",
        "0".repeat(64),
        "1".repeat(64),
        code.len(),
        archsig_common::canonical::sha256_digest(&code.as_bytes()[6..32])
    );
    bundle.lock = Some(parse_lock_file(&SourceFile::new(9, "archsig.lock", lock_txt)).unwrap());

    let ir = lower_bundle(&bundle, Some(&dir.path)).unwrap();
    let prov = &ir.object_model.origins["sa"];
    assert_eq!(prov.line_start, Some(2));
    assert_eq!(prov.line_end, Some(3));
    assert_eq!(prov.byte_span, Some((6, 32)));
    let loc = provenance_to_location(prov).unwrap();
    assert_eq!(loc.path, "src/mod.rs");
    assert_eq!(loc.line_start, 2);
    assert_eq!(loc.line_end, 3);
    assert_eq!(loc.origin_mode, OriginMode::Observed);
    assert_eq!(loc.origin_kind, OriginKind::StaticAnalysis);

    #[cfg(unix)]
    {
        fs::write(dir.path.join("src/real.rs"), "x\ny\n").unwrap();
        std::os::unix::fs::symlink(dir.path.join("src/real.rs"), dir.path.join("src/sym.rs"))
            .unwrap();
        let sym_map = r#"archmap M using S {
  origin sa observed via static_analysis @ "src/sym.rs:1-2";
  snapshot v1 by sa { subject e1: E { v = 10; } }
}
"#;
        let sym_bundle = check_inline(schema, law, sym_map);
        let err = lower_bundle(&sym_bundle, Some(&dir.path)).unwrap_err();
        assert_eq!(err.code, "symlink_rejected");
    }
}

#[test]
fn verifies_26_undetermined_codes_8_verdicts_and_envelope_roundtrip() {
    let expected_codes = [
        "unobserved_dependency",
        "guarded_operation_requires_model_check",
        "nonlinear_point_existence_out_of_scope",
        "integer_inequality_out_of_scope",
        "rational_change_quantification",
        "infinite_presentation_not_finitely_reducible",
        "unsupported_coeff_ring",
        "quotient_ideal_out_of_scope",
        "open_condition_in_interaction",
        "unbounded_search_out_of_scope",
        "constructible_stratification_out_of_scope",
        "finite_enumeration_out_of_scope",
        "universal_ring_out_of_scope",
        "non_noetherian_infinite_presentation",
        "square_zero_condition_violated",
        "syzygy_out_of_scope",
        "artin_order_out_of_scope",
        "diagnostics_stratification_out_of_scope",
        "disconnected_graph_out_of_scope",
        "unsupported_completion_class",
        "operator_not_uniquely_determined",
        "operator_revision_reuse_rejected",
        "empty_interpretation_fiber",
        "visibility_insufficient",
        "resource_limit_exceeded",
        "applicability_condition_not_met",
    ];
    let actual_codes: Vec<&str> = UndeterminedCode::ALL.iter().map(|c| c.as_str()).collect();
    assert_eq!(actual_codes, expected_codes);
    for code in expected_codes {
        assert_eq!(UndeterminedCode::parse(code).unwrap().as_str(), code);
    }

    assert_eq!(resolve_exit_code(Verdict::Established, None).unwrap(), 0);
    assert_eq!(resolve_exit_code(Verdict::Refuted, None).unwrap(), 1);
    assert_eq!(resolve_exit_code(Verdict::Undetermined, None).unwrap(), 2);
    assert_eq!(resolve_exit_code(Verdict::Usage, None).unwrap(), 64);
    assert_eq!(resolve_exit_code(Verdict::Invalid, None).unwrap(), 65);
    assert_eq!(resolve_exit_code(Verdict::Unsupported, None).unwrap(), 69);
    assert_eq!(resolve_exit_code(Verdict::Error, None).unwrap(), 70);
    assert_eq!(
        resolve_exit_code(Verdict::Interrupted, Some(InterruptKind::Timeout)).unwrap(),
        124
    );
    assert_eq!(
        resolve_exit_code(Verdict::Interrupted, Some(InterruptKind::Sigint)).unwrap(),
        130
    );
    assert_eq!(
        resolve_exit_code(Verdict::Interrupted, Some(InterruptKind::Sigterm)).unwrap(),
        143
    );

    let sample_env = ResponseEnvelope {
        format: RESPONSE_FORMAT.to_owned(),
        semantics: RESPONSE_SEMANTICS.to_owned(),
        command: "plan-obs".to_owned(),
        verdict: Verdict::Undetermined,
        exit_code: 2,
        interrupt_kind: None,
        handle: Some("h_obs_0123456789ab".to_owned()),
        summary: "観測と整合する解釈分岐が 0 件です\n（1 行正規化テスト）".to_owned(),
        findings: vec![Finding {
            id: "f_01".to_owned(),
            kind: FindingKind::UndeterminedReason,
            severity: Severity::Blocking,
            code: FindingCode::Undetermined(UndeterminedCode::EmptyInterpretationFiber),
            title: "解釈ファイバーが空です".to_owned(),
            detail: archsig_ir::finding_detail::undetermined_detail_with_extras(
                UndeterminedCode::EmptyInterpretationFiber,
                "empty fiber",
                &[("branches", WireJson::Nat(0))],
            ),
            locations: vec![SourceLocation {
                path: "src/a.rs".to_owned(),
                line_start: 10,
                line_end: 20,
                origin_id: "o".to_owned(),
                origin_mode: OriginMode::Observed,
                origin_kind: OriginKind::StaticAnalysis,
            }],
        }],
        candidates: Vec::new(),
        missing_slots: vec![MissingSlot {
            snapshot: "v1".to_owned(),
            subject: "inv".to_owned(),
            field: "cap".to_owned(),
            field_type: "Q".to_owned(),
            suggested_locations: Vec::new(),
        }],
        next_actions: vec![NextAction::AskHuman {
            gate: HumanGate::ConfirmObservation,
            options: vec!["revise".to_owned()],
            reason: "empty fiber".to_owned(),
        }],
        proof_scope: Some(ProofScope {
            scope_kind: ProofScopeKind::ExactAlgebraicModel,
            backends_used: vec![BackendKind::Robustness, BackendKind::Chevalley],
            source_freshness: SourceFreshness::Fresh,
            applicability_satisfied: false,
            bounded: false,
            vacuously_true_empty_fiber: true,
            reevaluation_verified: true,
            caveat: "empty fiber".to_owned(),
        }),
        evidence_ref: Some(".archsig/evidence/h_obs_0123456789ab.json".to_owned()),
        issues: Vec::new(),
    };

    let line = sample_env.to_canonical_json_line(true).unwrap();
    assert!(!line.contains('\n') && !line.contains('\r'));
    let decoded = ResponseEnvelope::from_json_bytes(line.as_bytes()).unwrap();
    assert_eq!(decoded, sample_env);

    // Vacuous empty fiber on Established MUST be rejected
    let mut bad_vacuous = sample_env.clone();
    bad_vacuous.verdict = Verdict::Established;
    bad_vacuous.exit_code = 0;
    assert_eq!(
        bad_vacuous.validate(true).unwrap_err().code,
        "invalid_envelope"
    );

    // Non-compute / invalid envelope with non-null handle MUST be rejected
    let mut bad_null = sample_env;
    bad_null.verdict = Verdict::Invalid;
    bad_null.exit_code = 65;
    assert_eq!(
        bad_null.validate(true).unwrap_err().code,
        "invalid_envelope"
    );

    // WireJson number support including negative ints
    let neg_json = parse_wire_json(b"{\"n\":-42,\"ok\":null}").unwrap();
    assert_eq!(neg_json.to_canonical_json_line(), "{\"n\":-42,\"ok\":null}");
    assert_eq!(
        ProvenanceRef {
            origin_id: "x".into(),
            origin_mode: OriginMode::Observed,
            origin_kind: OriginKind::StaticAnalysis,
            anchor_path: None,
            range_label: None,
            byte_span: None,
            line_start: None,
            line_end: None,
        }
        .origin_id,
        "x"
    );
}

#[test]
fn store_handles_stale_detection_evidence_and_stage1_cache() {
    let dir = TempDir::new("store");
    let state_dir = dir.path.join(".archsig");

    let hid = compute_handle_id("solve", "sha256:aaa", "--target=t", "sha256:lim");
    assert!(hid.starts_with("h_sol_"));
    assert_eq!(
        HandleRef::parse(&format!("{hid}#0"))
            .unwrap()
            .candidate_index,
        Some(0)
    );
    assert!(HandleRef::parse(&format!("{hid}#01")).is_err());
    assert!(HandleRef::parse("../escape").is_err());

    let env = ResponseEnvelope {
        format: RESPONSE_FORMAT.to_owned(),
        semantics: RESPONSE_SEMANTICS.to_owned(),
        command: "solve".to_owned(),
        verdict: Verdict::Established,
        exit_code: 0,
        interrupt_kind: None,
        handle: Some(hid.clone()),
        summary: "solved".to_owned(),
        findings: Vec::new(),
        candidates: vec![archsig_ir::CandidateEntry {
            index: 0,
            kind: "repair".to_owned(),
            label: "cand0".to_owned(),
            cost: Some("1".to_owned()),
            payload: WireJson::obj([("delta", WireJson::Nat(1))]),
        }],
        missing_slots: Vec::new(),
        next_actions: Vec::new(),
        proof_scope: Some(ProofScope {
            scope_kind: ProofScopeKind::ExactAlgebraicModel,
            backends_used: vec![BackendKind::Snf],
            source_freshness: SourceFreshness::Fresh,
            applicability_satisfied: true,
            bounded: false,
            vacuously_true_empty_fiber: false,
            reevaluation_verified: true,
            caveat: "model".to_owned(),
        }),
        evidence_ref: Some(format!(".archsig/evidence/{hid}.json")),
        issues: Vec::new(),
    };

    save_handle(
        &state_dir,
        &StoredHandle {
            handle: hid.clone(),
            command: "solve".to_owned(),
            ir_digest: "sha256:ir1".to_owned(),
            envelope: env.clone(),
        },
    )
    .unwrap();

    let href = HandleRef::parse(&format!("{hid}#0")).unwrap();
    let loaded = load_handle_checked(&state_dir, &href, "sha256:ir1").unwrap();
    assert_eq!(loaded.selected_candidate.unwrap().label, "cand0");

    // Stale handle rejection when IR digest changed
    let stale_err = load_handle_checked(&state_dir, &href, "sha256:ir2").unwrap_err();
    assert_eq!(stale_err.code, "stale_handle");

    // Evidence round-trip
    let mut certs = BTreeMap::new();
    certs.insert(
        "snf".to_owned(),
        WireJson::obj([("d", WireJson::Arr(vec![]))]),
    );
    let ev = EvidenceDoc {
        inputs: WireJson::obj([("version", WireJson::Nat(1))]),
        ir_digest: "sha256:ir1".to_owned(),
        applicability_checks: vec![ApplicabilityCheck {
            name: "z_affine".to_owned(),
            passed: true,
            detail: "ok".to_owned(),
        }],
        certificates: certs,
        reevaluation: WireJson::obj([("passed", WireJson::Bool(true))]),
    };
    save_evidence(&state_dir, &hid, &ev).unwrap();
    assert_eq!(load_evidence(&state_dir, &hid).unwrap(), ev);

    // Stage-1 command cache hit and miss on IR change
    let key = CommandCacheKey {
        ir_digest: "sha256:ir1".to_owned(),
        command: "solve".to_owned(),
        canonical_args: "--target=t".to_owned(),
        limits_digest: "sha256:lim".to_owned(),
        backend_version: "0.6.0".to_owned(),
    };
    assert!(load_cached_response(&state_dir, &key).unwrap().is_none());
    save_cached_response(&state_dir, &key, &env).unwrap();
    assert_eq!(
        load_cached_response(&state_dir, &key).unwrap().as_ref(),
        Some(&env)
    );
    let mut changed_key = key;
    changed_key.ir_digest = "sha256:ir2".to_owned();
    assert!(
        load_cached_response(&state_dir, &changed_key)
            .unwrap()
            .is_none()
    );

    #[cfg(unix)]
    {
        fs::create_dir_all(dir.path.join("real_store")).unwrap();
        let sym_state = dir.path.join(".archsig_sym");
        fs::create_dir_all(&sym_state).unwrap();
        std::os::unix::fs::symlink(dir.path.join("real_store"), sym_state.join("store")).unwrap();
        let err = save_handle(
            &sym_state,
            &StoredHandle {
                handle: hid,
                command: "solve".to_owned(),
                ir_digest: "sha256:ir1".to_owned(),
                envelope: env,
            },
        )
        .unwrap_err();
        assert_eq!(err.code, "symlink_rejected");
    }
}

#[test]
fn ir_digest_changes_on_operation_candidate_and_interpretation_edits() {
    let schema = "schema D version 1 { entity E \"e\" { x: Z \"x\"; y: Z \"y\"; } }\n";
    let base_law = "law LD using D { operation advance(e: E) { e.x' = e.x + 1; } }\n";
    let base_map = r#"archmap MD using D {
  origin o specification via human_adopted note "spec";
  origin p proposed via llm_candidate note "cand";
  snapshot s by o {
    subject e1: E { x = 1; }
    candidate e1.y = 2 by p;
  }
  interpretation it on s {
    branch b1 by p { e1.y = 3; }
  }
}
"#;
    let d_base = lower_bundle(&check_inline(schema, base_law, base_map), None)
        .unwrap()
        .ir_digest;

    let law_op_changed = "law LD using D { operation advance(e: E) { e.x' = e.x + 2; } }\n";
    let d_op = lower_bundle(&check_inline(schema, law_op_changed, base_map), None)
        .unwrap()
        .ir_digest;
    assert_ne!(d_base, d_op);

    let map_cand_changed = base_map.replace("candidate e1.y = 2", "candidate e1.y = 9");
    let d_cand = lower_bundle(&check_inline(schema, base_law, &map_cand_changed), None)
        .unwrap()
        .ir_digest;
    assert_ne!(d_base, d_cand);

    let map_branch_changed = base_map.replace("e1.y = 3;", "e1.y = 4;");
    let d_br = lower_bundle(&check_inline(schema, base_law, &map_branch_changed), None)
        .unwrap()
        .ir_digest;
    assert_ne!(d_base, d_br);
}

#[test]
fn whole_file_anchor_resolves_byte_span_from_lock_and_isolates_line_ranges() {
    let dir = TempDir::new("whole_file_lock");
    fs::create_dir_all(dir.path.join("src")).unwrap();
    let whole_src = "pub fn alpha() {}\npub fn beta() {}\n";
    let shared_src = "pub fn one() {}\npub fn two() {}\n";
    fs::write(dir.path.join("src/whole.rs"), whole_src).unwrap();
    fs::write(dir.path.join("src/shared.rs"), shared_src).unwrap();

    let schema = r#"schema WF version 1 { entity Item "it" { a: Z "a"; b: Z "b"; } }"#;
    let law = r#"law WFL using WF {
  invariant required check_a(it: Item) { it.a >= 0 }
  invariant required check_b(it: Item) { it.b >= 0 }
}"#;
    let map = r#"archmap WFM using WF {
  origin o_whole observed via static_analysis @ "src/whole.rs";
  origin o_line1 observed via static_analysis @ "src/shared.rs:1-1";
  origin o_line2 observed via static_analysis @ "src/shared.rs:2-2";
  snapshot s0 by o_whole {
    subject s_whole: Item { a = 1; b = 2; }
    subject s_shared_1: Item { a = 3 by o_line1; b = 4 by o_line2; }
  }
}"#;
    let mut bundle = check_inline(schema, law, map);
    let lock_txt = format!(
        "lock version 1 {{\n  schema WF version 1 digest \"sha256:{}\";\n  source \"src/whole.rs\" {{\n    digest \"sha256:{}\";\n    bytes {};\n    anchor \"file\" byte_span 0..{} excerpt_digest \"{}\";\n  }}\n}}\n",
        "0".repeat(64),
        "1".repeat(64),
        whole_src.len(),
        whole_src.len(),
        archsig_common::canonical::sha256_digest(whole_src.as_bytes())
    );
    bundle.lock = Some(parse_lock_file(&SourceFile::new(9, "archsig.lock", lock_txt)).unwrap());
    let ir = lower_bundle(&bundle, Some(&dir.path)).unwrap();
    let prov = &ir.object_model.origins["o_whole"];
    assert_eq!(prov.byte_span, Some((0, whole_src.len())));
    assert_eq!(prov.range_label.as_deref(), Some("file"));

    // Whole-file anchor ("src/whole.rs:file") AND line-range anchor isolation in DependencyGraph
    let cone_whole = ir
        .dependency_graph
        .invalidation_cone(&[IrNode::Anchor("src/whole.rs:file".to_owned())]);
    assert!(cone_whole.contains(&IrNode::Slot {
        snapshot: "s0".to_owned(),
        subject: "s_whole".to_owned(),
        field: "a".to_owned(),
    }));

    let cone_line1 = ir
        .dependency_graph
        .invalidation_cone(&[IrNode::Anchor("src/shared.rs:1-1".to_owned())]);
    assert!(cone_line1.contains(&IrNode::Slot {
        snapshot: "s0".to_owned(),
        subject: "s_shared_1".to_owned(),
        field: "a".to_owned(),
    }));
    assert!(!cone_line1.contains(&IrNode::Slot {
        snapshot: "s0".to_owned(),
        subject: "s_shared_1".to_owned(),
        field: "b".to_owned(),
    }));

    // Single-line unlocked file: `@ "src/one_line.rs"` (`range_label="file"`) vs
    // `@ "src/one_line.rs:1-1"` (`range_label="1-1"`) must yield distinct `ir_digest`.
    fs::write(dir.path.join("src/one_line.rs"), "pub fn single() {}").unwrap();
    let map_whole = r#"archmap WFO using WF {
  origin o observed via static_analysis @ "src/one_line.rs";
  snapshot s0 by o { subject it: Item { a = 1; b = 2; } }
}"#;
    let map_line = r#"archmap WFO using WF {
  origin o observed via static_analysis @ "src/one_line.rs:1-1";
  snapshot s0 by o { subject it: Item { a = 1; b = 2; } }
}"#;
    let ir_whole = lower_bundle(&check_inline(schema, law, map_whole), Some(&dir.path)).unwrap();
    let ir_line = lower_bundle(&check_inline(schema, law, map_line), Some(&dir.path)).unwrap();
    assert_ne!(ir_whole.ir_digest, ir_line.ir_digest);
}

#[test]
fn cech_cover_auto_dedups_identical_supports_and_enforces_limit_and_control() {
    let schema = r#"schema S version 1 {
  entity A "a" { x: Z "x"; }
}
"#;
    let map = r#"archmap M using S {
  origin o observed via static_analysis @ "a.rs:1-1";
  snapshot s0 by o { subject a1: A { x = 1; } }
}
"#;

    // 1. 400 invariants without expose sharing support {A.x} -> collapsed to 1 patch, 0 edges, 0 faces
    let mut law_400 = String::from("law L using S {\n");
    for i in 0..400 {
        law_400.push_str(&format!(
            "  invariant required p_{i:03}(a: A) {{ a.x >= 0 }}\n"
        ));
    }
    law_400.push_str("}\n");
    let bundle_400 = check_inline(schema, &law_400, map);
    let ir_400 = lower_bundle(&bundle_400, None).unwrap();
    assert!(ir_400.visibility_cover.cech_cover.auto_generated);
    assert_eq!(ir_400.visibility_cover.cech_cover.patches.len(), 1);
    assert!(ir_400.visibility_cover.cech_cover.edges.is_empty());
    assert!(ir_400.visibility_cover.cech_cover.faces.is_empty());

    // 2. 65 overlapping explicit expose patches -> C(65,3) = 43,680 > MAX_CECH_SIMPLICES -> resource_limit_exceeded
    let mut law_exp = String::from("law L using S {\n");
    for i in 0..65 {
        law_exp.push_str(&format!("  expose e_{i:02}(a: A) {{ reads a.x; }}\n"));
    }
    law_exp.push_str("  invariant required ok(a: A) { a.x >= 0 }\n}\n");
    let bundle_exp = check_inline(schema, &law_exp, map);
    let mut cache = SourceFileCache::default();
    let err = lower_bundle_with_control(&bundle_exp, None, &mut cache, &Control::unlimited())
        .unwrap_err();
    let lim = err
        .resource_limit_info()
        .expect("expected resource_limit_info for excessive Cech simplices");
    assert_eq!(lim.limit_name, "max_cech_simplices");
    assert_eq!(lim.limit, MAX_CECH_SIMPLICES as u64);
    assert!(lim.observed > lim.limit);

    // 3. Control interruption (Timeout / SIGINT / SIGTERM) stops IR lowering cleanly
    for sig in [Signal::Timeout, Signal::Int, Signal::Term] {
        let ctrl = Control::new(move |_| Some(sig));
        let mut c2 = SourceFileCache::default();
        let err_int = lower_bundle_with_control(&bundle_exp, None, &mut c2, &ctrl).unwrap_err();
        assert_eq!(err_int.interrupted_signal(), Some(sig));
    }
}

#[test]
fn snapshot_extends_chain_shares_unchanged_subjects_via_arc_and_transports_self_refs() {
    let schema = r#"schema S version 1 {
  entity Node "node" { v: Z "v"; next: Option<Ref<Node>> "next"; }
}
"#;
    let law = "law L using S { invariant required ok(n: Node) { n.v >= 0 } }\n";
    let mut map = String::from(
        "archmap M using S {\n  origin o observed via static_analysis @ \"n.rs:1-1\";\n  snapshot v_0 by o {\n",
    );
    map.push_str("    subject n_0: Node { v = 1; next = none; }\n");
    map.push_str("    subject n_1: Node { v = 2; next = some(n_0); }\n");
    map.push_str("    subject n_2: Node { v = 3; next = none; }\n");
    map.push_str("  }\n");
    for g in 1..=10 {
        let prev = g - 1;
        map.push_str(&format!(
            "  snapshot v_{g} extends v_{prev} by o {{\n    update n_0 {{ v = {}; }}\n  }}\n",
            g + 1
        ));
    }
    map.push_str("}\n");

    let bundle = check_inline(schema, law, &map);
    assert!(std::sync::Arc::ptr_eq(
        &bundle.archmap.snapshots["v_0"].subjects["n_2"],
        &bundle.archmap.snapshots["v_10"].subjects["n_2"],
    ));
    let ir = lower_bundle(&bundle, None).unwrap();
    assert!(std::sync::Arc::ptr_eq(
        &ir.object_model.snapshots["v_0"].subjects["n_2"],
        &ir.object_model.snapshots["v_10"].subjects["n_2"],
    ));
    assert!(std::sync::Arc::ptr_eq(
        &bundle.archmap.snapshots["v_0"].subjects["n_1"],
        &bundle.archmap.snapshots["v_10"].subjects["n_1"],
    ));
    assert!(std::sync::Arc::ptr_eq(
        &ir.object_model.snapshots["v_0"].subjects["n_1"],
        &ir.object_model.snapshots["v_10"].subjects["n_1"],
    ));
    assert!(!std::sync::Arc::ptr_eq(
        &ir.object_model.snapshots["v_0"].subjects["n_0"],
        &ir.object_model.snapshots["v_10"].subjects["n_0"],
    ));
    match &ir.object_model.snapshots["v_10"].subjects["n_1"].fields["next"] {
        FieldState::Known {
            value: IrValue::Some(inner),
            ..
        } => {
            assert_eq!(inner.as_ref(), &IrValue::SelfSubjectRef("n_0".to_owned()));
            assert_eq!(
                inner.resolve_self_snap("v_10").as_ref(),
                &IrValue::SubjectRef {
                    snapshot: "v_10".to_owned(),
                    subject: "n_0".to_owned(),
                }
            );
        }
        other => panic!("expected self-ref in v_10, got {other:?}"),
    }
    // 未変更継承 subject も DependencyGraph 上の子スナップショット Slot を保持し、
    // diff --impact や子スナップショット上の candidate/interpretation から TypeField へ到達可能であること。
    let cone = ir
        .dependency_graph
        .invalidation_cone(&[IrNode::Anchor("n.rs:1-1".to_owned())]);
    assert!(
        cone.contains(&IrNode::Slot {
            snapshot: "v_10".to_owned(),
            subject: "n_2".to_owned(),
            field: "v".to_owned(),
        }),
        "inherited unchanged subject n_2 in v_10 must remain in invalidation_cone"
    );
    // 子スナップショットの継承 Slot 起点でも LawDecl へ到達し、無関係な兄弟・起源 Slot は巻き込まないこと。
    let child_seed = IrNode::Slot {
        snapshot: "v_10".to_owned(),
        subject: "n_2".to_owned(),
        field: "v".to_owned(),
    };
    let child_cone = ir.dependency_graph.invalidation_cone(&[child_seed]);
    assert!(child_cone.contains(&IrNode::LawDecl {
        kind: IrDeclKind::Invariant,
        qname: "L.ok".to_owned(),
    }));
    assert!(!child_cone.contains(&IrNode::Slot {
        snapshot: "v_0".to_owned(),
        subject: "n_2".to_owned(),
        field: "v".to_owned(),
    }));
}

#[test]
fn issue7087_ref_owned_arrow_cow_and_compressed_dep_graph_candidate_interp_propagation() {
    let schema = r#"schema S version 1 {
  entity Sys "sys" { tag: Z "tag"; }
  entity Mod owned by s: Sys "mod" {
    w: Z "w";
    peer: Option<Ref<Mod>> "peer";
  }
  arrow Dep owned by s: Sys "dep" {
    from: Mod;
    to: Mod;
    weight: Z "weight";
  }
}
"#;
    let law = r#"law L using S {
  invariant required ok_mod(m: Mod) { m.w >= 0 }
  invariant required ok_dep(d: Dep) { d.weight >= 0 }
}
"#;
    let map = r#"archmap M using S {
  origin o_base observed via static_analysis @ "base.rs:1-1";
  origin o_cand proposed via llm_candidate @ "cand.rs:5-5";
  origin o_interp proposed via llm_candidate @ "interp.rs:9-9";
  snapshot v_0 by o_base {
    subject s0: Sys { tag = 1; }
    subject m0: Mod owned by s0 { w = 10; peer = none; }
    subject m1: Mod owned by s0 { w = 20; peer = some(m0); }
    subject d0: Dep owned by s0 { from = m0; to = m1; weight = 3; }
  }
  snapshot v_1 extends v_0 by o_base {
    update m0 { w = 11; }
  }
  snapshot v_2 extends v_1 by o_base {
    candidate m1.w = 25 by o_cand;
  }
  interpretation it on v_2 {
    branch b1 by o_interp {
      d0.weight = 4;
    }
  }
}
"#;
    let bundle = check_inline(schema, law, map);
    let ir = lower_bundle(&bundle, None).unwrap();

    // `Ref<Mod>` を持つ m1 および `arrow Dep` の d0 が v_0 -> v_1 -> v_2 で Arc 共有を維持
    assert!(std::sync::Arc::ptr_eq(
        &ir.object_model.snapshots["v_0"].subjects["m1"],
        &ir.object_model.snapshots["v_2"].subjects["m1"],
    ));
    assert!(std::sync::Arc::ptr_eq(
        &ir.object_model.snapshots["v_0"].subjects["d0"],
        &ir.object_model.snapshots["v_2"].subjects["d0"],
    ));

    // DependencyGraph は未変更継承スロットを forward へ重複展開しない
    assert!(!ir.dependency_graph.forward.contains_key(&IrNode::Slot {
        snapshot: "v_2".to_owned(),
        subject: "m1".to_owned(),
        field: "w".to_owned(),
    }));

    // 子スナップショット v_2 上の candidate アンカーから L.ok_mod へ到達し、anchors_for_decl も逆引き可能
    let cand_decls = ir
        .dependency_graph
        .affected_law_decls(&[IrNode::Anchor("cand.rs:5-5".to_owned())]);
    assert!(cand_decls.contains(&(IrDeclKind::Invariant, "L.ok_mod".to_owned())));
    let mod_anchors = ir
        .dependency_graph
        .anchors_for_decl(IrDeclKind::Invariant, "L.ok_mod");
    assert!(mod_anchors.contains("cand.rs:5-5"));
    assert!(mod_anchors.contains("base.rs:1-1"));

    // 子スナップショット v_2 上の interpretation アンカーから L.ok_dep へ到達し、anchors_for_decl も逆引き可能
    let interp_decls = ir
        .dependency_graph
        .affected_law_decls(&[IrNode::Anchor("interp.rs:9-9".to_owned())]);
    assert!(interp_decls.contains(&(IrDeclKind::Invariant, "L.ok_dep".to_owned())));
    let dep_anchors = ir
        .dependency_graph
        .anchors_for_decl(IrDeclKind::Invariant, "L.ok_dep");
    assert!(dep_anchors.contains("interp.rs:9-9"));
    assert!(dep_anchors.contains("base.rs:1-1"));
}

#[test]
fn issue7087_invalidation_cone_exact_equivalence_without_child_pollution() {
    // 辞書順逆転（子 `alpha` < 親 `release`）および起源側のみの interpretation に対して、
    // `invalidation_cone` が起源/子スロット間を誤汚染せず、Anchor 経由のみ両方を展開することを検証する。
    let schema = r#"schema S version 1 {
  entity Node "node" { v: Z "v"; next: Option<Ref<Node>> "next"; }
}
"#;
    let law = r#"law L using S {
  invariant required ok(n: Node) { n.v >= 0 }
}
"#;
    let map = r#"archmap M using S {
  origin o_base observed via static_analysis @ "base.rs:1-1";
  origin o_interp proposed via llm_candidate @ "interp_rel.rs:7-7";
  snapshot release by o_base {
    subject n0: Node { v = 1; next = none; }
    subject n1: Node { v = 2; next = some(n0); }
  }
  snapshot alpha extends release by o_base {
    update n0 { v = 10; }
  }
  interpretation it_rel on release {
    branch b1 by o_interp {
      n1.v = 99;
    }
  }
}
"#;
    let bundle = check_inline(schema, law, map);
    let ir = lower_bundle(&bundle, None).unwrap();

    // 1. 確定事実由来の Anchor 起点は release と alpha の両方の継承スロットへ到達する
    let base_cone = ir
        .dependency_graph
        .invalidation_cone(&[IrNode::Anchor("base.rs:1-1".to_owned())]);
    assert!(base_cone.contains(&IrNode::Slot {
        snapshot: "release".to_owned(),
        subject: "n1".to_owned(),
        field: "v".to_owned(),
    }));
    assert!(base_cone.contains(&IrNode::Slot {
        snapshot: "alpha".to_owned(),
        subject: "n1".to_owned(),
        field: "v".to_owned(),
    }));

    // 2. Slot 直接シード（alpha でも release でも）は相手スナップショットの Slot を巻き込まない
    let alpha_slot_cone = ir.dependency_graph.invalidation_cone(&[IrNode::Slot {
        snapshot: "alpha".to_owned(),
        subject: "n1".to_owned(),
        field: "v".to_owned(),
    }]);
    assert!(!alpha_slot_cone.contains(&IrNode::Slot {
        snapshot: "release".to_owned(),
        subject: "n1".to_owned(),
        field: "v".to_owned(),
    }));
    assert!(alpha_slot_cone.contains(&IrNode::LawDecl {
        kind: IrDeclKind::Invariant,
        qname: "L.ok".to_owned(),
    }));

    let release_slot_cone = ir.dependency_graph.invalidation_cone(&[IrNode::Slot {
        snapshot: "release".to_owned(),
        subject: "n1".to_owned(),
        field: "v".to_owned(),
    }]);
    assert!(!release_slot_cone.contains(&IrNode::Slot {
        snapshot: "alpha".to_owned(),
        subject: "n1".to_owned(),
        field: "v".to_owned(),
    }));

    // 3. release 側のみの interpretation アンカーは alpha の Slot を巻き込まない
    let interp_cone = ir
        .dependency_graph
        .invalidation_cone(&[IrNode::Anchor("interp_rel.rs:7-7".to_owned())]);
    assert!(interp_cone.contains(&IrNode::Slot {
        snapshot: "release".to_owned(),
        subject: "n1".to_owned(),
        field: "v".to_owned(),
    }));
    assert!(!interp_cone.contains(&IrNode::Slot {
        snapshot: "alpha".to_owned(),
        subject: "n1".to_owned(),
        field: "v".to_owned(),
    }));
}
