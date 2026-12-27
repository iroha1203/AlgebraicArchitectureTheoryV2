//! `archsig-ir` の位置解決・オーバーレイ値・ハンドル整合・依存グラフ回帰テスト。

use archsig_common::fs::WriteLockGuard;
use archsig_common::test_support::TempDir;
use archsig_ir::BackendKind;
use archsig_ir::CandidateEntry;
use archsig_ir::CommandCacheKey;
use archsig_ir::ExprClass;
use archsig_ir::FieldState;
use archsig_ir::Finding;
use archsig_ir::FindingCode;
use archsig_ir::FindingKind;
use archsig_ir::HandleRef;
use archsig_ir::InterruptKind;
use archsig_ir::IrDeclKind;
use archsig_ir::IrNode;
use archsig_ir::IrValue;
use archsig_ir::ProofScope;
use archsig_ir::ProofScopeKind;
use archsig_ir::RESPONSE_FORMAT;
use archsig_ir::RESPONSE_SEMANTICS;
use archsig_ir::ResponseEnvelope;
use archsig_ir::Severity;
use archsig_ir::SourceFreshness;
use archsig_ir::StoredHandle;
use archsig_ir::UndeterminedCode;
use archsig_ir::Verdict;
use archsig_ir::WireJson;
use archsig_ir::byte_span_to_line_range;
use archsig_ir::error::fs_err_to_ir;
use archsig_ir::load_cached_response;
use archsig_ir::load_handle_checked;
use archsig_ir::lower_bundle;
use archsig_ir::overlay::decode_wire_ir_value;
use archsig_ir::overlay::encode_ir_value;
use archsig_ir::overlay::extract_handle_assignments;
use archsig_ir::provenance::resolve_provenance;
use archsig_ir::save_cached_response;
use archsig_ir::save_handle;
use archsig_ir::validate_handle_id;
use archsig_lang::ast::archmap::OriginKind;
use archsig_lang::ast::archmap::OriginMode;
use archsig_lang::ast::archmap::SourceAnchor;
use archsig_lang::check::archmap::CheckedOrigin;
use archsig_lang::check::check_bundle;
use archsig_lang::error::LangExitKind;
use archsig_lang::parser::archmap::parse_archmap_file;
use archsig_lang::parser::law::parse_law_file;
use archsig_lang::parser::lock::parse_lock_file;
use archsig_lang::parser::schema::parse_schema_file;
use archsig_lang::parser::workspace::parse_workspace_file;
use archsig_lang::span::SourceFile;
use archsig_lang::span::Span;
use archsig_lang::test_support::check_inline;
use std::collections::BTreeSet;
use std::fs;

// --- merged from ir_regressions ---

#[test]
fn regression_finding1_utf8_provenance_and_eof_line_clamp() {
    assert_eq!(byte_span_to_line_range("あ\n", 0, 3), Some((1, 1)));
    assert_eq!(byte_span_to_line_range("あ\n", 0, 2), None);
    let (ls, le) = byte_span_to_line_range("a\n", 2, 2).unwrap();
    assert!(ls <= le && le == 1);

    let dir = TempDir::new("utf8_prov");
    let src_text = "let 変数 = \"あいうえお\";\n";
    let src_path = dir.path.join("src_jp.rs");
    fs::write(&src_path, src_text).unwrap();
    let src_digest = archsig_common::canonical::sha256_digest(src_text.as_bytes());
    let span_end = src_text.len() - 1;
    let lock_text = format!(
        "lock version 1 {{\n  source \"src_jp.rs\" {{\n    digest \"{src_digest}\";\n    bytes {};\n    anchor \"1-1\" byte_span 0..{} excerpt_digest \"{src_digest}\";\n  }}\n}}\n",
        src_text.len(),
        span_end
    );
    let lf = SourceFile::new(0, "archsig.lock".to_owned(), lock_text);
    let lock = parse_lock_file(&lf).unwrap();
    let origin = CheckedOrigin {
        id: "o_jp".to_owned(),
        mode: OriginMode::Observed,
        kind: OriginKind::StaticAnalysis,
        anchor: Some(SourceAnchor {
            raw: "src_jp.rs:1-1".to_owned(),
            path: "src_jp.rs".to_owned(),
            line_start: Some(1),
            line_end: Some(1),
            span: Span::default(),
        }),
        note: None,
        span: Span::default(),
    };
    let pref = resolve_provenance(&origin, Some(&lock), Some(&dir.path)).unwrap();
    assert_eq!(pref.byte_span, Some((0, span_end)));
    assert_eq!(pref.line_start, Some(1));
    assert_eq!(pref.line_end, Some(1));
}

#[test]
fn regression_finding2_missing_vs_unit_value_separation() {
    let schema = r#"schema MV version 1 {
  entity E "e" {
    x: Z "x";
    u: Unit "u";
    opt: Option<Unit> "opt";
  }
}
"#;
    let law = "law ML using MV {}\n";
    let map_unit = r#"archmap MM using MV {
  origin o specification via human_adopted note "spec";
  origin p proposed via llm_candidate note "cand";
  snapshot s by o {
    subject e1: E { x = 1; opt = some(unit); }
    candidate e1.u = unit by p;
  }
  interpretation it on s {
    branch b1 by p { e1.u = unit; }
  }
}
"#;
    let map_missing = r#"archmap MM using MV {
  origin o specification via human_adopted note "spec";
  origin p proposed via llm_candidate note "cand";
  snapshot s by o {
    subject e1: E { x = 1; opt = some(missing); }
    candidate e1.u = missing by p;
  }
  interpretation it on s {
    branch b1 by p { e1.u = missing; }
  }
}
"#;
    let ir_u = lower_bundle(&check_inline(schema, law, map_unit), None).unwrap();
    let ir_m = lower_bundle(&check_inline(schema, law, map_missing), None).unwrap();

    assert_ne!(ir_u.ir_digest, ir_m.ir_digest);
    match &ir_m.object_model.snapshots["s"].subjects["e1"].fields["opt"] {
        FieldState::Missing { .. } => {}
        other => panic!("expected Missing when opt = some(missing), got {other:?}"),
    }
    match &ir_u.object_model.snapshots["s"].subjects["e1"].fields["opt"] {
        FieldState::Known { value, .. } => {
            assert_eq!(*value, IrValue::Some(Box::new(IrValue::Unit)));
        }
        other => panic!("expected Known(Some(Unit)), got {other:?}"),
    }
    assert_eq!(
        ir_m.candidate_family.candidates_by_snapshot["s"][0].value,
        None
    );
    assert_eq!(
        ir_u.candidate_family.candidates_by_snapshot["s"][0].value,
        Some(IrValue::Unit)
    );
}

#[test]
fn regression_finding3_ir_digest_covers_all_semantic_fields_without_span() {
    let schema = r#"schema FD version 1 {
  entity E "e" {
    a: Z "a";
    b: Z "b";
  }
}
"#;
    let base_law = r#"law FL using FD {
  view vv(e: E, k: Z): Z = e.a + k;
  expose ex(e: E) {
    reads e.a;
    optional_reads e.b cost 1;
    observe_cost e.a = 1;
  }
  invariant required inv(e: E) { e.a >= 0 }
  operation op1(e: E, step_n: Z) { e.a' = e.a + step_n; }
  change ch(e: E, d: Z) cost 1 {
    allow e.a = e.a + d cost 1;
    observe_cost e.b = 2;
  }
  correspondence co(l: E -> r: E) {
    translate op1 -> [op1];
    check_word cw(delta: Z) [ op1(l, delta) ];
    symmetry sym { Alpha -> Beta; }
  }
  migration mg(e: E) {
    step st1 changes [e.a] cost 1 width 2;
  }
}
"#;
    let base_map = r#"archmap FM using FD {
  origin o1 specification via human_adopted note "o1";
  origin o2 observed via static_analysis @ "src/o2.rs:1-1" note "o2";
  snapshot s by o1 {
    subject e1: E { a = 1; b = 2; }
  }
  trace tr on E observing Z by o1 {
    [ op1(1) ] => 2;
  }
}
"#;
    let base_digest = lower_bundle(&check_inline(schema, base_law, base_map), None)
        .unwrap()
        .ir_digest;

    let ws_law = format!("// comment only\n{base_law}\n  ");
    assert_eq!(
        base_digest,
        lower_bundle(&check_inline(schema, &ws_law, base_map), None)
            .unwrap()
            .ir_digest
    );

    let law_mutations = [
        base_law.replace("invariant required inv", "invariant optional inv"),
        base_law.replace(
            "allow e.a = e.a + d cost 1;",
            "allow e.a = e.a + d + 1 cost 1;",
        ),
        base_law.replace("observe_cost e.b = 2;", "observe_cost e.a = 2;"),
        base_law.replace("observe_cost e.b = 2;", "observe_cost e.b = 5;"),
        base_law.replace("reads e.a;", "reads e.b;"),
        base_law.replace("op1(l, delta)", "op1(r, delta)"),
        base_law.replace("Alpha -> Beta;", "Alpha -> Gamma;"),
        base_law.replace("width 2;", "width 4;"),
        base_law.replace("changes [e.a]", "changes [e.b]"),
        base_law.replace(
            "view vv(e: E, k: Z): Z = e.a + k;",
            "view vv(e: E, k2: Z): Z = e.a + k2;",
        ),
        base_law.replace(
            "operation op1(e: E, step_n: Z) { e.a' = e.a + step_n; }",
            "operation op1(e: E, step_k: Z) { e.a' = e.a + step_k; }",
        ),
    ];
    for (idx, mutated) in law_mutations.iter().enumerate() {
        let d = lower_bundle(&check_inline(schema, mutated, base_map), None)
            .unwrap()
            .ir_digest;
        assert_ne!(
            d, base_digest,
            "law mutation #{idx} did not change ir_digest"
        );
    }

    let map_snap_origin = base_map.replace("snapshot s by o1", "snapshot s by o2");
    assert_ne!(
        base_digest,
        lower_bundle(&check_inline(schema, base_law, &map_snap_origin), None)
            .unwrap()
            .ir_digest
    );
    let map_trace_obs = base_map.replace("observing Z", "observing Q");
    assert_ne!(
        base_digest,
        lower_bundle(&check_inline(schema, base_law, &map_trace_obs), None)
            .unwrap()
            .ir_digest
    );
}

#[test]
fn regression_finding4_arrow_missing_endpoint_provenance_and_slots() {
    let schema = r#"schema Ow version 1 {
  entity Account "acc" {
    entries: Set<Owned<Entry, self>> "entries";
  }
  entity Entry owned by acc: Account "entry" {
    v: Z "v";
  }
  arrow Transfer owned by acc: Account "tr" {
    from: Entry;
    to: Entry;
    amount: Z "amt";
  }
}
"#;
    let law = "law OwL using Ow {}\n";
    let map = r#"archmap OwM using Ow {
  origin o_snap observed via static_analysis @ "src/snap.rs:1-1" note "snap";
  origin o_arr observed via static_analysis @ "src/tr.rs:1-1" note "arrow";
  origin o_from observed via static_analysis @ "src/from.rs:1-1" note "from";
  snapshot s by o_snap {
    subject acc1: Account by o_snap { entries = { e1 }; }
    subject e1: Entry owned by acc1 by o_snap { v = 1; }
    subject tr1: Transfer owned by acc1 by o_arr {
      from = e1 by o_from;
      amount = 10 by o_arr;
    }
  }
}
"#;
    let ir = lower_bundle(&check_inline(schema, law, map), None).unwrap();
    let tr = &ir.object_model.snapshots["s"].subjects["tr1"];
    assert!(tr.is_arrow);
    assert!(tr.fields["from"].is_known());
    assert!(tr.fields["to"].is_missing());
    assert_eq!(tr.arrow_endpoints, Some((Some("e1".to_owned()), None)));

    let cone_from = ir
        .dependency_graph
        .invalidation_cone(&[IrNode::Anchor("src/from.rs".to_owned())]);
    assert!(cone_from.contains(&IrNode::Slot {
        snapshot: "s".to_owned(),
        subject: "tr1".to_owned(),
        field: "from".to_owned(),
    }));
    assert!(!cone_from.contains(&IrNode::Slot {
        snapshot: "s".to_owned(),
        subject: "tr1".to_owned(),
        field: "to".to_owned(),
    }));

    let cone_snap = ir
        .dependency_graph
        .invalidation_cone(&[IrNode::Anchor("src/snap.rs".to_owned())]);
    assert!(!cone_snap.contains(&IrNode::Slot {
        snapshot: "s".to_owned(),
        subject: "tr1".to_owned(),
        field: "from".to_owned(),
    }));
    assert!(!cone_snap.contains(&IrNode::Slot {
        snapshot: "s".to_owned(),
        subject: "tr1".to_owned(),
        field: "to".to_owned(),
    }));

    let cone_tr = ir
        .dependency_graph
        .invalidation_cone(&[IrNode::Anchor("src/tr.rs".to_owned())]);
    assert!(cone_tr.contains(&IrNode::Slot {
        snapshot: "s".to_owned(),
        subject: "tr1".to_owned(),
        field: "to".to_owned(),
    }));
    assert!(cone_tr.contains(&IrNode::TypeField {
        type_qname: "Ow.Transfer".to_owned(),
        field: "to".to_owned(),
    }));
}

#[test]
fn regression_finding5_change_view_and_correspondence_op_invalidation() {
    let schema = r#"schema InvS version 1 {
  entity E "e" { a: Z "a"; b: Z "b"; }
}
"#;
    let law = r#"law InvL using InvS {
  view va(e: E): Z = e.a;
  operation opb(e: E) { e.b' = e.b + 1; }
  change ch(e: E) { allow e.b = va(e); }
  correspondence corr(l: E -> r: E) {
    translate opb -> [opb];
    check_word w(e: E) [ opb(e) ];
  }
}
"#;
    let map = r#"archmap InvM using InvS {
  origin o_a observed via static_analysis @ "src/a.rs:1-1" note "a";
  origin o_b observed via static_analysis @ "src/b.rs:1-1" note "b";
  snapshot s by o_a {
    subject e1: E by o_a {
      a = 1 by o_a;
      b = 2 by o_b;
    }
  }
}
"#;
    let ir = lower_bundle(&check_inline(schema, law, map), None).unwrap();
    assert!(
        ir.change_model.changes["InvL.ch"]
            .referenced_views
            .contains("InvL.va")
    );
    assert!(
        ir.correspondence_model.correspondences["InvL.corr"]
            .referenced_ops
            .contains("InvL.opb")
    );

    let cone_a = ir
        .dependency_graph
        .invalidation_cone(&[IrNode::Anchor("src/a.rs".to_owned())]);
    assert!(cone_a.contains(&IrNode::LawDecl {
        kind: IrDeclKind::View,
        qname: "InvL.va".to_owned(),
    }));
    assert!(cone_a.contains(&IrNode::LawDecl {
        kind: IrDeclKind::Change,
        qname: "InvL.ch".to_owned(),
    }));

    let cone_b = ir.dependency_graph.invalidation_cone(&[IrNode::TypeField {
        type_qname: "InvS.E".to_owned(),
        field: "b".to_owned(),
    }]);
    assert!(cone_b.contains(&IrNode::LawDecl {
        kind: IrDeclKind::Operation,
        qname: "InvL.opb".to_owned(),
    }));
    assert!(cone_b.contains(&IrNode::LawDecl {
        kind: IrDeclKind::Correspondence,
        qname: "InvL.corr".to_owned(),
    }));
}

#[test]
fn regression_finding6_expr_classification_edge_cases() {
    let schema = r#"schema FC version 1 {
  data InvoiceStatus "st" { Active "a"; Cancelled "c"; }
  entity Invoice "inv" { status: InvoiceStatus "st"; }
  entity Holder "h" { invs: Set<Ref<Invoice>> "invs"; }
  entity ZEnt "z" { x: Z "x"; y: Z "y"; }
  entity QEnt "q" { a: Q "a"; }
}
"#;
    let law = r#"law FCL using FC {
  view f(): Z = 2;
  invariant required quant_enum(h: Holder) {
    forall x in h.invs. x.status == InvoiceStatus.Cancelled
  }
  invariant required zero_arg_poly(z: ZEnt) { f() * z.x == 1 }
  invariant required nonlin_ineq(z: ZEnt) { z.x * z.y <= 4 }
  invariant required mixed_ring(z: ZEnt, q: QEnt) { z.x * z.x == 1 and q.a == 1/2 }
  invariant required num_neq(z: ZEnt) { z.x != 0 }
  invariant required enum_guard_affine_z(z: ZEnt, i: Invoice) when i.status != InvoiceStatus.Cancelled {
    z.x + z.y == 3
  }
}
"#;
    let map = r#"archmap FCM using FC {
  origin o specification via human_adopted note "s";
  snapshot s by o {
    subject z1: ZEnt { x = 1; y = 2; }
  }
}
"#;
    let ir = lower_bundle(&check_inline(schema, law, map), None).unwrap();
    let invs = &ir.constraint_system.invariants;
    assert_eq!(invs["FCL.quant_enum"].expr_class, ExprClass::General);
    assert_eq!(invs["FCL.zero_arg_poly"].expr_class, ExprClass::Polynomial);
    assert_eq!(invs["FCL.nonlin_ineq"].expr_class, ExprClass::General);
    assert_eq!(invs["FCL.mixed_ring"].expr_class, ExprClass::General);
    assert_eq!(invs["FCL.num_neq"].expr_class, ExprClass::General);
    assert_eq!(
        invs["FCL.enum_guard_affine_z"].expr_class,
        ExprClass::AffineZ
    );
}

#[test]
fn regression_finding7_and_notes_1_2_validation() {
    assert_eq!(BackendKind::parse("localize"), Some(BackendKind::Localize));
    assert_eq!(BackendKind::parse("diagnose"), Some(BackendKind::Diagnose));
    assert!(validate_handle_id("h_").is_err());
    assert!(validate_handle_id("h_x_1").is_err());
    assert!(validate_handle_id("h_sol_").is_err());
    assert!(validate_handle_id("h_obs_abc").is_ok());

    let mut env = ResponseEnvelope {
        format: RESPONSE_FORMAT.to_owned(),
        semantics: RESPONSE_SEMANTICS.to_owned(),
        command: "observe".to_owned(),
        verdict: Verdict::Undetermined,
        exit_code: 2,
        interrupt_kind: None,
        handle: Some("h_obs_abc".to_owned()),
        summary: "empty fiber mismatch".to_owned(),
        findings: vec![Finding {
            id: "f1".to_owned(),
            kind: FindingKind::UndeterminedReason,
            severity: Severity::Blocking,
            code: FindingCode::Undetermined(UndeterminedCode::EmptyInterpretationFiber),
            title: "empty fiber".to_owned(),
            detail: archsig_ir::finding_detail::undetermined_detail_with_extras(
                UndeterminedCode::EmptyInterpretationFiber,
                "empty fiber",
                &[("branches", WireJson::Nat(0))],
            ),
            locations: Vec::new(),
        }],
        candidates: vec![CandidateEntry {
            index: 1,
            kind: "candidate".to_owned(),
            label: "out of order".to_owned(),
            cost: None,
            payload: WireJson::Null,
        }],
        missing_slots: Vec::new(),
        next_actions: Vec::new(),
        proof_scope: Some(ProofScope {
            scope_kind: ProofScopeKind::ExactAlgebraicModel,
            backends_used: vec![BackendKind::Localize, BackendKind::Diagnose],
            source_freshness: SourceFreshness::Fresh,
            applicability_satisfied: false,
            bounded: false,
            vacuously_true_empty_fiber: false,
            reevaluation_verified: true,
            caveat: "empty".to_owned(),
        }),
        evidence_ref: Some(".archsig/evidence/h_obs_abc.json".to_owned()),
        issues: Vec::new(),
    };
    assert_eq!(env.validate(true).unwrap_err().code, "invalid_envelope");

    env.candidates[0].index = 0;
    assert_eq!(env.validate(true).unwrap_err().code, "invalid_envelope");

    if let Some(ps) = &mut env.proof_scope {
        ps.vacuously_true_empty_fiber = true;
    }
    assert!(env.validate(true).is_ok());

    let mut non_compute_empty = env;
    non_compute_empty.command = "fmt".to_owned();
    non_compute_empty.handle = None;
    non_compute_empty.evidence_ref = None;
    non_compute_empty.proof_scope = None;
    assert_eq!(
        non_compute_empty.validate(false).unwrap_err().code,
        "invalid_envelope"
    );
}

#[test]
fn regression_rerun1_default_snapshot_digest_and_rem_via_view_match() {
    let schema = "schema DS version 1 { entity E \"e\" { x: Z \"x\"; } }\n";
    let law = r#"law DSL using DS {
  view r_view(e: E): Z = rem(e.x, 2);
  change c_via(e: E) { observe_cost r_view(e) = 1; }
  change c_match(e: E) {
    observe_cost (match e.x == 0 { true => rem(e.x, 3); _ => 1; }) = 1;
  }
}
"#;
    let map = r#"archmap DSM using DS {
  origin o specification via human_adopted note "s";
  snapshot v1 by o { subject e1: E { x = 1; } }
  snapshot v2 extends v1 by o { update e1 { x = 2; } }
}
"#;
    let run_with_default = |def_snap: &str| {
        let ws = format!(
            "workspace T {{\n  root \".\";\n  schemas [\"a.atoms\"];\n  laws [\"a.law\"];\n  maps [\"a.archmap\"];\n  default_snapshot {def_snap};\n}}\n"
        );
        let f0 = SourceFile::new(0, "archsig.workspace".to_owned(), ws);
        let f1 = SourceFile::new(1, "a.atoms".to_owned(), schema.to_owned());
        let f2 = SourceFile::new(2, "a.law".to_owned(), law.to_owned());
        let f3 = SourceFile::new(3, "a.archmap".to_owned(), map.to_owned());
        let w = parse_workspace_file(&f0).unwrap();
        let s = parse_schema_file(&f1).unwrap();
        let l = parse_law_file(&f2).unwrap();
        let m = parse_archmap_file(&f3).unwrap();
        let b = check_bundle(vec![f0, f1, f2, f3], &w, &[s], &[l], &[m], None).unwrap();
        lower_bundle(&b, None).unwrap()
    };

    let ir1 = run_with_default("v1");
    let ir2 = run_with_default("v2");
    assert_ne!(ir1.ir_digest, ir2.ir_digest);
    assert!(ir1.change_model.changes["DSL.c_via"].has_rem_observation);
    assert!(ir1.change_model.changes["DSL.c_match"].has_rem_observation);
}

// --- merged from issue7044_ir_regressions ---

#[test]
fn ir_value_fn_roundtrip_and_zero_candidate_handle_exit_65() {
    let val = IrValue::Fn {
        params: vec!["x".to_owned(), "y".to_owned()],
        body_repr: "x + y".to_owned(),
        body: None,
    };
    let wire = encode_ir_value(&val);
    let decoded = decode_wire_ir_value(&wire).unwrap();
    assert_eq!(decoded, val);

    let tmp = TempDir::new("ir_7044_empty_cand");
    let handle = "h_ver_aaaaaaaaaaaaaaaaaaaaaaaaaaaa".to_owned();
    let env = ResponseEnvelope {
        format: RESPONSE_FORMAT.to_owned(),
        semantics: RESPONSE_SEMANTICS.to_owned(),
        command: "verify".to_owned(),
        verdict: Verdict::Refuted,
        exit_code: 1,
        interrupt_kind: None,
        handle: Some(handle.clone()),
        summary: "empty candidates".to_owned(),
        findings: Vec::new(),
        candidates: Vec::new(),
        missing_slots: Vec::new(),
        next_actions: Vec::new(),
        proof_scope: Some(ProofScope {
            scope_kind: ProofScopeKind::ExactAlgebraicModel,
            backends_used: Vec::new(),
            source_freshness: SourceFreshness::Unchecked,
            applicability_satisfied: true,
            bounded: false,
            vacuously_true_empty_fiber: false,
            reevaluation_verified: false,
            caveat: String::new(),
        }),
        evidence_ref: Some(format!(".archsig/evidence/{handle}.json")),
        issues: Vec::new(),
    };
    save_handle(
        &tmp.path,
        &StoredHandle {
            handle: handle.clone(),
            command: "verify".to_owned(),
            ir_digest: "sha256:dummy".to_owned(),
            envelope: env,
        },
    )
    .unwrap();
    let href = HandleRef::parse(&handle).unwrap();
    let loaded = load_handle_checked(&tmp.path, &href, "sha256:dummy").unwrap();
    let err = extract_handle_assignments(&loaded, &href).unwrap_err();
    assert_eq!(err.code, "out_of_range_candidate");
    assert_eq!(err.exit, LangExitKind::Invalid);

    // CommandCache に Verdict::Interrupted を入れても load_cached_response はキャッシュヒットさせない
    let mut env_int = loaded.stored.envelope;
    env_int.verdict = Verdict::Interrupted;
    env_int.exit_code = 130;
    env_int.interrupt_kind = Some(InterruptKind::Sigint);
    env_int.handle = None;
    env_int.evidence_ref = None;
    let ck = CommandCacheKey {
        ir_digest: "sha256:dummy".to_owned(),
        command: "verify".to_owned(),
        canonical_args: "{}".to_owned(),
        limits_digest: "sha256:lim".to_owned(),
        backend_version: "0.6.0".to_owned(),
    };
    save_cached_response(&tmp.path, &ck, &env_int).unwrap();
    assert!(load_cached_response(&tmp.path, &ck).unwrap().is_none());
}

#[test]
fn fs_err_to_ir_write_lock_busy_maps_to_exit_70() {
    let tmp = TempDir::new("ir_7044_wlock");
    let _g1 = WriteLockGuard::acquire(&tmp.path).unwrap();
    let busy_err = WriteLockGuard::try_acquire(&tmp.path)
        .err()
        .expect("second lock acquisition must return WriteLockBusy");
    let ir_err = fs_err_to_ir(busy_err);
    assert_eq!(ir_err.code, "write_lock_busy");
    assert_eq!(ir_err.exit, LangExitKind::Error);
}

#[test]
fn provenance_digest_tag_distinguishes_inline_resolved_file_spans() {
    let tmp = TempDir::new("ir_7044_prov_digest");
    tmp.write("src/inline_target.rs", "fn line1() {}\nfn line2() {}\n");
    let schema = "schema S version 1 { entity E \"e\" { x: Z \"x\"; } }";
    let law = "law L using S { invariant required ok(e: E) { e.x >= 0 } }";
    let map = r#"archmap M using S {
  origin o specification via human_adopted note "no-anchor";
  snapshot s by o {
    subject e1: E by o @ "src/inline_target.rs" { x = 1; }
  }
}"#;
    let bundle = check_inline(schema, law, map);
    let ir_no_root = lower_bundle(&bundle, None).unwrap();
    let ir_with_root = lower_bundle(&bundle, Some(&tmp.path)).unwrap();

    let subj_none = &ir_no_root.object_model.snapshots["s"].subjects["e1"];
    let subj_root = &ir_with_root.object_model.snapshots["s"].subjects["e1"];
    assert_eq!(subj_none.provenance.line_start, None);
    assert_eq!(subj_root.provenance.line_start, Some(1));
    assert_eq!(subj_root.provenance.line_end, Some(2));
    assert!(subj_root.provenance.byte_span.is_some());
    assert_ne!(ir_no_root.ir_digest, ir_with_root.ir_digest);
}

#[test]
fn dependency_graph_edges_for_views_required_invs_zero_field_complete_alias_interp() {
    let schema = r#"schema G version 1 {
  entity E "e" { a: Q "a"; b: Q "b"; }
  entity Marker "m" {}
  entity Unrel "u" { z: Z "z"; }
}"#;
    let law = r#"law GL using G {
  view v_base(e: E): Q = e.a;
  view v_wrap(e: E): Q = v_base(e) + 1;
  expose ex_v(e: E) { reads v_base(e); }
  invariant optional opt_v(e: E) { v_base(e) >= 0 }
  invariant required req_e(e: E) { e.a + e.b == 10 }
  operation op_v(e: E) { e.b' = v_base(e); }
  change ch_b(e: E, nb: Q) { allow e.b = nb; goal e.b' == nb; }
  migration mig_v(e: E) { phase p when v_base(e) >= 0; step st1 changes [e.b] cost 1; }

  invariant required mk_ok(m: Marker) { true }
  invariant required unr_ok(u: Unrel) { u.z == 0 }
  change unr_ch(u: Unrel, nz: Z) { allow u.z = nz; }
}"#;
    let map = r#"archmap GM using G {
  origin o_a observed via static_analysis @ "src/a.rs:1-1";
  origin o_b observed via static_analysis @ "src/b.rs:1-1";
  origin o_marker observed via static_analysis @ "src/marker.rs:1-1";
  origin o_comp observed via static_analysis @ "src/comp.rs:1-1";
  origin o_alias observed via static_analysis @ "src/alias.rs:1-1";
  origin o_br observed via static_analysis @ "src/branch.rs:1-1";
  origin o_u observed via static_analysis @ "src/unrel.rs:1-1";

  snapshot s by o_a {
    subject e1: E by o_a { a = 4 by o_a; b = 6 by o_b; }
    subject e2: E by o_a { a = 4 by o_a; b = 6 by o_b; }
    subject m1: Marker by o_marker {}
    subject u1: Unrel by o_u { z = 0 by o_u; }
    complete E by o_comp;
    candidate alias e1 == e2 by o_alias;
  }

  interpretation it on s {
    branch b1 by o_br {
      e1.b = 6 @ "src/interp_assign.rs:2-2";
    }
  }
}"#;
    let ir = lower_bundle(&check_inline(schema, law, map), None).unwrap();

    // 1. View 経由伝播: src/a.rs -> v_base -> v_wrap, ex_v, opt_v, op_v, mig_v
    let decls_a: BTreeSet<(IrDeclKind, String)> = ir
        .dependency_graph
        .affected_law_decls(&[IrNode::Anchor("src/a.rs".to_owned())]);
    for expected in [
        (IrDeclKind::View, "GL.v_base"),
        (IrDeclKind::View, "GL.v_wrap"),
        (IrDeclKind::Expose, "GL.ex_v"),
        (IrDeclKind::Invariant, "GL.opt_v"),
        (IrDeclKind::Operation, "GL.op_v"),
        (IrDeclKind::Migration, "GL.mig_v"),
        (IrDeclKind::Invariant, "GL.req_e"),
        (IrDeclKind::Change, "GL.ch_b"),
    ] {
        assert!(
            decls_a.contains(&(expected.0, expected.1.to_owned())),
            "missing {:?} in {decls_a:?}",
            expected
        );
    }
    // 無関係宣言は巻き込まない
    assert!(!decls_a.contains(&(IrDeclKind::Invariant, "GL.unr_ok".to_owned())));
    assert!(!decls_a.contains(&(IrDeclKind::Change, "GL.unr_ch".to_owned())));

    // 2. 0 フィールド subject (m1: Marker)
    let cone_m = ir
        .dependency_graph
        .invalidation_cone(&[IrNode::Anchor("src/marker.rs".to_owned())]);
    assert!(cone_m.contains(&IrNode::Derived("subject:s:m1".to_owned())));
    assert!(cone_m.contains(&IrNode::LawDecl {
        kind: IrDeclKind::Invariant,
        qname: "GL.mk_ok".to_owned(),
    }));
    assert!(!cone_m.contains(&IrNode::LawDecl {
        kind: IrDeclKind::Change,
        qname: "GL.ch_b".to_owned(),
    }));

    // 3. complete
    let cone_c = ir
        .dependency_graph
        .invalidation_cone(&[IrNode::Anchor("src/comp.rs".to_owned())]);
    assert!(cone_c.contains(&IrNode::Derived("complete:s:G.E".to_owned())));
    assert!(cone_c.contains(&IrNode::LawDecl {
        kind: IrDeclKind::Invariant,
        qname: "GL.req_e".to_owned(),
    }));

    // 4. alias
    let cone_al = ir
        .dependency_graph
        .invalidation_cone(&[IrNode::Anchor("src/alias.rs".to_owned())]);
    assert!(cone_al.contains(&IrNode::Derived("alias:s:e1==e2".to_owned())));
    assert!(cone_al.contains(&IrNode::Slot {
        snapshot: "s".to_owned(),
        subject: "e1".to_owned(),
        field: "b".to_owned(),
    }));

    // 5. interpretation (branch anchor + per-assign anchor)
    let cone_br = ir
        .dependency_graph
        .invalidation_cone(&[IrNode::Anchor("src/branch.rs".to_owned())]);
    assert!(cone_br.contains(&IrNode::Derived("interpretation:it:b1".to_owned())));
    assert!(cone_br.contains(&IrNode::Slot {
        snapshot: "s".to_owned(),
        subject: "e1".to_owned(),
        field: "b".to_owned(),
    }));
    let cone_ia = ir
        .dependency_graph
        .invalidation_cone(&[IrNode::Anchor("src/interp_assign.rs:2-2".to_owned())]);
    assert!(cone_ia.contains(&IrNode::Derived("interpretation:it:b1".to_owned())));
    assert!(cone_ia.contains(&IrNode::Slot {
        snapshot: "s".to_owned(),
        subject: "e1".to_owned(),
        field: "b".to_owned(),
    }));
}
