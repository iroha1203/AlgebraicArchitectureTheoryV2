//! PR #6877 初回レビュー指摘（Findings 1–7 / Notes 1–3）の回帰テスト。

use archsig_ir::provenance::resolve_provenance;
use archsig_ir::{
    BackendKind, CandidateEntry, ExprClass, FieldState, Finding, FindingKind, IrDeclKind, IrNode,
    IrValue, ProofScope, ProofScopeKind, RESPONSE_FORMAT, RESPONSE_SEMANTICS, ResponseEnvelope,
    Severity, SourceFreshness, UndeterminedCode, Verdict, WireJson, byte_span_to_line_range,
    lower_bundle, validate_handle_id,
};
use archsig_lang::ast::archmap::{OriginKind, OriginMode, SourceAnchor};
use archsig_lang::check::archmap::CheckedOrigin;
use archsig_lang::check::check_bundle;
use archsig_lang::parser::{
    archmap::parse_archmap_file, law::parse_law_file, lock::parse_lock_file,
    schema::parse_schema_file, workspace::parse_workspace_file,
};
use archsig_lang::span::{SourceFile, Span};
use std::fs;
use std::path::PathBuf;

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
            "archsig_ir_reg_{name}_{}_{}",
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

fn check_inline(schema: &str, law: &str, map: &str) -> archsig_lang::check::CheckedBundle {
    let ws = "workspace T {\n  root \".\";\n  schemas [\"a.atoms\"];\n  laws [\"a.law\"];\n  maps [\"a.archmap\"];\n}\n";
    let f0 = SourceFile::new(0, "archsig.workspace".to_owned(), ws.to_owned());
    let f1 = SourceFile::new(1, "a.atoms".to_owned(), schema.to_owned());
    let f2 = SourceFile::new(2, "a.law".to_owned(), law.to_owned());
    let f3 = SourceFile::new(3, "a.archmap".to_owned(), map.to_owned());
    let w = parse_workspace_file(&f0).unwrap();
    let s = parse_schema_file(&f1).unwrap();
    let l = parse_law_file(&f2).unwrap();
    let m = parse_archmap_file(&f3).unwrap();
    check_bundle(vec![f0, f1, f2, f3], &w, &[s], &[l], &[m], None).unwrap()
}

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
    let src_digest = archsig_lang::lock::digest_bytes(src_text.as_bytes());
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
            code: UndeterminedCode::EmptyInterpretationFiber
                .as_str()
                .to_owned(),
            title: "empty fiber".to_owned(),
            detail: WireJson::obj([("branches", WireJson::Nat(0))]),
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
