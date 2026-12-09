//! Issue #7044 回帰テスト: `IrValue::Fn`、インライン解決位置ダイジェスト、0候補 exit 65、`WriteLockBusy` exit 70、`DependencyGraph` 補強。

use archsig_common::fs::WriteLockGuard;
use archsig_common::test_support::TempDir;
use archsig_ir::error::fs_err_to_ir;
use archsig_ir::overlay::{decode_wire_ir_value, encode_ir_value, extract_handle_assignments};
use archsig_ir::{
    CommandCacheKey, HandleRef, InterruptKind, IrDeclKind, IrNode, IrValue, ProofScope,
    ProofScopeKind, RESPONSE_FORMAT, RESPONSE_SEMANTICS, ResponseEnvelope, SourceFreshness,
    StoredHandle, Verdict, load_cached_response, load_handle_checked, lower_bundle,
    save_cached_response, save_handle,
};
use archsig_lang::check::check_bundle;
use archsig_lang::error::LangExitKind;
use archsig_lang::parser::{
    archmap::parse_archmap_file, law::parse_law_file, schema::parse_schema_file,
    workspace::parse_workspace_file,
};
use archsig_lang::span::SourceFile;
use std::collections::BTreeSet;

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
fn ir_value_fn_roundtrip_and_zero_candidate_handle_exit_65() {
    let val = IrValue::Fn {
        params: vec!["x".to_owned(), "y".to_owned()],
        body_repr: "x + y".to_owned(),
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
    let busy_err = WriteLockGuard::acquire(&tmp.path)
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
