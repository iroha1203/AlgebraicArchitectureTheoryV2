use archsig_lang::ast::archmap::{
    CandidateDecl, FieldAssign, OriginDecl, OriginKind, OriginMode, SourceAnchor, UpdateDecl,
    ValueExpr, ValueExprKind,
};
use archsig_lang::ast::types::RatOrIntLit;
use archsig_lang::check::archmap::DefaultSnapshotResolution;
use archsig_lang::check::law::check_law_files;
use archsig_lang::check::schema::check_schema_files;
use archsig_lang::check::{check_bundle, load_workspace};
use archsig_lang::digest::compute_schema_digests;
use archsig_lang::error::{LangError, LangExitKind};
use archsig_lang::fmt::archmap::format_archmap_file;
use archsig_lang::fmt::law::format_law_file;
use archsig_lang::fmt::lock::format_lock_file;
use archsig_lang::fmt::schema::format_schema_file;
use archsig_lang::fmt::workspace::format_workspace_file;
use archsig_lang::lock::{
    AnchorStatus, check_lock, rehash_lock, relocate_lock, update_lock_safe, verify_locked,
};
use archsig_lang::parser::archmap::parse_archmap_file;
use archsig_lang::parser::law::parse_law_file;
use archsig_lang::parser::lock::parse_lock_file;
use archsig_lang::parser::schema::parse_schema_file;
use archsig_lang::parser::workspace::parse_workspace_file;
use archsig_lang::record::{RecordAction, RecordRequest, record_fact};
use archsig_lang::span::{SourceFile, Span};
use num_bigint::BigInt;
use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

static TEST_COUNTER: AtomicU64 = AtomicU64::new(1);

struct TempDir {
    path: PathBuf,
}

impl TempDir {
    fn new(prefix: &str) -> Self {
        let id = TEST_COUNTER.fetch_add(1, Ordering::Relaxed);
        let p = std::env::temp_dir().join(format!(
            "archsig_lang_test_{prefix}_{}_{id}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&p);
        fs::create_dir_all(&p).expect("create temp test dir");
        Self { path: p }
    }

    fn write(&self, rel: &str, contents: &str) -> PathBuf {
        let p = self.path.join(rel);
        if let Some(parent) = p.parent() {
            fs::create_dir_all(parent).expect("create parent");
        }
        fs::write(&p, contents).expect("write test file");
        p
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.path);
    }
}

fn examples_dir() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../../docs/tool/archsig_v0_6_0_io/examples")
}

fn check_inline(
    schema: &str,
    law: &str,
    archmap: &str,
) -> Result<archsig_lang::check::CheckedBundle, LangError> {
    let ws = r#"workspace Inline {
  root ".";
  schemas ["a.atoms"];
  laws ["a.law"];
  maps ["a.archmap"];
}
"#;
    let f0 = SourceFile::new(0, "archsig.workspace", ws.to_owned());
    let f1 = SourceFile::new(1, "a.atoms", schema.to_owned());
    let f2 = SourceFile::new(2, "a.law", law.to_owned());
    let f3 = SourceFile::new(3, "a.archmap", archmap.to_owned());
    let w_ast = parse_workspace_file(&f0)?;
    let s_ast = parse_schema_file(&f1)?;
    let l_ast = parse_law_file(&f2)?;
    let m_ast = parse_archmap_file(&f3)?;
    check_bundle(
        vec![f0, f1, f2, f3],
        &w_ast,
        &[s_ast],
        &[l_ast],
        &[m_ast],
        None,
    )
}

#[test]
fn examples_parse_typecheck_and_format_idempotently() {
    let ex_dir = examples_dir();
    let ws_path = ex_dir.join("archsig.workspace");
    let bundle = load_workspace(&ws_path).expect("examples workspace must load and check");
    assert_eq!(bundle.workspace.name, "BillingExample");
    assert!(bundle.schemas.schemas.contains_key("Billing"));
    assert!(bundle.laws.modules.contains_key("BillingRules"));
    assert_eq!(
        bundle
            .archmap
            .resolve_snapshot_id(None)
            .expect("default snapshot v2"),
        "v2"
    );

    // Format round-trip & idempotence for all 4 example files
    let ws_src = SourceFile::new(
        0,
        "archsig.workspace",
        fs::read_to_string(&ws_path).unwrap(),
    );
    let ws1 = format_workspace_file(&parse_workspace_file(&ws_src).unwrap());
    let ws2 = format_workspace_file(
        &parse_workspace_file(&SourceFile::new(0, "w", ws1.clone())).unwrap(),
    );
    assert_eq!(ws1, ws2, "workspace fmt must be idempotent");

    let atoms_src = SourceFile::new(
        1,
        "billing.atoms",
        fs::read_to_string(ex_dir.join("billing.atoms")).unwrap(),
    );
    let at1 = format_schema_file(&parse_schema_file(&atoms_src).unwrap());
    let at2 =
        format_schema_file(&parse_schema_file(&SourceFile::new(1, "a", at1.clone())).unwrap());
    assert_eq!(at1, at2, "schema fmt must be idempotent");

    let law_src = SourceFile::new(
        2,
        "billing.law",
        fs::read_to_string(ex_dir.join("billing.law")).unwrap(),
    );
    let lw1 = format_law_file(&parse_law_file(&law_src).unwrap());
    let lw2 = format_law_file(&parse_law_file(&SourceFile::new(2, "l", lw1.clone())).unwrap());
    assert_eq!(lw1, lw2, "law fmt must be idempotent");

    let map_src = SourceFile::new(
        3,
        "billing.archmap",
        fs::read_to_string(ex_dir.join("billing.archmap")).unwrap(),
    );
    let mp1 = format_archmap_file(&parse_archmap_file(&map_src).unwrap());
    let mp2 =
        format_archmap_file(&parse_archmap_file(&SourceFile::new(3, "m", mp1.clone())).unwrap());
    assert_eq!(mp1, mp2, "archmap fmt must be idempotent");

    // Lock format round-trip & idempotence
    let lock_sample = r#"lock version 1 {
  schema Billing version 1 digest "sha256:0000000000000000000000000000000000000000000000000000000000000000";

  source "src/a.rs" {
    digest "sha256:1111111111111111111111111111111111111111111111111111111111111111";
    bytes 100;
    anchor "1-3" byte_span 0..42 excerpt_digest "sha256:2222222222222222222222222222222222222222222222222222222222222222";
  }
}
"#;
    let lk1 = format_lock_file(
        &parse_lock_file(&SourceFile::new(0, "archsig.lock", lock_sample.to_owned())).unwrap(),
    );
    let lk2 = format_lock_file(
        &parse_lock_file(&SourceFile::new(0, "archsig.lock", lk1.clone())).unwrap(),
    );
    assert_eq!(lk1, lk2, "lock fmt must be idempotent");
}

fn digest_of_pair(base: &str, main: &str) -> BTreeMap<String, String> {
    let f0 = SourceFile::new(0, "base.atoms", base.to_owned());
    let f1 = SourceFile::new(1, "main.atoms", main.to_owned());
    let s0 = parse_schema_file(&f0).unwrap();
    let s1 = parse_schema_file(&f1).unwrap();
    let cat = check_schema_files(&[s0, s1], &[f0, f1]).unwrap();
    compute_schema_digests(&cat)
}

#[test]
fn schema_canonical_digest_invariance_and_sensitivity() {
    let base = r#"schema Core version 1 {
  data Tag {
    A "first tag";
    B "second tag";
  }
}
"#;
    let m1 = r#"schema App version 1 {
  use Core as C;
  entity Beta "second decl" {
    x: Z "integer field";
    tag: C.Tag "tag field";
  }
  entity Alpha "first decl" {
    ok: Bool "flag";
  }
}
"#;
    // Comments, whitespace, alias rename, and top-level reorder must keep digest identical
    let m2 = r#"/// doc comment
schema App version 1 {
  use Core as CoreAlias;

  // reordered top-level entity
  entity Alpha "first decl" {
    ok: Bool "flag";
  }

  entity Beta "second decl" {
    x: Z "integer field";
    tag: CoreAlias.Tag "tag field";
  }
}
"#;
    let d1 = digest_of_pair(base, m1);
    let d2 = digest_of_pair(base, m2);
    assert_eq!(
        d1["App"], d2["App"],
        "digest must be invariant to comments, whitespace, aliases, top-level order"
    );

    // Field reorder inside entity MUST change digest
    let m_reordered_fields = r#"schema App version 1 {
  use Core as C;
  entity Beta "second decl" {
    tag: C.Tag "tag field";
    x: Z "integer field";
  }
  entity Alpha "first decl" {
    ok: Bool "flag";
  }
}
"#;
    let d_fields = digest_of_pair(base, m_reordered_fields);
    assert_ne!(
        d1["App"], d_fields["App"],
        "reordering entity fields must change digest"
    );

    // Constructor reorder or dependency version bump MUST change digest
    let base_reordered_ctor = r#"schema Core version 1 {
  data Tag {
    B "second tag";
    A "first tag";
  }
}
"#;
    let d_ctor = digest_of_pair(base_reordered_ctor, m1);
    assert_ne!(
        d1["App"], d_ctor["App"],
        "reordering dependency constructors must change digest"
    );
}

#[test]
fn n1_origin_mode_and_anchor_rules() {
    let schema = r#"schema S version 1 {
  entity E "ent" {
    v: Z "val";
  }
}
"#;
    let law = r#"law L using S {
  invariant required pos(e: E) { e.v >= 0 }
}
"#;
    // observed snapshot cannot contain proposed fact
    let bad_mode = r#"archmap M using S {
  origin src_o observed via static_analysis @ "a.rs:1-2";
  origin llm_o proposed via llm_candidate note "guess";
  snapshot s1 by src_o {
    subject e1: E {
      v = 1 by llm_o;
    }
  }
}
"#;
    let err = check_inline(schema, law, bad_mode).unwrap_err();
    assert_eq!(err.code, "observed_snapshot_mode_violation");
    assert_eq!(err.exit, LangExitKind::Invalid);

    // observed origin without anchor is rejected
    let bad_anchor = r#"archmap M using S {
  origin src_o observed via static_analysis note "missing anchor";
}
"#;
    let err2 = check_inline(schema, law, bad_anchor).unwrap_err();
    assert_eq!(err2.code, "observed_requires_anchor");
    assert_eq!(err2.exit, LangExitKind::Invalid);
}

#[test]
fn n2_type_soundness_numeric_and_literals() {
    let schema = r#"schema S version 1 {
  entity E "ent" {
    n: Z "int";
    q: Q "rat";
    f: Fp(7) "prime field";
  }
}
"#;
    // Z + Q mixed without rational coercion fails
    let bad_mix = r#"law L using S {
  invariant required bad(e: E) { e.n == e.q }
}
"#;
    let err = check_inline(schema, bad_mix, "archmap M using S {}").unwrap_err();
    assert_eq!(err.code, "coeff_domain_mismatch");
    assert_eq!(err.exit, LangExitKind::Invalid);

    // Non-prime Fp(4) rejected
    let bad_fp = r#"schema Bad version 1 {
  entity E "ent" {
    x: Fp(4) "composite";
  }
}
"#;
    let sf = SourceFile::new(0, "bad.atoms", bad_fp.to_owned());
    let s_ast = parse_schema_file(&sf).unwrap();
    let err_fp = check_schema_files(&[s_ast], &[sf]).unwrap_err();
    assert_eq!(err_fp.code, "non_prime_modulus");
    assert_eq!(err_fp.exit, LangExitKind::Invalid);

    // Float 1.5, negative zero -0, and division by zero 1/0 rejected at lex/parse
    assert!(
        parse_law_file(&SourceFile::new(
            0,
            "f.law",
            "law L using S { view v: Q = 1.5; }".into()
        ))
        .is_err()
    );
    assert!(
        parse_law_file(&SourceFile::new(
            0,
            "z.law",
            "law L using S { view v: Z = -0; }".into()
        ))
        .is_err()
    );
    assert!(
        parse_law_file(&SourceFile::new(
            0,
            "d.law",
            "law L using S { view v: Q = 1/0; }".into()
        ))
        .is_err()
    );
}

#[test]
fn n3_conclusion_injection_identifiers_and_fix_allow_conflict() {
    let schema = r#"schema S version 1 {
  entity E "ent" {
    v: Z "val";
  }
}
"#;
    for bad_upper in ["IsViolation", "Obstruction"] {
        let bad_schema =
            format!("schema {bad_upper} version 1 {{ entity A \"a\" {{ x: Z \"x\"; }} }}\n");
        let sf = SourceFile::new(0, "ci.atoms", bad_schema);
        let parsed = parse_schema_file(&sf).unwrap();
        let err = check_schema_files(&[parsed], &[sf]).unwrap_err();
        assert_eq!(err.code, "conclusion_injection", "failed for {bad_upper}");
        assert_eq!(err.exit, LangExitKind::Invalid);
    }
    for bad_field in ["is_violation", "has_obstruction", "residual_ideal"] {
        let bad_schema =
            format!("schema S version 1 {{ entity E \"e\" {{ {bad_field}: Z \"bad\"; }} }}\n");
        let sf = SourceFile::new(0, "ci.atoms", bad_schema);
        let parsed = parse_schema_file(&sf).unwrap();
        let err = check_schema_files(&[parsed], &[sf]).unwrap_err();
        assert_eq!(err.code, "conclusion_injection", "failed for {bad_field}");
        assert_eq!(err.exit, LangExitKind::Invalid);
    }

    // `.law` `fix e.v` + `allow e.v` conflict MUST raise conclusion_injection (exit 65)
    let conflict_law = r#"law L using S {
  change c(e: E) {
    fix e.v;
    allow e.v = 1;
    goal e.v' == 1;
  }
}
"#;
    let err = check_inline(schema, conflict_law, "archmap M using S {}").unwrap_err();
    assert_eq!(err.code, "conclusion_injection");
    assert_eq!(err.exit, LangExitKind::Invalid);
}

#[test]
fn n4_exhaustiveness_and_view_recursion() {
    let schema = r#"schema S version 1 {
  data NatList {
    Nil "empty";
    Cons(Z, NatList) "cons";
  }
  entity E "e" {
    xs: NatList "list";
  }
}
"#;
    // Non-exhaustive match
    let non_exh = r#"law L using S {
  view len(l: NatList): Z = match l {
    Nil => 0;
  };
}
"#;
    assert_eq!(
        check_inline(schema, non_exh, "archmap M using S {}")
            .unwrap_err()
            .exit,
        LangExitKind::Invalid
    );

    // Non-structural self-recursion
    let bad_rec = r#"law L using S {
  view len(l: NatList): Z = len(l);
}
"#;
    let err = check_inline(schema, bad_rec, "archmap M using S {}").unwrap_err();
    assert_eq!(err.code, "non_structural_view_recursion");

    // Mutual recursion forbidden
    let mut_rec = r#"law L using S {
  view a(l: NatList): Z = b(l);
  view b(l: NatList): Z = a(l);
}
"#;
    let err_m = check_inline(schema, mut_rec, "archmap M using S {}").unwrap_err();
    assert_eq!(err_m.code, "view_mutual_recursion_forbidden");

    // Valid structural recursion accepted
    let good_rec = r#"law L using S {
  view len(l: NatList): Z = match l {
    Nil => 0;
    Cons(_, tail) => 1 + len(tail);
  };
}
"#;
    assert!(check_inline(schema, good_rec, "archmap M using S {}").is_ok());

    // Qualified call to ANOTHER module with same view name must NOT be treated as self-recursion
    let base_law = SourceFile::new(
        1,
        "base.law",
        r#"law Base using S {
  view len(l: NatList): Z = match l {
    Nil => 0;
    Cons(_, tail) => 1 + len(tail);
  };
}
"#
        .into(),
    );
    let wrap_law = SourceFile::new(
        2,
        "wrap.law",
        r#"law Wrap using S {
  use Base as B;
  view len(l: NatList): Z = B.len(l);
}
"#
        .into(),
    );
    let sf = SourceFile::new(0, "s.atoms", schema.to_owned());
    let cat = check_schema_files(&[parse_schema_file(&sf).unwrap()], &[sf]).unwrap();
    let l1 = parse_law_file(&base_law).unwrap();
    let l2 = parse_law_file(&wrap_law).unwrap();
    assert!(check_law_files(&[l1, l2], &cat, &[base_law, wrap_law]).is_ok());
}

#[test]
fn n5_branching_default_snapshot_ownership_and_missing_map_keys() {
    let schema = r#"schema S version 1 {
  data Role {
    Admin "admin";
    User "user";
  }
  entity Account "acc" {
    name: Text "name";
    weights: Map<Ref<Account>, Z> "edge weights";
  }
  entity Item owned by a: Account "item" {
    role: Role "role";
  }
}
"#;
    let map_src = r#"archmap M using S {
  origin o1 specification via human_adopted note "spec";
  snapshot v1 by o1 {
    subject a1: Account {
      name = "A1";
      weights = map {@v1/a1 => 0};
    }
  }
  snapshot v2a extends v1 by o1 {
    subject a2: Account {
      name = "A2";
      weights = map {@v2a/a1 => 1, @v2a/a2 => 0};
    }
  }
  snapshot v2b extends v1 by o1 {
    candidate a1.name = "A1_alt" by o1;
  }
}
"#;
    let checked = check_inline(schema, "law L using S {}", map_src).unwrap();
    assert!(matches!(
        checked.archmap.default_snapshot,
        DefaultSnapshotResolution::Ambiguous(ref v) if v.len() == 2
    ));
    let err = checked.archmap.resolve_snapshot_id(None).unwrap_err();
    assert_eq!(err.exit, LangExitKind::Usage);
    assert_eq!(err.code, "ambiguous_default_snapshot");

    // New subject a2 added in v2a without updating a1.weights must mark a2 as missing key in a1.weights
    let v2a = &checked.archmap.snapshots["v2a"];
    assert!(
        v2a.subjects["a1"]
            .missing_map_keys
            .get("weights")
            .is_some_and(|s| s.contains("a2"))
    );

    // Infinite map key `Map<Z, Text>` rejected
    let inf_map = r#"schema Bad version 1 {
  entity E "e" {
    m: Map<Z, Text> "infinite key";
  }
}
"#;
    let sf = SourceFile::new(0, "inf.atoms", inf_map.to_owned());
    let err_inf = check_schema_files(&[parse_schema_file(&sf).unwrap()], &[sf]).unwrap_err();
    assert_eq!(err_inf.code, "invalid_map_key");
}

#[test]
fn n7_lock_relocate_rehash_locked_and_record_workflow() {
    let dir = TempDir::new("lock_record");
    dir.write(
        "archsig.workspace",
        r#"workspace LockTest {
  root ".";
  schemas ["test.atoms"];
  laws ["test.law"];
  maps ["test.archmap"];
}
"#,
    );
    dir.write(
        "test.atoms",
        r#"schema S version 1 {
  entity Service "svc" {
    retries: Z "retry count";
  }
}
"#,
    );
    dir.write(
        "test.law",
        r#"law L using S {
  invariant required nonneg(s: Service) { s.retries >= 0 }
}
"#,
    );
    dir.write(
        "src/svc.rs",
        "fn line1() {}\nfn unique_anchor() -> i32 { 3 }\nfn tail() {}\n",
    );
    dir.write(
        "test.archmap",
        r#"archmap M using S {
  origin code observed via static_analysis @ "src/svc.rs:2-2";

  snapshot v1 by code {
    subject api: Service {
      retries = 3;
    }
  }
}
"#,
    );
    let ws_path = dir.path.join("archsig.workspace");

    // 1. `--locked` before lock exists fails with lock_stale (exit 65)
    let b0 = load_workspace(&ws_path).unwrap();
    let err_locked = verify_locked(&ws_path, &b0).unwrap_err();
    assert_eq!(err_locked.code, "lock_stale");
    assert_eq!(err_locked.exit, LangExitKind::Invalid);

    // 2. Safe lock creates `archsig.lock`, and `--locked` passes
    update_lock_safe(&ws_path).unwrap();
    let b1 = load_workspace(&ws_path).unwrap();
    verify_locked(&ws_path, &b1).unwrap();
    assert!(check_lock(&ws_path, &b1).unwrap().is_all_fresh());

    // 3. Insert lines above anchored line -> LineShifted detected, safe lock refuses (exit 1), --locked refuses (exit 65)
    dir.write(
        "src/svc.rs",
        "// header 1\n// header 2\nfn line1() {}\nfn unique_anchor() -> i32 { 3 }\nfn tail() {}\n",
    );
    let b2 = load_workspace(&ws_path).unwrap();
    let rep2 = check_lock(&ws_path, &b2).unwrap();
    assert!(matches!(
        rep2.anchors[0].status,
        AnchorStatus::LineShifted {
            new_start_line: 4,
            new_end_line: 4,
            ..
        }
    ));
    assert_eq!(
        update_lock_safe(&ws_path).unwrap_err().exit,
        LangExitKind::Refuted
    );
    assert_eq!(verify_locked(&ws_path, &b2).unwrap_err().code, "lock_stale");

    // 4. `relocate_lock` moves both `@ "src/svc.rs:4-4"` and `archsig.lock` atomically
    let rel_rep = relocate_lock(&ws_path).unwrap();
    assert_eq!(rel_rep.relocated.len(), 1);
    let b3 = load_workspace(&ws_path).unwrap();
    verify_locked(&ws_path, &b3).unwrap();

    // 5. `record_fact` when content stays or drifts: add second file & observed origin + update; test preservation warning!
    dir.write("src/other.rs", "const EXTRA_RETRIES: i32 = 5;\n");
    dir.write(
        "src/svc.rs",
        "// extra move\n// header 1\n// header 2\nfn line1() {}\nfn unique_anchor() -> i32 { 3 }\nfn tail() {}\n",
    );
    let rec = record_fact(
        &ws_path,
        "test.archmap",
        RecordRequest {
            module_name: "M".into(),
            new_origin: Some(OriginDecl {
                doc_comments: Vec::new(),
                id: "other_obs".into(),
                mode: OriginMode::Observed,
                kind: OriginKind::StaticAnalysis,
                anchor: Some(SourceAnchor {
                    raw: "src/other.rs:1-1".into(),
                    path: "src/other.rs".into(),
                    line_start: Some(1),
                    line_end: Some(1),
                    span: Span::new(0, 0, 0),
                }),
                note: None,
                span: Span::new(0, 0, 0),
            }),
            action: Some(RecordAction::UpdateSubject {
                snapshot_id: "v1".into(),
                update: UpdateDecl {
                    subject: "api".into(),
                    by_origin: Some("other_obs".into()),
                    anchor: None,
                    assigns: vec![FieldAssign {
                        field: "retries".into(),
                        value: ValueExpr {
                            kind: ValueExprKind::Int(BigInt::from(5)),
                            span: Span::new(0, 0, 0),
                        },
                        by_origin: None,
                        anchor: None,
                        span: Span::new(0, 0, 0),
                    }],
                    span: Span::new(0, 0, 0),
                },
            }),
        },
    )
    .unwrap();
    assert!(
        rec.warnings.iter().any(|w| w.path == "src/svc.rs"),
        "record_fact must warn on drifted existing locked anchor without overwriting it"
    );

    // Existing `src/svc.rs:4-4` stayed drifted in lock while `src/other.rs:1-1` is Fresh
    let b4 = load_workspace(&ws_path).unwrap();
    let rep4 = check_lock(&ws_path, &b4).unwrap();
    assert!(
        rep4.anchors
            .iter()
            .any(|a| a.path == "src/other.rs" && a.status == AnchorStatus::Fresh)
    );
    assert!(rep4.anchors.iter().any(|a| a.path == "src/svc.rs" && matches!(a.status, AnchorStatus::LineShifted { .. })));

    // 6. Invalid record (out-of-range anchor lines) fails cleanly without corrupting map
    let map_before = fs::read_to_string(dir.path.join("test.archmap")).unwrap();
    let bad_rec = record_fact(
        &ws_path,
        "test.archmap",
        RecordRequest {
            module_name: "M".into(),
            new_origin: None,
            action: Some(RecordAction::AddCandidate {
                snapshot_id: "v1".into(),
                candidate: CandidateDecl::Field {
                    subject: "api".into(),
                    field: "retries".into(),
                    value: Box::new(ValueExpr {
                        kind: ValueExprKind::Bool(true),
                        span: Span::new(0, 0, 0),
                    }),
                    by_origin: "code".into(),
                    anchor: None,
                    span: Span::new(0, 0, 0),
                },
            }),
        },
    );
    assert!(bad_rec.is_err());
    assert_eq!(
        fs::read_to_string(dir.path.join("test.archmap")).unwrap(),
        map_before
    );

    // 7. Ambiguous 2+ excerpt matches -> `--relocate` refuses (Refuted exit 1)
    dir.write(
        "src/svc.rs",
        "// moved away\nfn unique_anchor() -> i32 { 3 }\nfn other() {}\nfn different_line() {}\nfn unique_anchor() -> i32 { 3 }\n",
    );
    let ambig_rep = check_lock(&ws_path, &load_workspace(&ws_path).unwrap()).unwrap();
    assert!(ambig_rep.anchors.iter().any(|a| a.path == "src/svc.rs"
        && matches!(
            a.status,
            AnchorStatus::StaleContent {
                ambiguous_matches: 2
            }
        )));
    assert_eq!(
        relocate_lock(&ws_path).unwrap_err().exit,
        LangExitKind::Refuted
    );

    // 8. Mutate `src/svc.rs` content (0 matches) -> `--relocate` fails on StaleContent; `--rehash` restores fresh state
    dir.write(
        "src/svc.rs",
        "fn l1() {}\nfn l2() {}\nfn l3() {}\nfn completely_changed() -> i32 { 99 }\n",
    );
    assert_eq!(
        relocate_lock(&ws_path).unwrap_err().exit,
        LangExitKind::Refuted
    );
    rehash_lock(&ws_path, None).unwrap();
    let b5 = load_workspace(&ws_path).unwrap();
    assert!(check_lock(&ws_path, &b5).unwrap().is_all_fresh());

    // Unused Rational sanity import silence avoidance
    let _ = RatOrIntLit::Int(BigInt::from(0));
}

#[test]
fn blocking_fixes_regressions_1_to_8() {
    // #1: fmt Tuple, Fn<(...) -> ...>, 0-arg fn() => ..., and rational 0/1 preservation
    let sch_src = r#"schema FmtS version 1 {
  entity E "e" {
    pair: (Z, Bool) "pair";
    f1: Fn<(Z) -> Z> "fn field";
    f0: Fn<() -> Z> "zero arg fn";
    q: Q "rat";
  }
}
"#;
    let map_src = r#"archmap FmtM using FmtS {
  origin o specification via human_adopted note "spec";
  snapshot v1 by o {
    subject s: E {
      pair = (42, true);
      f1 = fn(x: Z) => x + 1;
      f0 = fn() => 7;
      q = 4/2;
    }
  }
}
"#;
    let law_src = r#"law FmtL using FmtS {
  view helper(x: Z): Q = 0/1 + 1;
  invariant required check_q(e: E) {
    let r = 0/1 in let x = e.q in r + x == e.q
  }
}
"#;
    let at1 = format_schema_file(
        &parse_schema_file(&SourceFile::new(0, "a.atoms", sch_src.into())).unwrap(),
    );
    let lw1 =
        format_law_file(&parse_law_file(&SourceFile::new(1, "a.law", law_src.into())).unwrap());
    let mp1 = format_archmap_file(
        &parse_archmap_file(&SourceFile::new(2, "a.archmap", map_src.into())).unwrap(),
    );
    assert!(mp1.contains("fn() => 7"));
    assert!(mp1.contains("q = 2/1;"));
    assert!(lw1.contains("0/1"));
    check_inline(&at1, &lw1, &mp1).unwrap();

    // #2: ws_dir vs root_dir separation (both relative `../repo` and absolute root)
    let dir = TempDir::new("ws_root_sep");
    dir.write("repo/src/mod.rs", "fn anchor_here() {}\n");
    dir.write(
        "meta/archsig.workspace",
        "workspace Sep {\n  root \"../repo\";\n  schemas [\"s.atoms\"];\n  laws [\"l.law\"];\n  maps [\"m.archmap\"];\n}\n",
    );
    dir.write(
        "meta/s.atoms",
        "schema S version 1 { entity E \"e\" { v: Z \"v\"; } }\n",
    );
    dir.write(
        "meta/l.law",
        "law L using S { invariant required p(e: E) { e.v >= 0 } }\n",
    );
    dir.write(
        "meta/m.archmap",
        "archmap M using S {\n  origin o observed via static_analysis @ \"src/mod.rs:1-1\";\n  snapshot v1 by o { subject e1: E { v = 1; } }\n}\n",
    );
    let ws_rel = dir.path.join("meta/archsig.workspace");
    let b_sep = load_workspace(&ws_rel).unwrap();
    assert!(check_lock(&ws_rel, &b_sep).is_ok());

    // Absolute root path also accepted and resolved for anchors
    let abs_repo = dir.path.join("repo");
    dir.write(
        "meta_abs/archsig.workspace",
        &format!(
            "workspace SepAbs {{\n  root \"{}\";\n  schemas [\"s.atoms\"];\n  laws [\"l.law\"];\n  maps [\"m.archmap\"];\n}}\n",
            abs_repo.display()
        ),
    );
    dir.write(
        "meta_abs/s.atoms",
        "schema S version 1 { entity E \"e\" { v: Z \"v\"; } }\n",
    );
    dir.write(
        "meta_abs/l.law",
        "law L using S { invariant required p(e: E) { e.v >= 0 } }\n",
    );
    dir.write(
        "meta_abs/m.archmap",
        "archmap M using S {\n  origin o observed via static_analysis @ \"src/mod.rs:1-1\";\n  snapshot v1 by o { subject e1: E { v = 1; } }\n}\n",
    );
    let ws_abs = dir.path.join("meta_abs/archsig.workspace");
    update_lock_safe(&ws_abs).unwrap();
    verify_locked(&ws_abs, &load_workspace(&ws_abs).unwrap()).unwrap();

    // #3: relocate / rehash --anchor / record succeed even when ANOTHER locked anchor's file is missing
    let dir3 = TempDir::new("partial_missing");
    dir3.write("src/a.rs", "fn a_unique() {}\n");
    dir3.write("src/b.rs", "fn b_exists_first() {}\n");
    dir3.write(
        "archsig.workspace",
        "workspace Pm {\n  root \".\";\n  schemas [\"s.atoms\"];\n  laws [\"l.law\"];\n  maps [\"m.archmap\"];\n}\n",
    );
    dir3.write(
        "s.atoms",
        "schema S version 1 { entity E \"e\" { v: Z \"v\"; } }\n",
    );
    dir3.write("l.law", "law L using S {}\n");
    dir3.write(
        "m.archmap",
        r#"archmap M using S {
  origin oa observed via static_analysis @ "src/a.rs:1-1";
  origin ob observed via static_analysis @ "src/b.rs:1-1";
  snapshot v1 by oa { subject e1: E { v = 1; } }
}
"#,
    );
    let ws3 = dir3.path.join("archsig.workspace");
    update_lock_safe(&ws3).unwrap();
    fs::remove_file(dir3.path.join("src/b.rs")).unwrap();
    dir3.write("src/a.rs", "// shifted\nfn a_unique() {}\n");
    let rel3 = relocate_lock(&ws3).unwrap();
    assert_eq!(rel3.relocated.len(), 1);
    dir3.write("src/a.rs", "// shifted\nfn a_modified() {}\n");
    rehash_lock(&ws3, Some("src/a.rs:2-2")).unwrap();

    // #4: same-snapshot subject + remove subject must not panic
    let rm_map = r#"archmap M using S {
  origin o specification via human_adopted note "spec";
  snapshot v1 by o {
    subject s1: E { v = 1; }
    remove subject s1;
  }
}
"#;
    assert!(
        check_inline(
            "schema S version 1 { entity E \"e\" { v: Z \"v\"; } }",
            "law L using S {}",
            rm_map
        )
        .is_ok()
    );

    // #5: zero-arg QualDecl self-recursion rejected
    let q_rec = r#"law L using S {
  view loop_v(): Z = L.loop_v;
}
"#;
    assert_eq!(
        check_inline(
            "schema S version 1 { entity E \"e\" { v: Z \"v\"; } }",
            q_rec,
            "archmap M using S {}"
        )
        .unwrap_err()
        .code,
        "non_structural_view_recursion"
    );

    // #6: Owned<Entry, self> rejects entry owned by another account (same snapshot and cross-snapshot)
    let own_schema = r#"schema OwnS version 1 {
  entity Account "acc" { entries: Set<Owned<Entry, self>> "entries"; }
  entity Entry owned by acc: Account "entry" { v: Z "v"; }
}
"#;
    let bad_own_map = r#"archmap OwnM using OwnS {
  origin o specification via human_adopted note "spec";
  snapshot v1 by o {
    subject acc1: Account { entries = { e2 }; }
    subject acc2: Account { entries = { e2 }; }
    subject e2: Entry owned by acc2 { v = 1; }
  }
}
"#;
    assert_eq!(
        check_inline(own_schema, "law L using OwnS {}", bad_own_map)
            .unwrap_err()
            .code,
        "owner_mismatch"
    );

    // #7: match arm with wrong-type constructor reports unknown_constructor/type_mismatch, not unreachable_match_arm
    let m_schema = r#"schema MS version 1 {
  data AB { A "a"; B "b"; }
  data Other { C "c"; }
}
"#;
    let bad_match_law = r#"law ML using MS {
  view f(x: AB): Z = match x {
    A => 1;
    C => 2;
  };
}
"#;
    let merr = check_inline(m_schema, bad_match_law, "archmap MM using MS {}").unwrap_err();
    assert_ne!(merr.code, "unreachable_match_arm");

    // #8: trailing LF does not create phantom line
    let sf_lf = SourceFile::new(0, "f.rs", "a\nb\n".into());
    assert_eq!(sf_lf.line_count(), 2);
    assert!(sf_lf.line_range_byte_span(1, 2).is_ok());
    assert!(sf_lf.line_range_byte_span(3, 3).is_err());

    // #9: `expose` with only `optional_reads` (0 `reads`) MUST fail with `empty_expose` (`law.md §2.2`)
    let exp_schema = r#"schema ExpS version 1 { entity E "e" { a: Q "a"; } }"#;
    let opt_only_law = r#"law OptOnlyLaw using ExpS {
  expose opt_only(e: E) {
    optional_reads e.a cost 1;
  }
}"#;
    let opt_err =
        check_inline(exp_schema, opt_only_law, "archmap OptOnlyMap using ExpS {}").unwrap_err();
    assert_eq!(opt_err.code, "empty_expose");
}
