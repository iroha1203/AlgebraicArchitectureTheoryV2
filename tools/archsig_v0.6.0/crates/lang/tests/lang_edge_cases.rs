use archsig_lang::check::{check_bundle, load_workspace};
use archsig_lang::error::{LangError, LangExitKind};
use archsig_lang::fmt::law::format_law_file;
use archsig_lang::lock::{check_lock, relocate_lock, update_lock_safe};
use archsig_lang::parser::archmap::parse_archmap_file;
use archsig_lang::parser::law::parse_law_file;
use archsig_lang::parser::schema::parse_schema_file;
use archsig_lang::parser::workspace::parse_workspace_file;
use archsig_lang::span::SourceFile;
use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

static EDGE_COUNTER: AtomicU64 = AtomicU64::new(1);

struct TempDir {
    path: PathBuf,
}

impl TempDir {
    fn new(prefix: &str) -> Self {
        let id = EDGE_COUNTER.fetch_add(1, Ordering::Relaxed);
        let p = std::env::temp_dir().join(format!(
            "archsig_lang_edge_{prefix}_{}_{id}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&p);
        fs::create_dir_all(&p).expect("create temp dir");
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

fn check_inline(
    schema: &str,
    law: &str,
    archmap: &str,
) -> Result<archsig_lang::check::CheckedBundle, LangError> {
    let ws = "workspace Edge {\n  root \".\";\n  schemas [\"a.atoms\"];\n  laws [\"a.law\"];\n  maps [\"a.archmap\"];\n}\n";
    let f0 = SourceFile::new(0, "archsig.workspace", ws.to_owned());
    let f1 = SourceFile::new(1, "a.atoms", schema.to_owned());
    let f2 = SourceFile::new(2, "a.law", law.to_owned());
    let f3 = SourceFile::new(3, "a.archmap", archmap.to_owned());
    let w = parse_workspace_file(&f0)?;
    let s = parse_schema_file(&f1)?;
    let l = parse_law_file(&f2)?;
    let m = parse_archmap_file(&f3)?;
    check_bundle(vec![f0, f1, f2, f3], &w, &[s], &[l], &[m], None)
}

#[test]
fn f1_expr_formatter_precedence_let_in_and_nested_tuple_roundtrip() {
    let schema = r#"schema F1 version 1 {
  entity E "e" {
    x: Z "int";
    t: ((Z, Z), Z) "nested tuple";
  }
}
"#;
    let law = r#"law L1 using F1 {
  view pow_neg(x: Z): Z = -(x^2);
  view neg_pow(x: Z): Z = (-x)^2;
  view bare_in(s: Set<Z>): Bool = let flag = (1 in s) in flag;
  view nested_tuple(t: ((Z, Z), Z)): Z = (t.0).1;
}
"#;
    let ast1 = parse_law_file(&SourceFile::new(0, "f1.law", law.to_owned())).unwrap();
    let fmt1 = format_law_file(&ast1);
    assert!(fmt1.contains("-(x^2)"));
    assert!(fmt1.contains("let flag = (1 in s) in flag"));
    assert!(fmt1.contains("(t.0).1"));

    let ast2 = parse_law_file(&SourceFile::new(0, "f1.law", fmt1.clone())).unwrap();
    let fmt2 = format_law_file(&ast2);
    assert_eq!(fmt1, fmt2, "formatted law must be idempotent");
    check_inline(schema, &fmt1, "archmap M1 using F1 {}").unwrap();
}

#[test]
fn f2_interpretation_branch_binds_owned_param_owners() {
    let schema = r#"schema F2 version 1 {
  entity Account "acc" {
    entries: Set<Owned<Entry, self>> "entries";
  }
  entity Entry owned by acc: Account "entry" {
    delta: Z "delta";
  }
}
"#;
    let archmap = r#"archmap M2 using F2 {
  origin o specification via human_adopted note "spec";
  snapshot v1 by o {
    subject acc1: Account { entries = { e1 }; }
    subject e1: Entry owned by acc1 { delta = 5; }
  }
  interpretation it on v1 {
    branch b(acc: Account, e: Owned<Entry, acc>) where e.delta > 0 by o {
      e1.delta = 10;
    }
  }
}
"#;
    check_inline(schema, "law L2 using F2 {}", archmap).unwrap();
}

#[test]
fn f3_and_f5_relocate_rejects_schema_drift_and_orphan_schema() {
    let dir = TempDir::new("f3_relocate_schema");
    dir.write(
        "archsig.workspace",
        "workspace F3 {\n  root \".\";\n  schemas [\"s.atoms\"];\n  laws [\"l.law\"];\n  maps [\"m.archmap\"];\n}\n",
    );
    dir.write(
        "s.atoms",
        "schema S version 1 { entity E \"e\" { v: Z \"v\"; } }\n",
    );
    dir.write("l.law", "law L using S {}\n");
    dir.write("src/a.rs", "fn anchor_line() {}\n");
    dir.write(
        "m.archmap",
        "archmap M using S {\n  origin o observed via static_analysis @ \"src/a.rs:1-1\";\n  snapshot v1 by o { subject e1: E { v = 1; } }\n}\n",
    );
    let ws = dir.path.join("archsig.workspace");
    update_lock_safe(&ws).unwrap();
    let lock_before = fs::read_to_string(dir.path.join("archsig.lock")).unwrap();

    // Drift schema without rehash -> relocate must refuse without touching archsig.lock
    dir.write(
        "s.atoms",
        "schema S version 1 { entity E \"changed\" { v: Z \"v\"; } }\n",
    );
    dir.write("src/a.rs", "// moved\nfn anchor_line() {}\n");
    let err = relocate_lock(&ws).unwrap_err();
    assert_eq!(err.code, "lock_schema_mismatch");
    assert_eq!(err.exit, LangExitKind::Refuted);
    assert_eq!(
        fs::read_to_string(dir.path.join("archsig.lock")).unwrap(),
        lock_before
    );

    // Orphan schema in lock must also be detected in schema_mismatches
    let with_orphan = format!(
        "{}\n",
        lock_before.replacen(
            "  source",
            "  schema Orphan version 1 digest \"sha256:0000000000000000000000000000000000000000000000000000000000000000\";\n\n  source",
            1
        )
    );
    dir.write(
        "s.atoms",
        "schema S version 1 { entity E \"e\" { v: Z \"v\"; } }\n",
    );
    dir.write("archsig.lock", &with_orphan);
    let rep = check_lock(&ws, &load_workspace(&ws).unwrap()).unwrap();
    assert!(rep.schema_mismatches.contains(&"Orphan".to_owned()));
}

#[test]
fn f4_and_f5_owned_missing_keys_anchor_drive_use_alias_and_ws_order() {
    // F-4: extends adding e2 owned by acc2 must NOT mark e2 missing on acc1's Owned<Entry, self> map
    let schema = r#"schema F4 version 1 {
  entity Account "acc" {
    scores: Map<Owned<Entry, self>, Z> "scores";
  }
  entity Entry owned by acc: Account "entry" {
    v: Z "v";
  }
}
"#;
    let map = r#"archmap M4 using F4 {
  origin o specification via human_adopted note "spec";
  snapshot v1 by o {
    subject acc1: Account { scores = map {}; }
    subject acc2: Account { scores = map {}; }
  }
  snapshot v2 extends v1 by o {
    subject e2: Entry owned by acc2 { v = 1; }
  }
}
"#;
    let checked = check_inline(schema, "law L4 using F4 {}", map).unwrap();
    let v2 = &checked.archmap.snapshots["v2"];
    assert!(!v2.subjects["acc1"].missing_map_keys.contains_key("scores"));
    assert!(
        v2.subjects["acc2"]
            .missing_map_keys
            .get("scores")
            .is_some_and(|s| s.contains("e2"))
    );

    // F-5.2: Windows drive path anchor rejected
    let win_anc =
        "archmap W using F4 {\n  origin o observed via static_analysis @ \"C:/src/a.rs:1-1\";\n}\n";
    assert_eq!(
        parse_archmap_file(&SourceFile::new(0, "w.archmap", win_anc.into()))
            .unwrap_err()
            .code,
        "invalid_source_anchor"
    );

    // F-5.3: law `use A; use B as A;` alias vs target collision rejected
    let bad_law = r#"
law A using F4 {}
law B using F4 {}
law C using F4 {
  use A;
  use B as A;
}
"#;
    assert_eq!(
        check_inline(schema, bad_law, "archmap M using F4 {}")
            .unwrap_err()
            .code,
        "duplicate_law_alias"
    );

    // F-5.4: workspace `root` out-of-order after `schemas` rejected
    let bad_ws = "workspace W {\n  schemas [\"s.atoms\"];\n  root \".\";\n  laws [\"l.law\"];\n  maps [\"m.archmap\"];\n}\n";
    assert_eq!(
        parse_workspace_file(&SourceFile::new(0, "w", bad_ws.into()))
            .unwrap_err()
            .code,
        "syntax_error"
    );
}

#[test]
fn round3_f1_owned_owner_rebind_and_alpha_subst_in_law() {
    let schema = r#"schema OwnLaw version 1 {
  entity Account "acc" {
    entries: Set<Owned<Entry, self>> "entries";
    weights: Map<Owned<Entry, self>, Z> "weights";
  }
  entity Entry owned by acc: Account "entry" {
    prev: Option<Owned<Entry, acc>> "prev";
    v: Z "v";
  }
}
"#;
    let law_ok = r#"law L using OwnLaw {
  view same_owner_entries(a: Account): Set<Owned<Entry, a>> = a.entries;
  view helper(acc: Account, e: Owned<Entry, acc>): Option<Owned<Entry, acc>> = e.prev;
  invariant required owner_access(my_acc: Account, my_e: Owned<Entry, my_acc>) {
    (my_e in same_owner_entries(my_acc)) and
    (helper(my_acc, my_e) == my_e.prev) and
    (my_acc.weights[my_e] >= 0)
  }
  operation bump(a: Account, e: Owned<Entry, a>) {
    a.weights' = a.weights;
  }
}
"#;
    check_inline(schema, law_ok, "archmap M using OwnLaw {}").unwrap();

    // Mismatched owner across alpha-substituted view params must fail typecheck
    let law_bad = r#"law LBad using OwnLaw {
  view helper(acc: Account, e: Owned<Entry, acc>): Z = e.v;
  invariant required mismatch(a1: Account, a2: Account, e2: Owned<Entry, a2>) {
    helper(a1, e2) == 0
  }
}
"#;
    assert_eq!(
        check_inline(schema, law_bad, "archmap M using OwnLaw {}")
            .unwrap_err()
            .code,
        "type_mismatch"
    );
}

#[test]
fn round3_f2_let_in_roundtrip_idempotence() {
    let f = |src: &str| {
        let ast1 = parse_law_file(&SourceFile::new(0, "t.law", src.into())).unwrap();
        let out1 = format_law_file(&ast1);
        let ast2 = parse_law_file(&SourceFile::new(0, "t2.law", out1.clone())).unwrap();
        let out2 = format_law_file(&ast2);
        assert_eq!(out1, out2, "non-idempotent fmt for:\n{src}\nout1:\n{out1}");
        out1
    };
    let s1 = f(
        "law L using S {\n  invariant required p(s: Set<Z>, x: Z) { let flag = (if 1 in s then true else false) in flag }\n}\n",
    );
    assert!(s1.contains("let flag = (if 1 in s then true else false) in flag"));
    let s2 = f(
        "law L using S {\n  view f(b: Bool): Z = 0;\n  invariant required p(s: Set<Z>) { let x = f(1 in s) in x == 0 }\n}\n",
    );
    assert!(s2.contains("let x = f(1 in s) in x == 0"));
    let s3 = f(
        "law L using S {\n  invariant required p(s: Set<Z>) { let y = some(1 in s) in y == some(true) }\n}\n",
    );
    assert!(s3.contains("let y = some(1 in s) in y == some(true)"));
}

#[test]
fn round3_f3_candidate_transport_remove_order_and_fix_preserve_targets() {
    let schema = r#"schema F3 version 1 {
  entity Node "n" {
    next: Option<Ref<Node>> "next";
  }
}
"#;
    // Inherited candidate `@v1/b` must transport to `@v2/b`, and same-snapshot subject->candidate->remove must pass
    let map_ok = r#"archmap M using F3 {
  origin o specification via human_adopted note "spec";
  origin p proposed via static_analysis @ "src/a.rs:1-1";
  snapshot v1 by o {
    subject a: Node {}
    subject b: Node {}
    candidate a.next = some(@v1/b) by p;
  }
  snapshot v2 extends v1 by o {
    subject s1: Node {}
    candidate s1.next = some(s1) by p;
    remove subject s1;
  }
}
"#;
    let checked = check_inline(schema, "law L using F3 {}", map_ok).unwrap();
    let v2 = &checked.archmap.snapshots["v2"];
    assert!(!v2.subjects.contains_key("s1"));
    assert_eq!(v2.candidates.len(), 1);
    let archsig_lang::ast::archmap::ValueExprKind::Some(inner) = &v2.candidates[0].value.kind
    else {
        panic!("expected candidate Option::Some");
    };
    assert!(matches!(
        &inner.kind,
        archsig_lang::ast::archmap::ValueExprKind::SnapRef { snapshot, subject }
            if snapshot == "v2" && subject == "b"
    ));

    // `remove subject` BEFORE `candidate` must fail
    let map_bad = r#"archmap M using F3 {
  origin o specification via human_adopted note "spec";
  origin p proposed via static_analysis @ "src/a.rs:1-1";
  snapshot v1 by o {
    subject s1: Node {}
  }
  snapshot v2 extends v1 by o {
    remove subject s1;
    candidate s1.next = some(s1) by p;
  }
}
"#;
    assert_eq!(
        check_inline(schema, "law L using F3 {}", map_bad)
            .unwrap_err()
            .code,
        "unknown_subject"
    );

    // `fix` and `preserve` must reject operation/change/migration
    for (clause, expected) in [
        ("change bad(n: Node) { fix op; }", "invalid_fix_target"),
        (
            "correspondence bad(l: Node -> r: Node) { preserve ch; }",
            "invalid_preserve_target",
        ),
        (
            "correspondence bad(l: Node -> r: Node) { preserve mig; }",
            "invalid_preserve_target",
        ),
    ] {
        let bad_law = format!(
            r#"law L using F3 {{
  operation op(n: Node) {{ n.next' = none; }}
  change ch(n: Node) {{ allow n.next = none; }}
  migration mig() {{ max_steps 2; }}
  {clause}
}}
"#
        );
        assert_eq!(
            check_inline(schema, &bad_law, "archmap M using F3 {}")
                .unwrap_err()
                .code,
            expected
        );
    }
}

#[test]
fn b1_quant_expr_dot_boundary_and_fmt_roundtrip() {
    let schema = r#"schema QuantS version 1 {
  entity Account "acc" {
    entries: Set<Owned<Entry, self>> "entries";
  }
  entity Entry owned by acc: Account "entry" {
    v: Z "v";
  }
}
"#;
    let roundtrip = |body: &str| -> String {
        let src = format!(
            "law L using QuantS {{\n  invariant required q(acc: Account, s: Set<Z>, s1: Set<Z>, s2: Set<Z>, t: Set<Z>, c: Bool) {{\n    {body}\n  }}\n}}\n"
        );
        let ast1 = parse_law_file(&SourceFile::new(0, "q.law", src.clone())).unwrap();
        let fmt1 = format_law_file(&ast1);
        let ast2 = parse_law_file(&SourceFile::new(0, "q2.law", fmt1.clone())).unwrap();
        let fmt2 = format_law_file(&ast2);
        assert_eq!(fmt1, fmt2, "non-idempotent fmt for:\n{src}\nfmt1:\n{fmt1}");
        check_inline(schema, &fmt1, "archmap M using QuantS {}").unwrap();
        fmt1
    };

    assert!(roundtrip("forall x in s. x > 0").contains("forall x in s. x > 0"));
    assert!(
        roundtrip("forall e in acc.entries. e.v > 0").contains("forall e in acc.entries. e.v > 0")
    );
    assert!(roundtrip("exists x in s. (x > 0)").contains("exists x in s. x > 0"));
    assert!(roundtrip("forall x in s. not (x == 0)").contains("forall x in s. not (x == 0)"));
    assert!(roundtrip("forall x in s.x > 0").contains("forall x in s. x > 0"));
    roundtrip("forall x in (if c then s1 else s2). x > 0");
    roundtrip("forall x in s. forall y in t. x == y");
}

#[test]
fn b2_owned_non_var_anon_and_bare_arrow_isolation() {
    let schema = r#"schema OwnIso version 1 {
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
    let assert_rejected = |inv_body: &str| {
        let law = format!(
            r#"law L using OwnIso {{
  view same(acc: Account): Set<Owned<Entry, acc>> = acc.entries;
  view helper(acc: Account, e: Owned<Entry, acc>): Z = e.v;
  invariant required p(
    c: Bool, c1: Bool, c2: Bool,
    acc: Account, a1: Account, a2: Account, a3: Account, a4: Account,
    e_of_acc: Owned<Entry, acc>,
    tr: Transfer, tr1: Transfer, tr2: Transfer
  ) {{
    {inv_body}
  }}
}}
"#
        );
        let err = check_inline(schema, &law, "archmap M using OwnIso {}").unwrap_err();
        assert!(
            matches!(err.code.as_str(), "type_mismatch" | "coeff_domain_mismatch"),
            "expected type/domain mismatch for `{inv_body}`, got {err:?}"
        );
    };

    assert_rejected("same(if c then a1 else a2) == acc.entries");
    assert_rejected("same(if c1 then a1 else a2) == same(if c2 then a3 else a4)");
    assert_rejected("helper(if c then a1 else a2, e_of_acc) == 0");
    assert_rejected("(if c1 then a1 else a2).entries == (if c2 then a3 else a4).entries");
    assert_rejected("owned<Entry>(if c1 then a1 else a2) == owned<Entry>(if c2 then a3 else a4)");
    assert_rejected("tr.from in acc.entries");
    assert_rejected("tr1.from == tr2.from");

    let law_ok = r#"law LOk using OwnIso {
  invariant required ok(my_acc: Account, tr: Transfer, owned_tr: Owned<Transfer, my_acc>) {
    (tr.from != tr.to) and (owned_tr.from in my_acc.entries) and (owned_tr.to in my_acc.entries)
  }
}
"#;
    check_inline(schema, law_ok, "archmap M using OwnIso {}").unwrap();

    // Note 3: duplicate bridge IDs rejected
    let dup_bridge = r#"law LDupBridge using OwnIso {
  migration m() {
    phase p1;
    phase p2;
    bridge b between p1 and p2;
    bridge b between p2 and p1;
  }
}
"#;
    assert_eq!(
        check_inline(schema, dup_bridge, "archmap M using OwnIso {}")
            .unwrap_err()
            .code,
        "duplicate_bridge"
    );
}

#[test]
fn round5_owned_binder_escape_and_branch_isolation() {
    let schema = r#"schema BindIso version 1 {
  entity Account "acc" {
    entries: Set<Owned<Entry, self>> "entries";
  }
  entity Entry owned by acc: Account "entry" {
    prev: Option<Owned<Entry, acc>> "prev";
    v: Z "v";
  }
  arrow Transfer owned by acc: Account "tr" {
    from: Entry;
    to: Entry;
    amount: Z "amt";
  }
}
"#;
    // B-NEW-1: local binders in let / list comp / set comp / match must not escape with raw binder name
    for bad_expr in [
        "(let a = a1 in a.entries) == (let a = a2 in a.entries)",
        "[a.entries | a in [a1]] == [a.entries | a in [a2]]",
        "{a.entries | a in {a1}} == {a.entries | a in {a2}}",
        "(match opt1 { some(a) => a.entries; none => {}; }) == (match opt2 { some(a) => a.entries; none => {}; })",
        "(let e = r1 in e.prev) == (let e = r2 in e.prev)",
        "(let tr = tr1 in tr.from) == (let tr = tr2 in tr.from)",
        "[e.prev | e in [r1]] == [e.prev | e in [r2]]",
        "{e.prev | e in {r1}} == {e.prev | e in {r2}}",
        "(match opt_e1 { some(e) => e.prev; none => none; }) == (match opt_e2 { some(e) => e.prev; none => none; })",
        "(match pair { (some(e), none) => e.prev; (none, some(e)) => e.prev; (some(e), some(e2)) => e.prev; (none, none) => none; }) == none",
    ] {
        let bad_law = format!(
            r#"law L using BindIso {{
  invariant required p(
    a1: Account, a2: Account, opt1: Option<Account>, opt2: Option<Account>,
    r1: Ref<Entry>, r2: Ref<Entry>, opt_e1: Option<Ref<Entry>>, opt_e2: Option<Ref<Entry>>,
    pair: (Option<Ref<Entry>>, Option<Ref<Entry>>),
    tr1: Transfer, tr2: Transfer
  ) {{
    {bad_expr}
  }}
}}
"#
        );
        let err = check_inline(schema, &bad_law, "archmap M using BindIso {}").unwrap_err();
        assert!(
            matches!(err.code.as_str(), "type_mismatch" | "coeff_domain_mismatch"),
            "expected type/domain mismatch for `{bad_expr}`, got {err:?}"
        );
    }

    // B-NEW-2: schema `owned by acc: Account` and `self` must not be captured by branch params
    for (param_acc, assign) in [
        ("acc", "e1.prev = some(e);"),
        ("a", "e1.prev = some(e);"),
        ("acc", "tr1.from = e;"),
        ("a", "tr1.from = e;"),
        ("acc", "acc1.entries = { e };"),
        ("acc1", "acc1.entries = { e };"),
        ("acc", "e1.prev = (if true then some(e) else none);"),
    ] {
        let bad_map = format!(
            r#"archmap M using BindIso {{
  origin o specification via human_adopted note "spec";
  snapshot v1 by o {{
    subject acc1: Account {{ entries = {{ e1 }}; }}
    subject e1: Entry owned by acc1 {{ prev = none; v = 1; }}
    subject tr1: Transfer owned by acc1 {{ from = e1; to = e1; amount = 1; }}
  }}
  interpretation it on v1 {{
    branch b({param_acc}: Account, e: Owned<Entry, {param_acc}>) by o {{
      {assign}
    }}
  }}
}}
"#
        );
        assert_eq!(
            check_inline(schema, "law L using BindIso {}", &bad_map)
                .unwrap_err()
                .code,
            "type_mismatch",
            "expected type_mismatch for param `{param_acc}` and `{assign}`"
        );
    }
}
