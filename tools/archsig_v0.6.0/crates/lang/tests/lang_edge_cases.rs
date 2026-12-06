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
