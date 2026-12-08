use archsig_common::test_support::TempDir;
use archsig_lang::ast::archmap::{CompleteDecl, SourceAnchor};
use archsig_lang::ast::types::TypeRef;
use archsig_lang::check::check_bundle;
use archsig_lang::check::load_workspace;
use archsig_lang::error::{LangError, LangExitKind};
use archsig_lang::fmt::archmap::format_archmap_file;
use archsig_lang::lock::{
    AnchorStatus, check_lock, relocate_lock, update_lock_safe, verify_locked,
};
use archsig_lang::parser::archmap::parse_archmap_file;
use archsig_lang::parser::law::parse_law_file;
use archsig_lang::parser::schema::parse_schema_file;
use archsig_lang::parser::workspace::parse_workspace_file;
use archsig_lang::record::{RecordAction, RecordRequest, record_fact};
use archsig_lang::span::{SourceFile, Span};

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
    let p_ws = parse_workspace_file(&f0)?;
    let p_sch = parse_schema_file(&f1)?;
    let p_law = parse_law_file(&f2)?;
    let p_map = parse_archmap_file(&f3)?;
    check_bundle(
        vec![f0, f1, f2, f3],
        &p_ws,
        &[p_sch],
        &[p_law],
        &[p_map],
        None,
    )
}

#[test]
fn complete_decl_parse_fmt_extends_remove_and_contextual_keyword() {
    let sch = r#"
schema Org version 1 {
  entity Dept "部門" {
    complete: Z "完了数";
  }
  entity Member "社員" {
    dept: Ref<Dept> "所属部門";
    budget: Z "予算";
  }
}
"#;
    let law = r#"
law Rules using Org {
  invariant required ok(m: Member) { m.budget >= 0 }
}
"#;
    let map = r#"
archmap Obs using Org {
  origin complete observed via static_analysis @ "src/a.rs:1-3";
  snapshot v1 by complete {
    subject d1: Dept { complete = 1; }
    subject m1: Member { dept = d1; budget = 10; }
    complete Member by complete @ "src/a.rs:1-3";
    complete Member where dept == d1 by complete @ "src/a.rs:1-3";
  }
  snapshot v2 extends v1 by complete {
    remove complete Member;
  }
}
"#;
    // パース & フォーマット冪等性（文脈キーワード `complete` はフィールド/origin 名とも非衝突）
    let sf = SourceFile::new(0, "a.archmap", map.to_owned());
    let ast1 = parse_archmap_file(&sf).expect("parse archmap");
    let formatted1 = format_archmap_file(&ast1);
    let sf2 = SourceFile::new(0, "a.archmap", formatted1.clone());
    let ast2 = parse_archmap_file(&sf2).expect("re-parse formatted archmap");
    let formatted2 = format_archmap_file(&ast2);
    assert_eq!(formatted1, formatted2);
    assert!(formatted1.contains("complete Member by complete @ \"src/a.rs:1-3\";"));
    assert!(
        formatted1.contains("complete Member where dept == d1 by complete @ \"src/a.rs:1-3\";")
    );
    assert!(formatted1.contains("remove complete Member;"));

    let checked = check_inline(sch, law, map).expect("check complete bundle");
    let v1 = &checked.archmap.snapshots["v1"];
    assert_eq!(v1.completes.len(), 2);
    assert_eq!(v1.completes[0].type_qname, "Org.Member");
    assert!(v1.completes[0].filter.is_none());
    assert_eq!(
        v1.completes[1].filter,
        Some(("dept".to_owned(), "d1".to_owned()))
    );

    // v2 removes unfiltered complete while preserving filtered complete from v1
    let v2 = &checked.archmap.snapshots["v2"];
    assert_eq!(v2.completes.len(), 1);
    assert!(v2.completes[0].filter.is_some());
}

#[test]
fn complete_decl_rejects_invalid_targets_origins_and_filters() {
    let sch = r#"
schema Org version 1 {
  entity Dept "部門" { name: Str "名"; }
  entity Member "社員" { dept: Ref<Dept> "部門"; age: Z "歳"; }
}
"#;
    let law = "law L using Org {}\n";

    // 1. Unknown type
    let bad_type = r#"
archmap M using Org {
  origin o observed via static_analysis @ "a.rs:1";
  snapshot s by o { complete Unknown by o @ "a.rs:1"; }
}
"#;
    assert!(check_inline(sch, law, bad_type).is_err());

    // 2. Non-entity filter field
    let bad_field = r#"
archmap M using Org {
  origin o observed via static_analysis @ "a.rs:1";
  snapshot s by o {
    subject d1: Dept { name = "x"; }
    complete Member where age == d1 by o @ "a.rs:1";
  }
}
"#;
    assert!(check_inline(sch, law, bad_field).is_err());

    // 3. Unknown filter target subject
    let bad_subj = r#"
archmap M using Org {
  origin o observed via static_analysis @ "a.rs:1";
  snapshot s by o {
    complete Member where dept == missing_d by o @ "a.rs:1";
  }
}
"#;
    assert!(check_inline(sch, law, bad_subj).is_err());

    // 4. Proposed origin in observed snapshot rejected
    let bad_mode = r#"
archmap M using Org {
  origin o observed via static_analysis @ "a.rs:1";
  origin p proposed via llm_candidate @ "a.rs:1";
  snapshot s by o { complete Member by p @ "a.rs:1"; }
}
"#;
    assert!(check_inline(sch, law, bad_mode).is_err());
}

#[test]
fn complete_decl_record_and_lock_freshness_relocate() {
    let dir = TempDir::try_new("complete_lock").unwrap();
    let ws_path = dir.path.join("archsig.workspace");
    dir.write(
        "src/dom.rs",
        "pub struct A {}\npub struct B {}\npub struct C {}\n",
    );
    dir.write(
        "archsig.workspace",
        "workspace W {\n  root \".\";\n  schemas [\"s.atoms\"];\n  laws [\"l.law\"];\n  maps [\"m.archmap\"];\n}\n",
    );
    dir.write(
        "s.atoms",
        "schema S version 1 {\n  entity Item \"item\" {\n    owner: Z \"owner\";\n    val: Z \"val\";\n  }\n}\n",
    );
    dir.write("l.law", "law L using S {}\n");
    dir.write(
        "m.archmap",
        "archmap M using S {\n  origin sa observed via static_analysis @ \"src/dom.rs:1-3\";\n  snapshot v1 by sa {\n    subject i1: Item { owner = 1; val = 1; }\n  }\n}\n",
    );

    update_lock_safe(&ws_path).expect("initial lock");

    // `record_fact` with `AddComplete` (twice -> idempotent upsert)
    for _ in 0..2 {
        let req = RecordRequest {
            module_name: "M".to_owned(),
            new_origin: None,
            action: Some(RecordAction::AddComplete {
                snapshot_id: "v1".to_owned(),
                complete: CompleteDecl {
                    ty: TypeRef {
                        segments: vec!["Item".to_owned()],
                        span: Span::new(0, 0, 0),
                    },
                    filter_field: None,
                    filter_subject: None,
                    by_origin: "sa".to_owned(),
                    anchor: Some(SourceAnchor {
                        raw: "src/dom.rs:2-2".to_owned(),
                        path: "src/dom.rs".to_owned(),
                        line_start: Some(2),
                        line_end: Some(2),
                        span: Span::new(0, 0, 0),
                    }),
                    span: Span::new(0, 0, 0),
                },
            }),
        };
        record_fact(&ws_path, "m.archmap", req).expect("record AddComplete");
    }

    let b1 = load_workspace(&ws_path).unwrap();
    assert_eq!(b1.archmap.snapshots["v1"].completes.len(), 1);
    verify_locked(&ws_path, &b1).expect("locked fresh right after record");
    assert!(check_lock(&ws_path, &b1).unwrap().is_all_fresh());

    // Shift lines in `src/dom.rs` -> lock detects freshness drift on complete anchor & relocate recovers
    dir.write(
        "src/dom.rs",
        "// moved\npub struct A {}\npub struct B {}\npub struct C {}\n",
    );
    let b2 = load_workspace(&ws_path).unwrap();
    assert_eq!(verify_locked(&ws_path, &b2).unwrap_err().code, "lock_stale");
    assert_eq!(
        update_lock_safe(&ws_path).unwrap_err().exit,
        LangExitKind::Refuted
    );
    let drift_rep = check_lock(&ws_path, &b2).unwrap();
    assert!(drift_rep.anchors.iter().any(|c| matches!(
        c.status,
        AnchorStatus::LineShifted {
            new_start_line: 3,
            new_end_line: 3,
            ..
        }
    )));

    let rel_res = relocate_lock(&ws_path).unwrap();
    assert!(!rel_res.relocated.is_empty());
    let b3 = load_workspace(&ws_path).unwrap();
    verify_locked(&ws_path, &b3).expect("fresh again after relocate");
}
