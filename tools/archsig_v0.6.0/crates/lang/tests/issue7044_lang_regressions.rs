//! Issue #7044 回帰テスト: `.` アンカー拒否、`lock` `:file`/排他/部分 relocate 重複統合、`record` digest更新/Remove後の再登録、`max_file_bytes` 伝播。

use archsig_common::fs::WriteLockGuard as CommonWriteLockGuard;
use archsig_common::test_support::TempDir;
use archsig_lang::ast::archmap::{
    OriginKind, OriginMode, RemoveDecl, SubjectDecl, ValueExpr, ValueExprKind,
};
use archsig_lang::ast::types::TypeRef;
use archsig_lang::error::LangExitKind;
use archsig_lang::lexer::lex_source;
use archsig_lang::lock::{
    parse_lock_path, rehash_lock_with_limits, relocate_lock_with_limits, update_lock_safe,
    update_lock_safe_with_limits,
};
use archsig_lang::parser::Parser;
use archsig_lang::parser::archmap::parse_archmap_file;
use archsig_lang::parser::types::parse_type_ref;
use archsig_lang::record::{RecordAction, RecordBatchRequest, record_batch_opts};
use archsig_lang::span::{SourceFile, Span};
use std::fs;

fn setup_basic_ws(dir: &TempDir) -> std::path::PathBuf {
    dir.write(
        "archsig.workspace",
        "workspace W {\n  root \".\";\n  schemas [\"schemas/s.atoms\"];\n  laws [\"laws/l.law\"];\n  maps [\"maps/m.archmap\"];\n}\n",
    );
    dir.write(
        "schemas/s.atoms",
        "schema S version 1 {\n  entity Acct \"acct\" { bal: Z \"bal\"; note: Z \"note\"; }\n}\n",
    );
    dir.write(
        "laws/l.law",
        "law L using S {\n  invariant required ok(a: Acct) { a.bal >= 0 }\n}\n",
    );
    dir.write(
        "maps/m.archmap",
        r#"archmap M using S {
  origin o0 observed via static_analysis @ "src/a.rs:1-1";
  origin o_file observed via static_analysis @ "src/whole.rs";
  snapshot s0 by o0 {
    subject a1: Acct { bal = 10; note = 1; }
  }
}
"#,
    );
    dir.write("src/a.rs", "let a = 10;\nlet b = 20;\n");
    dir.write("src/whole.rs", "fn whole_one() {}\n");
    dir.path.join("archsig.workspace")
}

#[test]
fn archmap_parser_rejects_dot_segments_in_source_anchors() {
    for bad_anchor in ["./src/a.rs:1-1", "src/./a.rs:1-1", ".:1-1", "./src/a.rs"] {
        let src_text = format!(
            "archmap M using S {{\n  origin o0 observed via static_analysis @ \"{bad_anchor}\";\n}}\n"
        );
        let sf = SourceFile::new(0, "bad.archmap".to_owned(), src_text);
        let err = parse_archmap_file(&sf).expect_err("`.` segment in anchor must fail");
        assert_eq!(err.code, "invalid_source_anchor", "anchor={bad_anchor}");
    }
}

#[test]
fn lock_rehash_file_filter_write_lock_guard_and_partial_relocate_dedup() {
    let dir = TempDir::new("lang_7044_lock");
    let ws_path = setup_basic_ws(&dir);
    update_lock_safe(&ws_path).expect("initial lock");

    // 1. write.lock 保持中は lock の書込 3 モードすべて write_lock_busy (exit 70)
    {
        let _guard = CommonWriteLockGuard::acquire(&dir.path).unwrap();
        for res in [
            update_lock_safe_with_limits(&ws_path, None, true, None).map(|_| ()),
            relocate_lock_with_limits(&ws_path, None, true, None).map(|_| ()),
            rehash_lock_with_limits(&ws_path, None, None, true, None).map(|_| ()),
        ] {
            let err = res.expect_err("must fail with write_lock_busy");
            assert_eq!(err.code, "write_lock_busy");
            assert_eq!(err.exit, LangExitKind::Error);
        }
    }

    // 2. `--rehash --anchor src/whole.rs:file` が unknown_anchor にならず更新される
    dir.write("src/whole.rs", "fn whole_updated() {}\n");
    let rehashed = rehash_lock_with_limits(&ws_path, Some("src/whole.rs:file"), None, true, None)
        .expect("`:file` anchor filter must succeed");
    let whole_entry = rehashed
        .sources
        .iter()
        .find(|s| s.path == "src/whole.rs")
        .unwrap();
    assert_eq!(whole_entry.anchors.len(), 1);
    assert_eq!(whole_entry.anchors[0].range_label, "file");

    // 3. 部分 relocate で移動先 range_label が未移動アンカーと衝突しても重複 range_label を作らない
    let dir2 = TempDir::new("lang_7044_reloc_dedup");
    let ws2 = dir2.path.join("archsig.workspace");
    dir2.write(
        "archsig.workspace",
        "workspace W {\n  root \".\";\n  schemas [\"schemas/s.atoms\"];\n  laws [\"laws/l.law\"];\n  maps [\"maps/m.archmap\"];\n}\n",
    );
    dir2.write(
        "schemas/s.atoms",
        "schema S version 1 { entity E \"e\" { a: Z \"a\"; b: Z \"b\"; } }",
    );
    dir2.write("laws/l.law", "law L using S {}");
    dir2.write(
        "maps/m.archmap",
        r#"archmap M using S {
  origin o1 observed via static_analysis @ "src/dup.rs:1-1";
  origin o2 observed via static_analysis @ "src/dup.rs:2-2";
  snapshot s0 by o1 {
    subject e1: E by o1 { a = 1 by o1; b = 2 by o2; }
  }
}
"#,
    );
    dir2.write("src/dup.rs", "line_one\nline_two_stale\n");
    update_lock_safe(&ws2).expect("initial lock 2");
    // 1行目を 2行目へ移動し、元の 2行目は別内容へ変更（StaleContent として skip させる）
    dir2.write("src/dup.rs", "inserted_new\nline_one\n");
    let reloc = relocate_lock_with_limits(&ws2, None, true, None).unwrap();
    assert_eq!(reloc.relocated.len(), 1);
    assert_eq!(reloc.skipped.len(), 1);
    let lf = parse_lock_path(&dir2.path.join("archsig.lock")).unwrap();
    let dup_src = lf.sources.iter().find(|s| s.path == "src/dup.rs").unwrap();
    let labels: Vec<&str> = dup_src
        .anchors
        .iter()
        .map(|a| a.range_label.as_str())
        .collect();
    assert_eq!(
        labels,
        vec!["2-2"],
        "must not keep duplicate 2-2 entries: {labels:?}"
    );
}

#[test]
fn record_updates_bytes_digest_on_second_anchor_handles_remove_and_propagates_limit() {
    let dir = TempDir::new("lang_7044_rec");
    let ws_path = setup_basic_ws(&dir);
    update_lock_safe(&ws_path).expect("initial lock");

    let before_bytes = fs::read_to_string(dir.path.join("src/a.rs")).unwrap().len() as u64;
    // src/a.rs に 3 行目を追記して成長させる（既存の 1-1 行内容は保持）
    let grown = "let a = 10;\nlet b = 20;\nlet extra_line = 999;\n";
    dir.write("src/a.rs", grown);
    let sp = Span::new(0, 0, 0);

    // 同一ファイル src/a.rs の 2 個目のアンカー (3-3) を record -> src_entry.bytes と digest が更新される
    let anc_3 = archsig_lang::ast::archmap::SourceAnchor {
        path: "src/a.rs".to_owned(),
        line_start: Some(3),
        line_end: Some(3),
        raw: "src/a.rs:3-3".to_owned(),
        span: sp,
    };
    record_batch_opts(
        &ws_path,
        "maps/m.archmap",
        RecordBatchRequest {
            module_name: None,
            new_origin: Some(archsig_lang::ast::archmap::OriginDecl {
                doc_comments: Vec::new(),
                id: "o_line3".to_owned(),
                mode: OriginMode::Observed,
                kind: OriginKind::StaticAnalysis,
                anchor: Some(anc_3),
                note: None,
                span: sp,
            }),
            reuse_origin_if_identical: true,
            actions: vec![],
            max_file_bytes: None,
        },
        None,
        true,
    )
    .expect("record 2nd anchor");
    let lf = parse_lock_path(&dir.path.join("archsig.lock")).unwrap();
    let a_entry = lf.sources.iter().find(|s| s.path == "src/a.rs").unwrap();
    assert!(a_entry.anchors.len() >= 2);
    assert!(a_entry.bytes > before_bytes);
    assert_eq!(a_entry.bytes, grown.len() as u64);

    // RemoveDecl::Subject 後の子スナップショットでの同一 subject 再登録が通る
    let ty_sf = SourceFile::new(0, "<t>".to_owned(), "Acct".to_owned());
    let ty_lex = lex_source(&ty_sf).unwrap();
    let ty: TypeRef = parse_type_ref(&mut Parser::new(
        &ty_sf,
        &ty_lex.tokens,
        &ty_lex.doc_comments,
    ))
    .unwrap();
    record_batch_opts(
        &ws_path,
        "maps/m.archmap",
        RecordBatchRequest {
            module_name: None,
            new_origin: None,
            reuse_origin_if_identical: true,
            actions: vec![
                RecordAction::EnsureSnapshot {
                    snapshot_id: "s1".to_owned(),
                    extends: Some("s0".to_owned()),
                    by_origin: "o0".to_owned(),
                },
                RecordAction::RemoveItem {
                    snapshot_id: "s1".to_owned(),
                    remove: RemoveDecl::Subject {
                        subject: "a1".to_owned(),
                        span: sp,
                    },
                },
                RecordAction::EnsureSnapshot {
                    snapshot_id: "s2".to_owned(),
                    extends: Some("s1".to_owned()),
                    by_origin: "o0".to_owned(),
                },
                RecordAction::UpsertSubject {
                    snapshot_id: "s2".to_owned(),
                    subject: SubjectDecl {
                        id: "a1".to_owned(),
                        ty,
                        owned_by: None,
                        by_origin: Some("o0".to_owned()),
                        anchor: None,
                        assigns: vec![archsig_lang::ast::archmap::FieldAssign {
                            field: "bal".to_owned(),
                            value: ValueExpr {
                                kind: ValueExprKind::Int(42.into()),
                                span: sp,
                            },
                            by_origin: None,
                            anchor: None,
                            span: sp,
                        }],
                        span: sp,
                    },
                },
            ],
            max_file_bytes: None,
        },
        None,
        true,
    )
    .expect("re-adding removed inherited subject in child snapshot must succeed");

    // max_file_bytes 伝播テスト
    let lock_err = update_lock_safe_with_limits(&ws_path, None, true, Some(8))
        .expect_err("lock with 8-byte cap must fail");
    assert_eq!(lock_err.code, "input_too_large");

    let rec_err = record_batch_opts(
        &ws_path,
        "maps/m.archmap",
        RecordBatchRequest {
            module_name: None,
            new_origin: None,
            reuse_origin_if_identical: true,
            actions: vec![],
            max_file_bytes: Some(8),
        },
        None,
        true,
    )
    .expect_err("record with 8-byte cap must fail");
    assert_eq!(rec_err.code, "input_too_large");
}
