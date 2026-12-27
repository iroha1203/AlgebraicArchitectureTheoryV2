//! lock 管理・ソースキャッシュ・`record` 更新・ワークスペース境界検査の回帰テスト。

use archsig_common::fs::WriteLockGuard as CommonWriteLockGuard;
use archsig_common::test_support::TempDir;
use archsig_lang::ast::archmap::OriginKind;
use archsig_lang::ast::archmap::OriginMode;
use archsig_lang::ast::archmap::RemoveDecl;
use archsig_lang::ast::archmap::SubjectDecl;
use archsig_lang::ast::archmap::ValueExpr;
use archsig_lang::ast::archmap::ValueExprKind;
use archsig_lang::ast::types::TypeRef;
use archsig_lang::check::load_workspace;
use archsig_lang::error::LangExitKind;
use archsig_lang::lexer::lex_source;
use archsig_lang::lock::AnchorStatus;
use archsig_lang::lock::LockCheckMode;
use archsig_lang::lock::check_lock;
use archsig_lang::lock::check_lock_with_root_opts;
use archsig_lang::lock::parse_lock_path;
use archsig_lang::lock::rehash_lock_with_limits;
use archsig_lang::lock::relocate_lock;
use archsig_lang::lock::relocate_lock_with_limits;
use archsig_lang::lock::update_lock_safe;
use archsig_lang::lock::update_lock_safe_with_limits;
use archsig_lang::lock::verify_locked_report;
use archsig_lang::parser::Parser;
use archsig_lang::parser::archmap::parse_archmap_file;
use archsig_lang::parser::types::parse_type_ref;
use archsig_lang::record::RecordAction;
use archsig_lang::record::RecordBatchRequest;
use archsig_lang::record::record_batch_opts;
use archsig_lang::source_cache::SourceFileCache;
use archsig_lang::span::SourceFile;
use archsig_lang::span::Span;
use std::fs;

// --- merged from issue6914_lock_cache_regressions ---

#[test]
fn lock_modes_full_window_index_and_relocate_scale_cleanly() {
    let td = TempDir::new("window_index");
    let mut src_lines = String::new();
    let mut map = String::from("archmap M using S {\n");
    map.push_str("  origin o0 observed via static_analysis @ \"src/big.rs:1-1\";\n");
    map.push_str("  snapshot v0 by o0 {\n");
    let anchor_count = 300usize;
    for i in 1..=anchor_count {
        src_lines.push_str(&format!("pub fn f_{i}() -> i64 {{ {i} }}\n"));
        map.push_str(&format!(
            "    subject n{i}: Node @ \"src/big.rs:{i}-{i}\" {{ v = {i}; }}\n"
        ));
    }
    src_lines.push_str("// duplicate marker\n// duplicate marker\n");
    let dup_line = anchor_count + 1;
    map.push_str(&format!(
        "    subject ndup: Node @ \"src/big.rs:{dup_line}-{dup_line}\" {{ v = 9999; }}\n"
    ));
    map.push_str("  }\n}\n");

    td.write("src/big.rs", &src_lines);
    td.write(
        "archsig.workspace",
        "workspace W {\n  root \".\";\n  schemas [\"a.atoms\"];\n  laws [\"a.law\"];\n  maps [\"a.archmap\"];\n}\n",
    );
    td.write(
        "a.atoms",
        "schema S version 1 {\n  entity Node \"node\" { v: Z \"v\"; }\n}\n",
    );
    td.write(
        "a.law",
        "law L using S {\n  invariant required pos(n: Node) { n.v >= 0 }\n}\n",
    );
    td.write("a.archmap", &map);

    let ws_path = td.path.join("archsig.workspace");
    update_lock_safe(&ws_path).expect("initial lock");

    let bundle_fresh = load_workspace(&ws_path).expect("reload fresh");
    let mut cache_fast = SourceFileCache::default();
    let rep_fast = check_lock_with_root_opts(
        &td.path,
        &bundle_fresh,
        LockCheckMode::FastFreshness,
        &mut cache_fast,
    )
    .expect("fast fresh check");
    assert!(rep_fast.is_all_fresh());
    verify_locked_report(&rep_fast).expect("locked fresh report ok");

    // ファイルを 4 行下へシフトし、重複行を 1 箇所変更してあいまい化を誘導
    let shifted_prefix = "// h1\n// h2\n// h3\n// h4\n";
    let edited_src = format!("{shifted_prefix}{src_lines}");
    td.write("src/big.rs", &edited_src);

    let mut cache_full = SourceFileCache::default();
    let rep_full = check_lock_with_root_opts(
        &td.path,
        &bundle_fresh,
        LockCheckMode::Full,
        &mut cache_full,
    )
    .expect("full shifted check");
    assert!(rep_full.has_drift_on_locked());
    let dup_entry = rep_full
        .anchors
        .iter()
        .find(|a| a.line_start == Some(dup_line))
        .expect("dup entry");
    assert_eq!(
        dup_entry.status,
        AnchorStatus::StaleContent {
            ambiguous_matches: 2
        }
    );
    let shifted_count = rep_full
        .anchors
        .iter()
        .filter(|a| matches!(a.status, AnchorStatus::LineShifted { .. }))
        .count();
    assert_eq!(shifted_count, anchor_count);

    let mut cache_fast_stale = SourceFileCache::default();
    let rep_fast_stale = check_lock_with_root_opts(
        &td.path,
        &bundle_fresh,
        LockCheckMode::FastFreshness,
        &mut cache_fast_stale,
    )
    .expect("fast stale check");
    assert!(rep_fast_stale.has_drift_on_locked());
    assert!(!rep_fast_stale.is_all_fresh());
    assert_eq!(
        verify_locked_report(&rep_fast_stale).unwrap_err().code,
        "lock_stale"
    );

    // 非重複ファイルのみなら relocate_lock が一括で追従できる
    let non_dup_map = map.replace(
        &format!("    subject ndup: Node @ \"src/big.rs:{dup_line}-{dup_line}\" {{ v = 9999; }}\n"),
        "",
    );
    td.write("src/big.rs", &src_lines);
    td.write("a.archmap", &non_dup_map);
    let _ = fs::remove_file(td.path.join("archsig.lock"));
    update_lock_safe(&ws_path).expect("relock without dup");
    td.write("src/big.rs", &format!("{shifted_prefix}{src_lines}"));
    let reloc = relocate_lock(&ws_path).expect("relocate shifted lines");
    assert_eq!(reloc.relocated.len(), anchor_count);
    assert!(reloc.skipped.is_empty());
    let after = load_workspace(&ws_path).expect("reload after relocate");
    assert!(
        check_lock(&ws_path, &after)
            .expect("fresh check")
            .is_all_fresh()
    );
}

#[cfg(unix)]
#[test]
fn source_cache_never_caches_symlink_and_handles_missing_and_root_switch() {
    use std::os::unix::fs::symlink;

    let td1 = TempDir::new("sym_1");
    let td2 = TempDir::new("sym_2");
    td1.write("real.rs", "fn a() {}\n");
    td2.write("real.rs", "fn b() {}\n\n");
    symlink(td1.path.join("real.rs"), td1.path.join("link.rs")).expect("symlink");

    let mut cache = SourceFileCache::default();
    assert!(
        cache
            .get_or_load_opt(&td1.path, "missing.rs")
            .unwrap()
            .is_none()
    );
    // 2 回目も欠損は None
    assert!(
        cache
            .get_or_load_opt(&td1.path, "missing.rs")
            .unwrap()
            .is_none()
    );
    // symlink は初回・2 回目ともに即 Err("symlink_forbidden")
    for _ in 0..2 {
        let err = cache.get_or_load_opt(&td1.path, "link.rs").unwrap_err();
        assert_eq!(err.code, "symlink_forbidden");
    }
    // root_dir が変わったら古いキャッシュを破棄して新しいファイルを読む
    let c1 = cache.get_or_load(&td1.path, "real.rs").unwrap();
    let c2 = cache.get_or_load(&td2.path, "real.rs").unwrap();
    assert_ne!(c1.file_digest, c2.file_digest);
    assert_eq!(c2.source.line_count(), 2);
}

// --- merged from issue7044_lang_regressions ---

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
                        doc_comments: Vec::new(),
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

#[test]
fn issue8530_lock_tampering_drifted_record_non_utf8_and_human_summary() {
    let td = TempDir::new("issue8530_lock");
    td.write("src/app.rs", "fn a() {}\nfn b() {}\nfn c() {}\n");
    td.write(
        "archsig.workspace",
        "workspace W {\n  root \".\";\n  schemas [\"s.atoms\"];\n  laws [\"l.law\"];\n  maps [\"m.archmap\"];\n}\n",
    );
    td.write(
        "s.atoms",
        "schema S version 1 {\n  entity Item \"item\" { v: Z \"v\"; }\n}\n",
    );
    td.write(
        "l.law",
        "law L using S {\n  invariant required pos(x: Item) { x.v >= 0 }\n}\n",
    );
    td.write(
        "m.archmap",
        "archmap M using S {\n  origin o1 observed via static_analysis @ \"src/app.rs:2-3\";\n  snapshot v1 by o1 {\n    subject i1: Item { v = 1; }\n  }\n}\n",
    );
    let ws_path = td.path.join("archsig.workspace");
    update_lock_safe(&ws_path).expect("initial lock");

    let orig_lock = fs::read_to_string(td.path.join("archsig.lock")).unwrap();

    // 1a. byte_span 改ざん検知
    let tampered_span = orig_lock.replace("byte_span 10..29", "byte_span 0..5");
    assert_ne!(tampered_span, orig_lock);
    td.write("archsig.lock", &tampered_span);
    let b_span = load_workspace(&ws_path).unwrap();
    let rep_span = check_lock(&ws_path, &b_span).unwrap();
    assert!(!rep_span.is_all_fresh());
    assert_eq!(
        verify_locked_report(&rep_span).unwrap_err().code,
        "lock_stale"
    );

    // 1b. ファイル単位 digest 改ざん検知
    let fake_digest = format!("sha256:{}", "0".repeat(64));
    let digest_pos = orig_lock.find("source \"src/app.rs\"").unwrap();
    let d_start = orig_lock[digest_pos..].find("digest \"").unwrap() + digest_pos + 8;
    let d_end = orig_lock[d_start..].find('"').unwrap() + d_start;
    let mut tampered_digest = orig_lock.clone();
    tampered_digest.replace_range(d_start..d_end, &fake_digest);
    td.write("archsig.lock", &tampered_digest);
    let b_dig = load_workspace(&ws_path).unwrap();
    let rep_dig = check_lock(&ws_path, &b_dig).unwrap();
    assert!(!rep_dig.is_all_fresh());
    assert_eq!(
        verify_locked_report(&rep_dig).unwrap_err().code,
        "lock_stale"
    );

    // 1c. ファイル単位 bytes 改ざん検知
    let tampered_bytes = orig_lock.replace("bytes 30;", "bytes 999999;");
    assert_ne!(tampered_bytes, orig_lock);
    td.write("archsig.lock", &tampered_bytes);
    let b_bytes = load_workspace(&ws_path).unwrap();
    let rep_bytes = check_lock(&ws_path, &b_bytes).unwrap();
    assert!(!rep_bytes.is_all_fresh());
    assert_eq!(
        verify_locked_report(&rep_bytes).unwrap_err().code,
        "lock_stale"
    );

    // 元に戻して 2. line_shifted ファイルへの record 追記 + relocate -> fresh
    td.write("archsig.lock", &orig_lock);
    td.write("src/app.rs", "// header\nfn a() {}\nfn b() {}\nfn c() {}\n");

    // 4. line_shifted に対する verify_locked_report に Rust Debug 構造体表記が出ないこと
    let b_shift = load_workspace(&ws_path).unwrap();
    let mut cache_fast = SourceFileCache::default();
    let rep_fast = check_lock_with_root_opts(
        &td.path,
        &b_shift,
        LockCheckMode::FastFreshness,
        &mut cache_fast,
    )
    .unwrap();
    let fast_err = verify_locked_report(&rep_fast).unwrap_err();
    assert_eq!(fast_err.code, "lock_stale");
    assert!(
        !fast_err.message.contains("StaleContent {"),
        "msg={}",
        fast_err.message
    );
    assert!(
        !fast_err.message.contains("LineShifted {"),
        "msg={}",
        fast_err.message
    );

    // 2. line_shifted な既存アンカーを持つファイルへ新規アンカー src/app.rs:1-1 を record
    let sp = Span::new(0, 0, 0);
    let ty_sf = SourceFile::new(0, "<t>".to_owned(), "Item".to_owned());
    let ty_lex = lex_source(&ty_sf).unwrap();
    let item_ty: TypeRef = parse_type_ref(&mut Parser::new(
        &ty_sf,
        &ty_lex.tokens,
        &ty_lex.doc_comments,
    ))
    .unwrap();
    let anc_new = archsig_lang::parser::parse_source_anchor_fragment("src/app.rs:1-1").unwrap();
    let rec_out = record_batch_opts(
        &ws_path,
        "m.archmap",
        RecordBatchRequest {
            module_name: None,
            new_origin: Some(archsig_lang::ast::archmap::OriginDecl {
                doc_comments: Vec::new(),
                id: "o_new".to_owned(),
                mode: OriginMode::Observed,
                kind: OriginKind::StaticAnalysis,
                anchor: Some(anc_new),
                note: None,
                span: sp,
            }),
            reuse_origin_if_identical: true,
            actions: vec![RecordAction::UpsertSubject {
                snapshot_id: "v1".to_owned(),
                subject: SubjectDecl {
                    doc_comments: Vec::new(),
                    id: "i2".to_owned(),
                    ty: item_ty,
                    owned_by: None,
                    by_origin: Some("o_new".to_owned()),
                    anchor: None,
                    assigns: vec![archsig_lang::ast::archmap::FieldAssign {
                        field: "v".to_owned(),
                        value: ValueExpr {
                            kind: ValueExprKind::Int(2.into()),
                            span: sp,
                        },
                        by_origin: None,
                        anchor: None,
                        span: sp,
                    }],
                    span: sp,
                },
            }],
            max_file_bytes: None,
        },
        None,
        true,
    )
    .expect("record on line_shifted file must succeed");
    assert!(!rec_out.warnings.is_empty());

    // 新規アンカー 1-1 は lock に追記済みで、既存アンカー 2-3 は relocate で追従し、その後 lock --check が fresh
    let reloc = relocate_lock(&ws_path).expect("relocate after record");
    assert_eq!(reloc.relocated.len(), 1);
    assert!(reloc.skipped.is_empty());
    let b_after = load_workspace(&ws_path).unwrap();
    let rep_after = check_lock(&ws_path, &b_after).unwrap();
    assert!(rep_after.is_all_fresh(), "rep_after={rep_after:?}");

    // 3. 非 UTF-8 ソースファイルに対する初回 archsig lock が invalid_source_file (exit 65) を返す
    let td_bin = TempDir::new("issue8530_non_utf8");
    fs::create_dir_all(td_bin.path.join("src")).unwrap();
    fs::write(td_bin.path.join("src/bin.rs"), b"line1\n\xff\xfe\n").unwrap();
    td_bin.write(
        "archsig.workspace",
        "workspace W {\n  root \".\";\n  schemas [\"s.atoms\"];\n  laws [\"l.law\"];\n  maps [\"m.archmap\"];\n}\n",
    );
    td_bin.write(
        "s.atoms",
        "schema S version 1 {\n  entity Item \"item\" { v: Z \"v\"; }\n}\n",
    );
    td_bin.write("l.law", "law L using S {}\n");
    td_bin.write(
        "m.archmap",
        "archmap M using S {\n  origin o1 observed via static_analysis @ \"src/bin.rs:1-1\";\n  snapshot v1 by o1 { subject i1: Item { v = 1; } }\n}\n",
    );
    let err = update_lock_safe(&td_bin.path.join("archsig.workspace"))
        .expect_err("non-UTF-8 source must fail initial lock");
    assert_eq!(err.exit, LangExitKind::Invalid);
    assert_eq!(err.code, "invalid_source_file");
}
