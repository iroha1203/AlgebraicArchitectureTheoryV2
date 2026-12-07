//! Issue #6914 言語層・ロックキャッシュ回帰テスト。

use archsig_lang::check::load_workspace;
use archsig_lang::lock::{
    AnchorStatus, LockCheckMode, check_lock, check_lock_with_root_opts, relocate_lock,
    update_lock_safe, verify_locked_report,
};
use archsig_lang::source_cache::SourceFileCache;
use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

static TEST_COUNTER: AtomicU64 = AtomicU64::new(1);

struct TempDir {
    path: PathBuf,
}

impl TempDir {
    fn new(prefix: &str) -> Self {
        let id = TEST_COUNTER.fetch_add(1, Ordering::Relaxed);
        let p = std::env::temp_dir().join(format!(
            "archsig_lang_6914_{prefix}_{}_{id}",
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
    assert!(check_lock(&ws_path, &after).expect("fresh check").is_all_fresh());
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
    assert!(cache.get_or_load_opt(&td1.path, "missing.rs").unwrap().is_none());
    // 2 回目も欠損は None
    assert!(cache.get_or_load_opt(&td1.path, "missing.rs").unwrap().is_none());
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
