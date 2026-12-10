//! 単一リクエスト内におけるソースファイル読込・`SourceFile`・ダイジェストのキャッシュ。

use crate::check::resolve_rel_path;
use crate::error::LangResult;
use crate::fs_io::read_rel_bounded_opt_no_symlink;
use crate::span::SourceFile;
use archsig_common::canonical::sha256_digest;
use std::collections::HashMap;
use std::path::{Path, PathBuf};
use std::sync::Arc;

type WindowSpan = (usize, usize, usize, usize);
type WindowDigestIndex = HashMap<String, Vec<WindowSpan>>;

/// キャッシュされた読込済みソースファイルとファイル単位メタデータ。
#[derive(Clone, Debug)]
pub struct CachedSourceFile {
    pub source: Arc<SourceFile>,
    pub file_digest: String,
    pub file_bytes: u64,
}

#[derive(Clone, Debug)]
enum CachedEntry {
    Loaded(CachedSourceFile),
    /// 欠損・非 UTF-8 等の非致命的読込失敗（`symlink_forbidden` はキャッシュせず即時 `Err`）。
    MissingFile,
}

/// 同一ワークスペース `root_dir` 上でソースファイルの二重 I/O と二重行インデックス構築を防ぐキャッシュ。
#[derive(Clone, Debug, Default)]
pub struct SourceFileCache {
    root_dir: Option<PathBuf>,
    max_file_bytes: Option<u64>,
    entries: HashMap<String, CachedEntry>,
    window_index: HashMap<(String, usize), WindowDigestIndex>,
}

impl SourceFileCache {
    pub fn with_max_file_bytes(max_bytes: u64) -> Self {
        Self {
            max_file_bytes: Some(max_bytes),
            ..Self::default()
        }
    }

    pub fn for_limit(max_file_bytes: Option<u64>) -> Self {
        Self {
            max_file_bytes,
            ..Self::default()
        }
    }

    fn sync_root(&mut self, root_dir: &Path) {
        if self.root_dir.as_deref() != Some(root_dir) {
            self.root_dir = Some(root_dir.to_path_buf());
            self.entries.clear();
            self.window_index.clear();
        }
    }

    /// 相対パスを読み込む（欠損時は `Ok(None)`、symlink やルート外エスケープは `Err`）。
    pub fn get_or_load_opt(
        &mut self,
        root_dir: &Path,
        rel_path: &str,
    ) -> LangResult<Option<CachedSourceFile>> {
        let _ = resolve_rel_path(root_dir, rel_path)?;
        self.sync_root(root_dir);
        if let Some(entry) = self.entries.get(rel_path) {
            return match entry {
                CachedEntry::Loaded(loaded) => Ok(Some(loaded.clone())),
                CachedEntry::MissingFile => Ok(None),
            };
        }
        match read_rel_bounded_opt_no_symlink(root_dir, rel_path, self.max_file_bytes) {
            Ok(text) => {
                let bytes = text.as_bytes();
                let file_digest = sha256_digest(bytes);
                let file_bytes = u64::try_from(bytes.len()).unwrap_or(u64::MAX);
                let source = Arc::new(SourceFile::new(0, rel_path.to_owned(), text));
                let loaded = CachedSourceFile {
                    source,
                    file_digest,
                    file_bytes,
                };
                self.entries
                    .insert(rel_path.to_owned(), CachedEntry::Loaded(loaded.clone()));
                Ok(Some(loaded))
            }
            Err(e) if e.code == "symlink_forbidden" || e.code == "input_too_large" => Err(e),
            Err(_) => {
                self.entries
                    .insert(rel_path.to_owned(), CachedEntry::MissingFile);
                Ok(None)
            }
        }
    }

    /// 相対パスを読み込む（読込失敗時はそのまま `Err` を返す）。
    pub fn get_or_load(&mut self, root_dir: &Path, rel_path: &str) -> LangResult<CachedSourceFile> {
        let _ = resolve_rel_path(root_dir, rel_path)?;
        self.sync_root(root_dir);
        if let Some(CachedEntry::Loaded(loaded)) = self.entries.get(rel_path) {
            return Ok(loaded.clone());
        }
        let text = read_rel_bounded_opt_no_symlink(root_dir, rel_path, self.max_file_bytes)?;
        let bytes = text.as_bytes();
        let file_digest = sha256_digest(bytes);
        let file_bytes = u64::try_from(bytes.len()).unwrap_or(u64::MAX);
        let source = Arc::new(SourceFile::new(0, rel_path.to_owned(), text));
        let loaded = CachedSourceFile {
            source,
            file_digest,
            file_bytes,
        };
        self.entries
            .insert(rel_path.to_owned(), CachedEntry::Loaded(loaded.clone()));
        Ok(loaded)
    }

    /// 同一ファイル・同一窓行数に対する全行窓ダイジェスト索引を構築し、一致する位置一覧を返す。
    pub fn find_window_matches(
        &mut self,
        root_dir: &Path,
        rel_path: &str,
        window_lines: usize,
        excerpt_digest: &str,
    ) -> LangResult<Vec<(usize, usize, usize, usize)>> {
        let Some(cached) = self.get_or_load_opt(root_dir, rel_path)? else {
            return Ok(Vec::new());
        };
        let sf = &cached.source;
        let line_count = sf.line_count();
        if window_lines == 0 || window_lines > line_count {
            return Ok(Vec::new());
        }
        let key = (rel_path.to_owned(), window_lines);
        if !self.window_index.contains_key(&key) {
            let bytes = sf.text.as_bytes();
            let mut by_digest: WindowDigestIndex = HashMap::new();
            for l1 in 1..=(line_count - window_lines + 1) {
                let l2 = l1 + window_lines - 1;
                if let Ok((s, e)) = sf.line_range_byte_span(l1, l2) {
                    let dig = sha256_digest(&bytes[s..e]);
                    by_digest.entry(dig).or_default().push((l1, l2, s, e));
                }
            }
            self.window_index.insert(key.clone(), by_digest);
        }
        Ok(self
            .window_index
            .get(&key)
            .and_then(|m| m.get(excerpt_digest))
            .cloned()
            .unwrap_or_default())
    }
}
