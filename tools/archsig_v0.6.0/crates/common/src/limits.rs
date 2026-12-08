//! ファイル読込サイズ上限・JSON ネスト深度上限・SHIGURE 50 項目計算上限の共通定義。

pub use crate::shigure_limits::{
    DEFAULT_MAX_ADAPTIVE_STATES, DEFAULT_MAX_ARTIN_DIM, DEFAULT_MAX_BIGINT_BITS,
    DEFAULT_MAX_BUCHBERGER_PAIRS, DEFAULT_MAX_COMPLETIONS, DEFAULT_MAX_CONGRUENCE_STEPS,
    DEFAULT_MAX_CONSTRUCTIBLE_STRATA, DEFAULT_MAX_DIAGNOSTIC_PARTITIONS,
    DEFAULT_MAX_DIM_REALIZATION_VERTICES, DEFAULT_MAX_ENUM_POINTS, DEFAULT_MAX_FITTING_MINORS,
    DEFAULT_MAX_FP_POINTS, DEFAULT_MAX_HANKEL_DIM, DEFAULT_MAX_HANKEL_WORDS,
    DEFAULT_MAX_HITTING_SET_RESULTS, DEFAULT_MAX_HITTING_SET_STEPS, DEFAULT_MAX_IMAGE_BRANCHES,
    DEFAULT_MAX_IMAGE_Y_PAIRS, DEFAULT_MAX_INT_OBS_DIM, DEFAULT_MAX_MIGRATION_STATES,
    DEFAULT_MAX_MIGRATION_VERTICES, DEFAULT_MAX_NONABELIAN_GROUP_SEARCH,
    DEFAULT_MAX_OBS_CANDIDATES, DEFAULT_MAX_OBS_INDICES, DEFAULT_MAX_OBS_REALIZATIONS,
    DEFAULT_MAX_OPEN_REPAIR_CELLS, DEFAULT_MAX_OPEN_REPAIR_SCOPES, DEFAULT_MAX_PARETO_SCOPES,
    DEFAULT_MAX_POLY_TERMS, DEFAULT_MAX_PRIME_FACTOR_STEPS, DEFAULT_MAX_QUOTIENT_BRANCHES,
    DEFAULT_MAX_QUOTIENT_Y_PAIRS, DEFAULT_MAX_REVISION_COMPLETIONS,
    DEFAULT_MAX_SAFE_SCHEME_GENERATORS, DEFAULT_MAX_SAFE_SCHEME_WORD_LENGTH,
    DEFAULT_MAX_SET_PARTITIONS, DEFAULT_MAX_SUBSET_STEPS, DEFAULT_MAX_SYZYGY_PAIRS,
    DEFAULT_MAX_TREEWIDTH_BAG_TUPLES, DEFAULT_MAX_VISIBILITY_CANDIDATES,
    DEFAULT_MAX_VISIBILITY_TABLE_ROWS, DEFAULT_SUPPORT_MAX_COMPLETIONS, MAX_AFFINE_MUS_RECORDS,
    MAX_COMBINED_STRATA, MAX_LIFT_BASIS_TERMS, MAX_MUS_RECORDS, MAX_PATH_CANDIDATES,
    MAX_RATIONAL_ROOT_COEFF, MAX_RATIONAL_ROOT_DIVISORS, MAX_WORD_LIFT_SKELETONS,
    SHIGURE_LIMIT_KEYS, ShigureLimitConfig,
};

use std::io::Read;
use std::path::Path;

/// 入力ファイル読込の既定最大バイト数（64 MiB）。
pub const DEFAULT_MAX_FILE_BYTES: u64 = 64 * 1024 * 1024;

/// JSON パーサ／エンコーダの既定最大ネスト深度。
pub const DEFAULT_MAX_JSON_DEPTH: usize = 256;

/// 共通リソース上限設定。
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CommonLimits {
    pub max_file_bytes: u64,
    pub max_json_depth: usize,
}

impl Default for CommonLimits {
    fn default() -> Self {
        Self {
            max_file_bytes: DEFAULT_MAX_FILE_BYTES,
            max_json_depth: DEFAULT_MAX_JSON_DEPTH,
        }
    }
}

/// 通常ファイルを開き、サイズ上限を超えていればメモリ展開前にエラーを返す。
pub fn read_regular_file_bounded(path: &Path, max_bytes: u64) -> std::io::Result<Vec<u8>> {
    let file = std::fs::File::open(path)?;
    let meta = file.metadata()?;
    if !meta.is_file() {
        return Err(std::io::Error::other("not a regular file"));
    }
    if meta.len() > max_bytes {
        return Err(size_exceeded_error(meta.len(), max_bytes));
    }
    read_file_handle_bounded(file, max_bytes)
}

/// 既に開いた通常ファイルから上限 `max_bytes` まで安全に読み込む（TOCTOU 対策含む）。
pub fn read_file_handle_bounded(file: std::fs::File, max_bytes: u64) -> std::io::Result<Vec<u8>> {
    let meta = file.metadata()?;
    if !meta.is_file() {
        return Err(std::io::Error::other("not a regular file"));
    }
    if meta.len() > max_bytes {
        return Err(size_exceeded_error(meta.len(), max_bytes));
    }
    let initial_cap = usize::try_from(meta.len().min(1024 * 1024)).unwrap_or(1024 * 1024);
    read_reader_bounded_with_cap(file, max_bytes, initial_cap)
}

/// 任意の `Read`（stdin 等）から上限 `max_bytes` まで安全に読み込む。
pub fn read_reader_bounded(reader: impl Read, max_bytes: u64) -> std::io::Result<Vec<u8>> {
    read_reader_bounded_with_cap(reader, max_bytes, 0)
}

fn read_reader_bounded_with_cap(
    reader: impl Read,
    max_bytes: u64,
    initial_cap: usize,
) -> std::io::Result<Vec<u8>> {
    let mut bytes = Vec::with_capacity(initial_cap);
    let mut reader = reader.take(max_bytes.saturating_add(1));
    reader.read_to_end(&mut bytes)?;
    if (bytes.len() as u64) > max_bytes {
        return Err(size_exceeded_error(bytes.len() as u64, max_bytes));
    }
    Ok(bytes)
}

/// ファイル・ストリーム読込のサイズ上限超過を表す専用エラー型（通常の `io::ErrorKind::InvalidData` と区別する）。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FileSizeLimitExceeded {
    pub observed: u64,
    pub limit: u64,
}

impl std::fmt::Display for FileSizeLimitExceeded {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            f,
            "file size {} bytes exceeds limit of {} bytes",
            self.observed, self.limit
        )
    }
}

impl std::error::Error for FileSizeLimitExceeded {}

/// `io::Error` がサイズ上限超過（`FileSizeLimitExceeded`）由来か厳密に判別する。
pub fn size_limit_exceeded_info(err: &std::io::Error) -> Option<&FileSizeLimitExceeded> {
    err.get_ref()?.downcast_ref::<FileSizeLimitExceeded>()
}

fn size_exceeded_error(observed: u64, max_bytes: u64) -> std::io::Error {
    std::io::Error::new(
        std::io::ErrorKind::InvalidData,
        FileSizeLimitExceeded {
            observed,
            limit: max_bytes,
        },
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::io::Write;

    #[test]
    fn bounded_read_accepts_exact_limit_and_rejects_excess_or_non_regular() {
        let dir =
            std::env::temp_dir().join(format!("archsig-common-limits-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let file_path = dir.join("sample.txt");
        {
            let mut f = std::fs::File::create(&file_path).unwrap();
            f.write_all(b"abcdef").unwrap();
        }
        assert_eq!(read_regular_file_bounded(&file_path, 6).unwrap(), b"abcdef");
        let err = read_regular_file_bounded(&file_path, 5).unwrap_err();
        assert_eq!(err.kind(), std::io::ErrorKind::InvalidData);
        assert!(err.to_string().contains("exceeds limit of 5 bytes"));

        let dir_err = read_regular_file_bounded(&dir, 1024).unwrap_err();
        assert!(dir_err.to_string().contains("not a regular file"));
        let _ = std::fs::remove_dir_all(&dir);

        let reader_ok = read_reader_bounded(&b"hello"[..], 5).unwrap();
        assert_eq!(reader_ok, b"hello");
        let reader_err = read_reader_bounded(&b"hello!"[..], 5).unwrap_err();
        assert_eq!(reader_err.kind(), std::io::ErrorKind::InvalidData);
        assert!(reader_err.to_string().contains("exceeds limit of 5 bytes"));
        assert_eq!(
            size_limit_exceeded_info(&reader_err),
            Some(&FileSizeLimitExceeded {
                observed: 6,
                limit: 5
            })
        );
        // 本物の io::ErrorKind::InvalidData はサイズ上限超過と取り違えないこと。
        let genuine_invalid = std::io::Error::new(std::io::ErrorKind::InvalidData, "corrupt block");
        assert!(size_limit_exceeded_info(&genuine_invalid).is_none());
    }
}
