//! ファイル読込サイズ上限・JSON ネスト深度上限・SHIGURE 50 項目計算上限の共通定義。

use crate::canonical::{Json, JsonObject};
use num_bigint::{BigInt, BigUint};
use num_traits::Zero;

use std::io::Read;
use std::path::Path;

/// `BigInt` のビット長が上限 `max_bits` を超えていないか検査し、超過時は実測ビット長を `Err` で返す。
#[inline]
pub fn check_bigint_bits(value: &BigInt, max_bits: u64) -> Result<(), u64> {
    let bits = value.bits();
    if bits > max_bits {
        return Err(bits);
    }
    Ok(())
}

/// `BigUint` のビット長が上限 `max_bits` を超えていないか検査し、超過時は実測ビット長を `Err` で返す。
#[inline]
pub fn check_biguint_bits(value: &BigUint, max_bits: u64) -> Result<(), u64> {
    let bits = value.bits();
    if bits > max_bits {
        return Err(bits);
    }
    Ok(())
}

/// 非零 `BigInt` 乗算の事前下界ビット長（`bits(a) + bits(b) - 1`）を検査し、超過時は下界を `Err` で返す。
#[inline]
pub fn check_mul_bits_lower_bound(a: &BigInt, b: &BigInt, max_bits: u64) -> Result<(), u64> {
    if !a.is_zero() && !b.is_zero() {
        let lower = a.bits().saturating_add(b.bits()).saturating_sub(1);
        if lower > max_bits {
            return Err(lower);
        }
    }
    Ok(())
}

/// 約分前の有理数中間積など向けの事前ビット長ガード（`bits(a) + bits(b) <= 2 * max_bits`）。
#[inline]
pub fn check_mul_bits_intermediate_bound(a: &BigInt, b: &BigInt, max_bits: u64) -> Result<(), u64> {
    if !a.is_zero() && !b.is_zero() {
        let guard = max_bits.saturating_mul(2);
        let est = a.bits().saturating_add(b.bits());
        if est > guard {
            return Err(est);
        }
    }
    Ok(())
}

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

macro_rules! define_shigure_limit_config {
    ($(($const_name:ident, $field:ident, $key:literal, $ty:ty, $default:expr)),* $(,)?) => {
        $(
            pub const $const_name: $ty = $default;
        )*

        /// 設定可能な全 50 項目の SHIGURE 上限キー一覧（定義順）。
        pub const SHIGURE_LIMIT_KEYS: &[&str] = &[$($key),*];

        /// 50 項目の SHIGURE 計算リソース上限設定。
        #[derive(Clone, Debug, PartialEq, Eq)]
        pub struct ShigureLimitConfig {
            $(pub $field: $ty),*
        }

        impl Default for ShigureLimitConfig {
            fn default() -> Self {
                Self {
                    $($field: $const_name),*
                }
            }
        }

        impl ShigureLimitConfig {
            /// 設定可能な全上限キーの一覧（定義順）を返す。
            pub fn field_names() -> &'static [&'static str] {
                SHIGURE_LIMIT_KEYS
            }

            /// 指定されたキーが有効な SHIGURE 上限キーかを判定する。
            pub fn is_valid_key(name: &str) -> bool {
                SHIGURE_LIMIT_KEYS.contains(&name)
            }

            /// キー名から現在の上限値を取得する。
            pub fn get(&self, name: &str) -> Option<u64> {
                Some(match name {
                    $($key => self.$field as u64,)*
                    _ => return None,
                })
            }

            /// キー名と正整数値で上限を明示設定する。
            pub fn set(&mut self, name: &str, value: u64) -> Result<(), String> {
                if value == 0 {
                    return Err(format!("limit `{name}` must be positive"));
                }
                match name {
                    $($key => {
                        self.$field = <$ty>::try_from(value)
                            .map_err(|_| format!("limit `{name}` value {value} exceeds target type"))?;
                    })*
                    _ => {
                        return Err(format!(
                            "unknown shigure limit `{name}`; expected one of: {}",
                            SHIGURE_LIMIT_KEYS.join(", ")
                        ));
                    }
                }
                Ok(())
            }

            /// 適用中の上限一式を診断・監査用 JSON として出力する。
            pub fn to_json(&self) -> Json {
                let mut obj = JsonObject::new();
                for &name in SHIGURE_LIMIT_KEYS {
                    if let Some(v) = self.get(name) {
                        obj.insert(name.to_owned(), Json::Nat(v));
                    }
                }
                Json::Obj(obj)
            }
        }
    };
}

define_shigure_limit_config!(
    (
        DEFAULT_MAX_BUCHBERGER_PAIRS,
        max_buchberger_pairs,
        "max_buchberger_pairs",
        usize,
        4_096
    ),
    (
        DEFAULT_MAX_SYZYGY_PAIRS,
        max_syzygy_pairs,
        "max_syzygy_pairs",
        usize,
        4_096
    ),
    (
        DEFAULT_MAX_FP_POINTS,
        max_fp_points,
        "max_fp_points",
        usize,
        65_536
    ),
    (
        DEFAULT_MAX_ARTIN_DIM,
        max_artin_dim,
        "max_artin_dim",
        usize,
        256
    ),
    (
        DEFAULT_MAX_CONSTRUCTIBLE_STRATA,
        max_constructible_strata,
        "max_constructible_strata",
        usize,
        128
    ),
    (
        DEFAULT_MAX_IMAGE_BRANCHES,
        max_image_branches,
        "max_image_branches",
        usize,
        64
    ),
    (
        DEFAULT_MAX_IMAGE_Y_PAIRS,
        max_image_y_pairs,
        "max_image_y_pairs",
        usize,
        256
    ),
    (
        DEFAULT_MAX_QUOTIENT_BRANCHES,
        max_quotient_branches,
        "max_quotient_branches",
        usize,
        64
    ),
    (
        DEFAULT_MAX_QUOTIENT_Y_PAIRS,
        max_quotient_y_pairs,
        "max_quotient_y_pairs",
        usize,
        256
    ),
    (
        DEFAULT_MAX_CONGRUENCE_STEPS,
        max_congruence_steps,
        "max_congruence_steps",
        usize,
        10_000
    ),
    (
        DEFAULT_MAX_HITTING_SET_STEPS,
        max_hitting_set_steps,
        "max_hitting_set_steps",
        usize,
        50_000
    ),
    (
        DEFAULT_MAX_HITTING_SET_RESULTS,
        max_hitting_set_results,
        "max_hitting_set_results",
        usize,
        4_096
    ),
    (
        DEFAULT_MAX_SET_PARTITIONS,
        max_set_partitions,
        "max_set_partitions",
        usize,
        4_096
    ),
    (
        DEFAULT_MAX_COMPLETIONS,
        max_completions,
        "max_completions",
        usize,
        4_096
    ),
    (
        DEFAULT_MAX_REVISION_COMPLETIONS,
        max_revision_completions,
        "max_revision_completions",
        usize,
        4_096
    ),
    (
        DEFAULT_MAX_OBS_REALIZATIONS,
        max_obs_realizations,
        "max_obs_realizations",
        usize,
        256
    ),
    (
        DEFAULT_MAX_OBS_CANDIDATES,
        max_obs_candidates,
        "max_obs_candidates",
        usize,
        256
    ),
    (
        DEFAULT_MAX_OBS_INDICES,
        max_obs_indices,
        "max_obs_indices",
        usize,
        16
    ),
    (
        DEFAULT_MAX_SUBSET_STEPS,
        max_subset_steps,
        "max_subset_steps",
        usize,
        65_536
    ),
    (
        DEFAULT_SUPPORT_MAX_COMPLETIONS,
        max_support_completions,
        "max_support_completions",
        usize,
        4_096
    ),
    (
        MAX_COMBINED_STRATA,
        max_combined_strata,
        "max_combined_strata",
        usize,
        128
    ),
    (
        MAX_WORD_LIFT_SKELETONS,
        max_word_lift_skeletons,
        "max_word_lift_skeletons",
        usize,
        256
    ),
    (
        MAX_LIFT_BASIS_TERMS,
        max_lift_basis_terms,
        "max_lift_basis_terms",
        usize,
        28
    ),
    (
        DEFAULT_MAX_DIM_REALIZATION_VERTICES,
        max_dim_realization_vertices,
        "max_dim_realization_vertices",
        usize,
        16
    ),
    (
        DEFAULT_MAX_DIAGNOSTIC_PARTITIONS,
        max_diagnostic_partitions,
        "max_diagnostic_partitions",
        usize,
        128
    ),
    (
        DEFAULT_MAX_ENUM_POINTS,
        max_enum_points,
        "max_enum_points",
        usize,
        256
    ),
    (
        MAX_RATIONAL_ROOT_COEFF,
        max_rational_root_coeff,
        "max_rational_root_coeff",
        u64,
        1_000_000_000
    ),
    (
        MAX_RATIONAL_ROOT_DIVISORS,
        max_rational_root_divisors,
        "max_rational_root_divisors",
        usize,
        4_096
    ),
    (
        MAX_PATH_CANDIDATES,
        max_path_candidates,
        "max_path_candidates",
        usize,
        512
    ),
    (
        MAX_AFFINE_MUS_RECORDS,
        max_affine_mus_records,
        "max_affine_mus_records",
        usize,
        16
    ),
    (
        MAX_MUS_RECORDS,
        max_mus_records,
        "max_mus_records",
        usize,
        14
    ),
    (
        DEFAULT_MAX_BIGINT_BITS,
        max_bigint_bits,
        "max_bigint_bits",
        u64,
        16_384
    ),
    (
        DEFAULT_MAX_POLY_TERMS,
        max_poly_terms,
        "max_poly_terms",
        usize,
        16_384
    ),
    (
        DEFAULT_MAX_ADAPTIVE_STATES,
        max_adaptive_states,
        "max_adaptive_states",
        usize,
        65_536
    ),
    (
        DEFAULT_MAX_PARETO_SCOPES,
        max_pareto_scopes,
        "max_pareto_scopes",
        usize,
        256
    ),
    (
        DEFAULT_MAX_MIGRATION_VERTICES,
        max_migration_vertices,
        "max_migration_vertices",
        usize,
        16
    ),
    (
        DEFAULT_MAX_MIGRATION_STATES,
        max_migration_states,
        "max_migration_states",
        usize,
        1_024
    ),
    (
        DEFAULT_MAX_TREEWIDTH_BAG_TUPLES,
        max_treewidth_bag_tuples,
        "max_treewidth_bag_tuples",
        usize,
        65_536
    ),
    (
        DEFAULT_MAX_VISIBILITY_CANDIDATES,
        max_visibility_candidates,
        "max_visibility_candidates",
        usize,
        16
    ),
    (
        DEFAULT_MAX_VISIBILITY_TABLE_ROWS,
        max_visibility_table_rows,
        "max_visibility_table_rows",
        usize,
        1_024
    ),
    (
        DEFAULT_MAX_SAFE_SCHEME_WORD_LENGTH,
        max_safe_scheme_word_length,
        "max_safe_scheme_word_length",
        usize,
        16
    ),
    (
        DEFAULT_MAX_SAFE_SCHEME_GENERATORS,
        max_safe_scheme_generators,
        "max_safe_scheme_generators",
        usize,
        128
    ),
    (
        DEFAULT_MAX_FITTING_MINORS,
        max_fitting_minors,
        "max_fitting_minors",
        usize,
        1_024
    ),
    (
        DEFAULT_MAX_NONABELIAN_GROUP_SEARCH,
        max_nonabelian_group_search,
        "max_nonabelian_group_search",
        usize,
        65_536
    ),
    (
        DEFAULT_MAX_OPEN_REPAIR_CELLS,
        max_open_repair_cells,
        "max_open_repair_cells",
        usize,
        256
    ),
    (
        DEFAULT_MAX_OPEN_REPAIR_SCOPES,
        max_open_repair_scopes,
        "max_open_repair_scopes",
        usize,
        64
    ),
    (
        DEFAULT_MAX_HANKEL_WORDS,
        max_hankel_words,
        "max_hankel_words",
        usize,
        512
    ),
    (
        DEFAULT_MAX_HANKEL_DIM,
        max_hankel_dim,
        "max_hankel_dim",
        usize,
        64
    ),
    (
        DEFAULT_MAX_INT_OBS_DIM,
        max_int_obs_dim,
        "max_int_obs_dim",
        usize,
        32
    ),
    (
        DEFAULT_MAX_PRIME_FACTOR_STEPS,
        max_prime_factor_steps,
        "max_prime_factor_steps",
        usize,
        65_536
    ),
);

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

    #[test]
    fn shigure_limit_config_covers_all_50_keys_and_rejects_invalid() {
        let mut cfg = ShigureLimitConfig::default();
        assert_eq!(ShigureLimitConfig::field_names().len(), 50);
        assert_eq!(SHIGURE_LIMIT_KEYS.len(), 50);
        assert!(ShigureLimitConfig::is_valid_key("max_buchberger_pairs"));
        assert!(!ShigureLimitConfig::is_valid_key("nonexistent_limit"));

        let json = cfg.to_json();
        let Json::Obj(ref map) = json else {
            panic!("limits json must be object");
        };
        assert_eq!(map.len(), 50);

        for &name in ShigureLimitConfig::field_names() {
            let v = cfg.get(name).expect("valid key must return value");
            assert!(v > 0);
            cfg.set(name, v + 1).expect("positive update must succeed");
            assert_eq!(cfg.get(name), Some(v + 1));
        }

        assert!(cfg.set("unknown_limit", 10).is_err());
        assert!(cfg.set("max_bigint_bits", 0).is_err());
        assert!(cfg.get("unknown_limit").is_none());
    }
}
