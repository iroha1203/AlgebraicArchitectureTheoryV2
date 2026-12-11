//! 第 2 段 IR 部分グラフ単位 DAG キャッシュ（`.archsig/cache/subgraph/<hex>.json`, `computations.md §4.3`）。
//!
//! 正規化された部分グラフ digest・計算上限 digest・ソルバ版をキーとして
//! アリアドネ局所要約や部分木合成結果を決定論的に保存・再利用する。
//! 破損・不一致・欠損時は常に `Ok(None)`（再計算フォールバック）を返し、
//! `--no-cache` 実行時と stdout・`evidence.json` が 1 バイトの差異もなく一致することを保証する。

use crate::error::{IrError, IrResult, fs_err_to_ir};
use crate::json_wire::{WireJson, WireJsonExt, parse_wire_json, req_field};
use archsig_common::canonical::sha256_digest;
use archsig_common::fs::{self as cfs, FsErrorKind};
use std::path::{Path, PathBuf};

fn read_no_symlink(path: &Path) -> IrResult<String> {
    cfs::read_no_symlink(path).map_err(fs_err_to_ir)
}

fn reject_symlink_if_exists(path: &Path) -> IrResult<()> {
    cfs::reject_symlink_if_exists(path).map_err(fs_err_to_ir)
}

fn write_atomic_no_symlink_opts(path: &Path, bytes: &[u8], no_fsync: bool) -> IrResult<()> {
    cfs::write_atomic_no_symlink_opts(path, bytes, no_fsync).map_err(fs_err_to_ir)
}

/// 第 2 段 IR 部分グラフ単位決定論キャッシュのキー（`computations.md §4.3`）。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SubgraphCacheKey {
    pub kind: String,
    pub subgraph_digest: String,
    pub limits_digest: String,
    pub solver_version: String,
}

impl SubgraphCacheKey {
    /// キー全体の正規 SHA-256 hex（先頭 40 文字＋全体または full 64 hex）を返す。
    pub fn cache_digest_hex(&self) -> String {
        let wire = WireJson::obj([
            ("kind", WireJson::Str(self.kind.clone())),
            (
                "subgraph_digest",
                WireJson::Str(self.subgraph_digest.clone()),
            ),
            ("limits_digest", WireJson::Str(self.limits_digest.clone())),
            ("solver_version", WireJson::Str(self.solver_version.clone())),
        ]);
        let full = sha256_digest(wire.to_canonical_json_line().as_bytes());
        full.strip_prefix("sha256:").unwrap_or(&full).to_owned()
    }
}

fn ensure_dir_no_symlink(dir: &Path) -> IrResult<()> {
    cfs::ensure_dir_no_symlink(dir).map_err(|e| match e.kind {
        FsErrorKind::SymlinkRejected => IrError::symlink_rejected(&e.message),
        _ => IrError::io_error(e.message),
    })
}

/// `.archsig/cache/subgraph/<hex>.json` へ正規部分グラフ要約を保存する。
pub fn save_subgraph_cache(
    state_dir: &Path,
    key: &SubgraphCacheKey,
    payload: &WireJson,
) -> IrResult<PathBuf> {
    ensure_dir_no_symlink(state_dir)?;
    let cache_dir = state_dir.join("cache");
    ensure_dir_no_symlink(&cache_dir)?;
    let sub_dir = cache_dir.join("subgraph");
    ensure_dir_no_symlink(&sub_dir)?;
    let hex = key.cache_digest_hex();
    let path = sub_dir.join(format!("{hex}.json"));
    let doc = WireJson::obj([
        ("key_digest", WireJson::Str(format!("sha256:{hex}"))),
        ("kind", WireJson::Str(key.kind.clone())),
        (
            "subgraph_digest",
            WireJson::Str(key.subgraph_digest.clone()),
        ),
        ("solver_version", WireJson::Str(key.solver_version.clone())),
        ("payload", payload.clone()),
    ]);
    let line = doc.try_to_canonical_json_line()?;
    write_atomic_no_symlink_opts(&path, line.as_bytes(), true)?;
    Ok(path)
}

/// `.archsig/cache/subgraph/<hex>.json` から部分グラフ要約を読み込む。
/// 存在しない・破損・キー不一致時は安全に `Ok(None)` を返す（symlink 拒否のみエラー伝播）。
pub fn load_subgraph_cache(state_dir: &Path, key: &SubgraphCacheKey) -> IrResult<Option<WireJson>> {
    reject_symlink_if_exists(state_dir)?;
    let cache_dir = state_dir.join("cache");
    reject_symlink_if_exists(&cache_dir)?;
    let sub_dir = cache_dir.join("subgraph");
    reject_symlink_if_exists(&sub_dir)?;
    let hex = key.cache_digest_hex();
    let path = sub_dir.join(format!("{hex}.json"));
    reject_symlink_if_exists(&path)?;
    if !path.exists() {
        return Ok(None);
    }
    let Ok(text) = read_no_symlink(&path) else {
        return Ok(None);
    };
    let Ok(wire) = parse_wire_json(text.as_bytes()) else {
        return Ok(None);
    };
    let Ok(obj) = wire.as_obj("SubgraphCacheEntry") else {
        return Ok(None);
    };
    let expected_key = format!("sha256:{hex}");
    let rec_key =
        req_field(obj, "key_digest", "SubgraphCacheEntry").and_then(|v| v.as_str("key_digest"));
    let rec_kind = req_field(obj, "kind", "SubgraphCacheEntry").and_then(|v| v.as_str("kind"));
    let rec_sub = req_field(obj, "subgraph_digest", "SubgraphCacheEntry")
        .and_then(|v| v.as_str("subgraph_digest"));
    let rec_ver = req_field(obj, "solver_version", "SubgraphCacheEntry")
        .and_then(|v| v.as_str("solver_version"));
    let Ok(rk) = rec_key else { return Ok(None) };
    let Ok(rkind) = rec_kind else { return Ok(None) };
    let Ok(rsub) = rec_sub else { return Ok(None) };
    let Ok(rver) = rec_ver else { return Ok(None) };
    if rk != expected_key
        || rkind != key.kind
        || rsub != key.subgraph_digest
        || rver != key.solver_version
    {
        return Ok(None);
    }
    let Ok(payload) = req_field(obj, "payload", "SubgraphCacheEntry") else {
        return Ok(None);
    };
    Ok(Some(payload.clone()))
}
