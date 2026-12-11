//! `archsig-lang` 内部向けの非 symlink・サイズ制限付き FS I/O ヘルパ。

use crate::check::resolve_rel_path;
use crate::error::{LangError, LangResult, fs_err_to_lang};
use archsig_common::fs as cfs;
use std::path::Path;

pub(crate) fn read_no_symlink(path: &Path) -> LangResult<String> {
    cfs::read_no_symlink(path).map_err(fs_err_to_lang)
}

pub(crate) fn read_bounded_opt_no_symlink(
    path: &Path,
    max_bytes: Option<u64>,
) -> LangResult<String> {
    match max_bytes {
        Some(limit) => {
            let bytes = cfs::read_bounded_no_symlink(path, limit).map_err(fs_err_to_lang)?;
            String::from_utf8(bytes).map_err(|e| {
                LangError::invalid(
                    "invalid_source_file",
                    format!("file `{}` is not valid UTF-8: {e}", path.display()),
                )
                .with_path(path.display().to_string())
            })
        }
        None => read_no_symlink(path),
    }
}

pub(crate) fn read_rel_bounded_opt_no_symlink(
    base: &Path,
    rel: &str,
    max_bytes: Option<u64>,
) -> LangResult<String> {
    let full = resolve_rel_path(base, rel)?;
    reject_symlink_rel(base, rel)?;
    read_bounded_opt_no_symlink(&full, max_bytes)
}

pub(crate) fn write_atomic_no_symlink_opts(
    path: &Path,
    bytes: &[u8],
    no_fsync: bool,
) -> LangResult<()> {
    cfs::write_atomic_no_symlink_opts(path, bytes, no_fsync).map_err(fs_err_to_lang)
}

pub(crate) fn reject_symlink_if_exists(path: &Path) -> LangResult<()> {
    cfs::reject_symlink_if_exists(path).map_err(fs_err_to_lang)
}

pub(crate) fn reject_symlink_rel(base: &Path, rel: &str) -> LangResult<()> {
    cfs::reject_symlink_rel(base, rel).map_err(fs_err_to_lang)
}
