//! 原子的ディレクトリ書込・symlink 拒否・上限付き読込・相対パス正規化（`archsig_common::fs` への薄いラッパ）。

use archsig_common::fs as cfs;
pub use archsig_common::fs::PathOriginBase;
use archsig_ir::error::fs_err_to_ir;
use archsig_ir::{IrError, IrResult};
use std::path::Path;

pub type TlaOutOptions = cfs::OutDirOptions;

pub fn read_bounded_no_symlink(path: &Path, max_bytes: u64) -> IrResult<Vec<u8>> {
    cfs::read_bounded_no_symlink(path, max_bytes).map_err(|e| match e.kind {
        cfs::FsErrorKind::NotRegularFile => IrError::invalid(
            "invalid_input_file",
            format!("`{}` is not a regular file", path.display()),
        ),
        _ => fs_err_to_ir(e),
    })
}

pub fn validate_output_dir(dir: &Path, opts: TlaOutOptions) -> IrResult<()> {
    cfs::validate_output_dir(dir, opts).map_err(fs_err_to_ir)
}

pub fn publish_output_dir(
    dir: &Path,
    files: &[(&str, &[u8])],
    opts: TlaOutOptions,
) -> IrResult<()> {
    cfs::publish_output_dir(dir, files, opts).map_err(fs_err_to_ir)
}

pub fn relative_slash_path(file: &Path, root: Option<&Path>) -> IrResult<String> {
    cfs::relative_slash_path(file, root).map_err(fs_err_to_ir)
}

pub fn relative_slash_path_in_root_or_ws(
    file: &Path,
    root: Option<&Path>,
    ws_dir: Option<&Path>,
) -> IrResult<(String, PathOriginBase)> {
    cfs::relative_slash_path_in_root_or_ws(file, root, ws_dir).map_err(fs_err_to_ir)
}
