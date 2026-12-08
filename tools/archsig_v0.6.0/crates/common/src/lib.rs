//! 共通の型・canonical表現・入力診断・中断制御。
#[cfg(test)]
extern crate self as archsig_common;
pub mod canonical;
pub mod control;
pub mod fs;
pub mod issue;
pub mod json;
pub mod limits;
pub mod prime;
pub mod shigure_limits;
#[cfg(any(test, feature = "test-support"))]
pub mod test_support;

/// 再帰降下・型検査・評価時のスタック安全化ヘルパ。
/// debug ビルドの 2 MiB ワーカースレッド上でも既定の深さ上限まで安全に到達し、
/// 深さ超過をスタックオーバーフローではなく構造化エラーで返せるようにする。
#[inline]
pub fn maybe_grow_stack<R, F: FnOnce() -> R>(f: F) -> R {
    stacker::maybe_grow(128 * 1024, 2 * 1024 * 1024, f)
}
