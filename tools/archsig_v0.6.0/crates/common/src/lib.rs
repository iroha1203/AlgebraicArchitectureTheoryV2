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
