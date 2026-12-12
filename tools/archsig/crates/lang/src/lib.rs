//! ArchSig v0.6.0 統一入力 DSL（Workspace / Schema / Law / ArchMap / Lock）フロントエンド。

pub mod ast;
pub mod check;
pub mod digest;
pub mod error;
pub mod fmt;
pub(crate) mod fs_io;
pub mod lexer;
pub mod lock;
pub mod parser;
pub mod record;
pub mod source_cache;
pub mod span;
#[cfg(any(test, feature = "test-support"))]
pub mod test_support;
pub mod typed;
