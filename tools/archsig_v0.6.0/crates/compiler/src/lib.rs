//! Stage B-1 パス 1 垂直スライス：統一 IR → 4 検証経路（基本 / partial / safe_scheme / open_repair）。

pub mod poly_lower;
pub mod shigure_bridge;
pub mod verify;
pub mod verify_open_repair;
pub mod verify_open_repair_complex;
pub mod verify_partial;
pub mod verify_partial_lower;
pub mod verify_safe_scheme;

pub use verify::{VerifyRequest, compile_and_run_verify};
