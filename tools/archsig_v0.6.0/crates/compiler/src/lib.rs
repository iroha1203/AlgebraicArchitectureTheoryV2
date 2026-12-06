//! Stage B-1 & B-2 統一コンパイラ：verify（4 経路）＋ solve（7 経路）。

pub mod poly_lower;
pub mod shigure_bridge;
pub mod solve;
pub mod solve_algebraic;
pub mod solve_algebraic_finalize;
pub mod solve_diagnose;
pub mod solve_future_req;
pub mod solve_future_req_lower;
pub mod solve_halfspace;
pub mod solve_lower;
pub mod solve_lower_expr;
pub mod solve_lower_scan;
pub mod solve_optimize;
pub mod solve_optimize_lower;
pub mod solve_optimize_math;
pub mod solve_optimize_verify;
pub mod solve_restore;
pub mod verify;
pub mod verify_open_repair;
pub mod verify_open_repair_complex;
pub mod verify_partial;
pub mod verify_partial_lower;
pub mod verify_safe_scheme;

pub use solve::{SolveRequest, compile_and_run_solve};
pub use verify::{VerifyRequest, compile_and_run_verify};
