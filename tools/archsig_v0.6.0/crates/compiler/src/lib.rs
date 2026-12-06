//! Stage B-1..B-3 統一コンパイラ：verify（4 経路）＋ solve（7 経路）＋ compose（6 モード）。

pub mod compose;
pub mod compose_assemble;
pub mod compose_compare_reading;
pub mod compose_internal_replace;
pub mod compose_merge;
pub mod compose_merge_multi;
pub mod compose_migrate;
pub mod compose_migrate_transfer;
pub mod compose_migrate_tree;
pub mod compose_visibility;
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

pub use compose::{ComposeMode, ComposeRequest, compile_and_run_compose};
pub use solve::{SolveRequest, compile_and_run_solve};
pub use verify::{VerifyRequest, compile_and_run_verify};
