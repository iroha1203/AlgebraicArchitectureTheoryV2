//! Stage B-1..B-4 統一コンパイラ：verify（4 経路）＋ solve（7 経路）＋ compose（6 モード）＋ triage / plan-obs / diff。

pub mod compose;
pub mod compose_assemble;
pub mod compose_assemble_nat;
pub mod compose_compare_reading;
pub mod compose_compare_reading_nerve;
pub mod compose_internal_replace;
pub mod compose_merge;
pub mod compose_merge_multi;
pub mod compose_merge_overlap;
pub mod compose_migrate;
pub mod compose_migrate_transfer;
pub mod compose_migrate_tree;
pub mod compose_visibility;
pub mod compose_visibility_affine;
pub mod diff;
pub mod diff_revision;
pub mod diff_revision_lower;
pub mod inv_subject_collect;
pub mod inv_support;
pub mod plan_obs;
pub mod plan_obs_fibers;
pub mod plan_obs_hankel;
pub mod plan_obs_hankel_law;
pub mod plan_obs_interp;
pub mod plan_obs_interp_candidates;
pub mod plan_obs_interp_lower;
pub mod plan_obs_interp_scheme;
pub mod poly_lower;
pub mod shigure_bridge;
pub(crate) mod snapshot_ref_graph;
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
pub mod triage;
pub mod triage_aliases;
pub mod triage_lower;
pub(crate) mod triage_lower_fast;
pub mod verify;
pub mod verify_open_repair;
pub mod verify_open_repair_complex;
pub mod verify_partial;
pub mod verify_partial_lower;
pub mod verify_safe_scheme;

pub use compose::{ComposeMode, ComposeRequest, compile_and_run_compose};
pub use diff::{
    DiffMode, DiffRequest, compile_and_run_diff, compile_and_run_diff_with_dep_mode,
    stale_anchor_keys_from_lock_report, stale_anchors_from_lock_report,
};
pub use inv_support::DepAnalysisMode;
pub use plan_obs::{PlanObsMode, PlanObsRequest, compile_and_run_plan_obs};
pub use solve::{SolveRequest, compile_and_run_solve};
pub use triage::{
    TriageRequest, compile_and_run_triage, compile_and_run_triage_with_dep_mode,
    compile_and_run_triage_with_jobs,
};
pub use verify::{VerifyRequest, compile_and_run_verify, compile_and_run_verify_with_jobs};
