//! Stage B-1..B-4 統一コンパイラ：verify（4 経路）＋ solve（7 経路）＋ compose（6 モード）＋ triage / plan-obs / diff。

pub(crate) mod compose;
pub(crate) mod diff;
pub(crate) mod inv_subject_collect;
pub(crate) mod inv_support;
pub(crate) mod ir_resolve;
pub(crate) mod outcome_finalize;
pub(crate) mod parallel_pool;
pub(crate) mod partial_quantifier;
pub(crate) mod plan_obs;
pub(crate) mod poly_lower;
pub(crate) mod revision_lowerer;
pub(crate) mod shigure_bridge;
pub(crate) mod shigure_silence;
pub(crate) mod snapshot_ref_graph;
pub(crate) mod solve;
pub(crate) mod triage;
pub(crate) mod typed_expr_specialize;
pub(crate) mod verify;

pub use compose::{ComposeMode, ComposeRequest, compile_and_run_compose};
pub use diff::{
    DiffMode, DiffRequest, compile_and_run_diff, compile_and_run_diff_with_dep_mode,
    stale_anchor_keys_from_lock_report, stale_anchors_from_lock_report,
};
pub use inv_support::DepAnalysisMode;
pub use plan_obs::{PlanObsGoal, PlanObsMode, PlanObsRequest, compile_and_run_plan_obs};
pub use shigure_bridge::CompileCtx;
pub use solve::ariadne_cache::SubgraphCacheStats;
pub use solve::ariadne_solve::{
    AriadneBenchRun, EliminationStrategy, run_ariadne_optimize_scope_with_stats,
    select_elimination_strategy,
};
pub use solve::why_not::{
    ParsedWhyNotAssignment, parse_why_not_assignments, typecheck_why_not_assignments,
};
pub use solve::{
    SolveMode, SolveRequest, SolveRequestInput, WhyNotAssignment, compile_and_run_solve,
    compile_and_run_solve_with_jobs,
};
pub use triage::{
    TriageRequest, compile_and_run_triage, compile_and_run_triage_with_dep_mode,
    compile_and_run_triage_with_jobs,
};
pub use verify::{
    VerifyMode, VerifyRequest, ViolationLimit, compile_and_run_verify,
    compile_and_run_verify_with_jobs,
};

/// 指定スナップショット名（未指定時は IR 内の単一/デフォルトスナップショット）を解決する。
pub fn resolve_target_snapshot_for_ir(
    ir: &archsig_ir::UnifiedIr,
    snapshot: Option<&str>,
) -> archsig_ir::IrResult<String> {
    archsig_eval::resolve_target_snapshot(ir, snapshot).map_err(shigure_bridge::eval_err_to_ir)
}
