//! ArchSig v0.6.0 統一評価核（基本 Evaluator・有限修復・組立統合・必要観測・fiber 十分性）。

pub mod assemble;
mod domain_enum;
pub mod error;
pub mod expr;
pub mod observe;
pub mod overlay;
pub mod repair;
pub(crate) mod repair_decomp;
pub(crate) mod repair_decomp_graph;
mod repair_helpers;
pub mod value_ops;
pub mod verify_eval;

pub use assemble::{AssembleOutcome, AssembleStatus, AssembledSubject, assemble_snapshots};
pub use domain_enum::bounded_cartesian_product;
pub use error::{EvalError, EvalResult};
pub use expr::{
    EvalCtx, GuardedEval, eval_expr, eval_guarded_formula, eval_guarded_formula_classified,
    slot_key_to_ir_type,
};
pub use observe::{
    FieldObserveCosts, NeededObsOutcome, ObservationSuggestion, collect_field_observe_costs,
    plan_needed_observations,
};
pub use overlay::{
    OverlayEntry, OverlayFieldState, SnapshotOverlay, decode_wire_ir_value,
    decode_wire_opt_ir_value, encode_ir_value, encode_opt_ir_value, extract_overlay_from_handle,
};
pub use repair::{
    FiniteRepairOptions, FiniteRepairOutcome, FiniteRepairSolution, FiniteRepairStatus,
    collect_fixed_slots, solve_finite_repair, solve_finite_repair_with_bindings,
    solve_finite_repair_with_options,
};
pub use repair_helpers::{
    ChangeSlotInfoOutcome, FiniteChangeSlotInfo, FiniteOverlayCheckOutcome, OverlayGoalCheckArgs,
    WhenTuples, check_fixed_views_and_goals_on_overlay,
    check_fixed_views_and_goals_with_bound_views, collect_change_slot_info,
    collect_effective_targets, collect_finite_entity_tuples, evaluate_change_when,
};
pub use value_ops::{
    EvalTrace, EvalVal, SlotKey, format_ir_value, normalize_value_for_type, values_equal,
};
pub use verify_eval::{
    DEFAULT_MAX_VIOLATIONS, InvariantEvalOutcome, InvariantStatus, VerifyEvalOptions,
    ViewEvalOutcome, ViolationLimit, ViolationRecord, enumerate_domain_values, evaluate_invariants,
    evaluate_invariants_with_jobs, evaluate_invariants_with_limit, evaluate_view,
    resolve_invariant, resolve_target_snapshot, resolve_view_decl,
};
