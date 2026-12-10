//! ArchSig v0.6.0 統一評価核（基本 Evaluator・必要観測）。

mod domain_enum;
pub mod error;
pub mod expr;
pub mod observe;
pub mod value_ops;
pub mod verify_eval;

pub use domain_enum::bounded_cartesian_product;
pub use error::{EvalError, EvalResult};
pub use expr::{
    EvalCtx, GuardedEval, eval_expr, eval_guarded_formula, eval_guarded_formula_classified,
    eval_view_call, slot_key_to_ir_type,
};
pub use observe::{
    FieldObserveCosts, NeededObsOutcome, ObservationSuggestion, collect_field_observe_costs,
    plan_needed_observations,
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
