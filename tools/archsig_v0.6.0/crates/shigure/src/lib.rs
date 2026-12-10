//! SHIGURE 原始表示・多項式条件付き解空間・意味保存変更・相互作用解析クレート。
//!
//! 依存の向きは `archsig-common` → `archsig-shigure` → `archsig-compiler` → `archsig-cli` → `archsig` とし、
//! 統一 I/O 境界を保つ。

pub mod algebra;
pub mod control;
pub mod ir;
pub mod limits;
pub mod solver;
#[cfg(test)]
pub(crate) mod test_support;

pub use limits::{ShigureLimits, ShigureLimitsExt};

pub use solver::{
    solve_artin_task, solve_atlas_task, solve_diagnostics_task, solve_diagram_task,
    solve_hankel_realization_task, solve_integer_obstruction_task, solve_lift_task,
    solve_multi_lift_task, solve_multisource_task, solve_occurrence_task, solve_open_domain_task,
    solve_open_repair_task, solve_partial_task, solve_path_task, solve_quantifier_hierarchy_task,
    solve_revision_task, solve_safe_scheme_task, solve_transfer_task, solve_visibility_task,
};
