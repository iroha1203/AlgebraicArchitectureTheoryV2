//! `archsig-shigure` 統合テストスイート: `solver_lift_and_diagnostics`。

#[path = "solver_lift_and_diagnostics/artin.rs"]
mod artin;
#[path = "solver_lift_and_diagnostics/atlas.rs"]
mod atlas;
mod common;
#[path = "solver_lift_and_diagnostics/diagnostics.rs"]
mod diagnostics;
#[path = "solver_lift_and_diagnostics/lift.rs"]
mod lift;
#[path = "solver_lift_and_diagnostics/lift_boundary.rs"]
mod lift_boundary;
#[path = "solver_lift_and_diagnostics/multi_lift.rs"]
mod multi_lift;
