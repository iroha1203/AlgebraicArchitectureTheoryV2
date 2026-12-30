//! `archsig-shigure` 統合テストスイート: `solver_morphism_and_migration`。

mod common;
#[path = "solver_morphism_and_migration/diagram.rs"]
mod diagram;
#[path = "solver_morphism_and_migration/hankel.rs"]
mod hankel;
#[path = "solver_morphism_and_migration/migration_plan.rs"]
mod migration_plan;
#[path = "solver_morphism_and_migration/migration_plan_regressions.rs"]
mod migration_plan_regressions;
#[path = "solver_morphism_and_migration/path.rs"]
mod path;
#[path = "solver_morphism_and_migration/safe_scheme.rs"]
mod safe_scheme;
#[path = "solver_morphism_and_migration/safe_scheme_control.rs"]
mod safe_scheme_control;
#[path = "solver_morphism_and_migration/transfer.rs"]
mod transfer;
