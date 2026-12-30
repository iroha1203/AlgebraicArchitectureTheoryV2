//! `archsig-shigure` 統合テストスイート: `solver_family_and_observation`。

#[path = "solver_family_and_observation/chevalley.rs"]
mod chevalley;
mod common;
#[path = "solver_family_and_observation/family_audit.rs"]
mod family_audit;
#[path = "solver_family_and_observation/family_existential.rs"]
mod family_existential;
#[path = "solver_family_and_observation/family_observation.rs"]
mod family_observation;
#[path = "solver_family_and_observation/int_obs.rs"]
mod int_obs;
#[path = "solver_family_and_observation/observation.rs"]
mod observation;
#[path = "solver_family_and_observation/open_repair.rs"]
mod open_repair;
#[path = "solver_family_and_observation/repair_obs.rs"]
mod repair_obs;
#[path = "solver_family_and_observation/robustness.rs"]
mod robustness;
#[path = "solver_family_and_observation/visibility.rs"]
mod visibility;
