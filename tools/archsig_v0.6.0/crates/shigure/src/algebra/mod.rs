//! 多項式・ideal 計算核（Step 2 実装）。
//!
//! 責務:
//! - `scalar`: Z / Q / F_p の正確な係数演算（`Rat`, `FpElem`, `RingCoeff`）
//! - `poly`: 単項式・変数順序・多変数多項式 `Poly<C>` と `PolyExpr` 展開
//! - `groebner`: Q 上の cofactor 追跡付き Gröbner 基底、witness 付き ideal 所属、
//!   Rabinowitsch 可逆条件、商環上の ideal 所属層別（G-141 D5）
//! - `linear`: Q アフィン（RREF）、Z アフィン（Smith 標準形）、F_p 有限全列挙、
//!   および係数域・点集合域に応じた沈黙判定（G-141 D4–D6）
//! - `interaction`: 座標面支持による相互作用参加変数数 r と極小不成立部分族（G-141 F10–F12）

pub mod ariadne;
pub mod ariadne_dual;
pub mod artin;
pub mod artin_quotient;
pub mod coalgebra;
pub mod cochain;
pub mod congruence;
pub mod constructible;
pub mod constructible_image;
pub mod derived_tor1;
pub mod fp_solve;
pub(crate) mod fp_univariate;
pub mod groebner;
pub mod groebner_field;
mod groebner_ops;
pub mod groebner_z;
pub mod halfspace;
pub mod hensel;
pub mod hitting_set;
pub mod holonomy_h2;
mod holonomy_h2_abelian;
pub mod ideal_compare;
pub mod interaction;
pub mod linear;
pub mod modular_domain_tor;
mod normalization_section;
pub mod partition;
pub mod poly;
pub mod poly_expr;
pub mod quotient;
pub mod quotient_norm;
pub mod scalar;
pub mod scalar_lit;
pub mod snf;
pub(crate) mod snf_inv;
pub mod spectral_monodromy;
mod spectral_monodromy_poly;
pub mod system_solve;
pub mod syzygy;
pub mod tower_lim1;
mod tower_lim1_z;

#[cfg(test)]
mod tests;
#[cfg(test)]
mod tests_constructible;
#[cfg(test)]
mod tests_issue6930;
#[cfg(test)]
mod tests_issue6931;
#[cfg(test)]
mod tests_issue6932;
#[cfg(test)]
mod tests_issue6933;
#[cfg(test)]
mod tests_limits;
#[cfg(test)]
mod tests_phase4;
#[cfg(test)]
mod tests_phase5;

pub use ariadne::{
    AriadneLocalSummary, AriadneMergeNode, AriadnePatchInput, AriadneTreeResult,
    build_ariadne_merge_tree, eliminate_local_patch, partition_patch_vars,
    recover_global_kernel_basis, recover_global_solution, synthesize_ariadne_with_tree,
    synthesize_merge_children, verify_ariadne_global_solution,
};
pub use ariadne_dual::{
    AriadneDualClassification, AriadneDualObstruction, AriadneScopeSolution, ScopeFeasibility,
    align_root_system, compute_dual_minimal_scopes, evaluate_scope_feasibility,
};
pub use artin::{
    AffineSolutionField, DEFAULT_MAX_ARTIN_DIM, FiniteAlgebra, LocalArtinQuotient, RrefResult,
    SquareZeroExtension, enumerate_monomials_up_to, rref_field, solve_affine_field,
};
pub use coalgebra::{
    CoalgebraEmptyOutcome, IdempotentChoiceSpec, build_idempotent_constraints_polyexpr,
    build_idempotent_polys, check_coalgebra_global_emptiness_fp,
    check_coalgebra_global_emptiness_q, linearize_branch_polyexpr, unique_indicator_names,
    verify_idempotent_point,
};
pub use cochain::{
    CochainComplex, CochainMap, CocycleCheckField, CocycleCheckZ, CohomologyGroup, FieldCohomology,
    InducedCohomologyMapField, InducedDegreeMap, IntegerCohomology, SmithFormZ, mat_mul, mat_vec,
    smith_normal_form_z,
};
pub use constructible::{ConstructibleSet, DEFAULT_MAX_CONSTRUCTIBLE_STRATA, LocallyClosedStratum};
pub use constructible_image::{
    DEFAULT_MAX_IMAGE_BRANCHES, DEFAULT_MAX_IMAGE_Y_PAIRS, project_constructible_set,
    project_stratum_image,
};

pub use congruence::{
    CollisionKind, CollisionWitness, CongruenceClosureResult, CongruenceInput, CongruenceSort,
    DEFAULT_MAX_CONGRUENCE_STEPS, DerivationReason, DerivationStep, OpOutputRecord,
    PredicateRecord, PredicateRecordKind, compute_congruence_closure, verify_collision_witness,
};
pub use derived_tor1::{DerivedTor1Report, analyze_derived_intersection_tor1};
pub use fp_solve::{
    FpAlgebraicOutcome, QuotientStratumFp, decide_fp_ideal_membership,
    quotient_membership_locus_fp, solve_fp_algebraic,
};
pub use groebner::{
    DEFAULT_MAX_BUCHBERGER_PAIRS, GroebnerBasis, MembershipResult, RabinowitschResult, TrackedPoly,
    rabinowitsch_solve,
};
pub use groebner_field::{
    GroebnerBasisField, MembershipResultField, RabinowitschResultField, TrackedPolyField,
    rabinowitsch_solve_field_with_limits,
};
pub use groebner_z::{MembershipResultZ, StrongGroebnerBasisZ, TrackedPolyZ};
pub use halfspace::{
    FarkasCertificate, HalfspaceConstraint, HalfspaceOutcome, solve_rational_halfspace,
};
pub use hensel::{
    HenselLocalObstruction, HenselNewtonWitness, try_hensel_newton_root_q,
    try_hensel_newton_root_z, try_prime_power_refutation_z,
};
pub use hitting_set::{
    DEFAULT_MAX_HITTING_SET_RESULTS, DEFAULT_MAX_HITTING_SET_STEPS, HittingSetInput,
    HittingSetOutcome, enumerate_minimal_hitting_sets, verify_minimal_hitting_sets,
};
pub use holonomy_h2::{
    ComponentHolonomySummary, GroupSectionStatus, HolonomyH2Report, LiftedElementWitness,
    ProtocolEdgeSpec, ReversibleProtocolSpec, VisibleSymGenSpec, analyze_holonomy_and_h2,
};
pub use ideal_compare::{
    AffineSpacePair, SpaceDiffKind, SpaceEquivOutcome, canonical_poly_key_z,
    compare_affine_field_spaces, compare_affine_z_spaces, compare_nonlinear_field_ideals,
    compare_nonlinear_z_sets_equivalent,
};
pub use interaction::{
    analyze_coordinate_interaction, analyze_interaction_on_face, require_closed_for_interaction,
};
pub use linear::{
    AffineSolutionQ, AffineSolutionZ, DEFAULT_MAX_FP_POINTS, FpEnumerationResult,
    SystemPointOutcome, solve_affine_q, solve_affine_z, solve_fp_enumeration,
    solve_polynomial_system_q,
};
pub use modular_domain_tor::{
    ModularDomainReport, ModularDomainSpec, ValueDescentFailure, analyze_modular_domain_transport,
};
pub use partition::{
    BaseReading, DEFAULT_MAX_SET_PARTITIONS, PartialOpTable, PartialRelTable,
    PartitionRefinementResult, RefinementInput, SeparatingContext, SeparatingWitness,
    enumerate_set_partitions, partition_refines, refine_partition,
};
pub use poly::{AlgebraError, ExprBindings, Monomial, Poly, VarOrder, try_affine_rows};
pub use quotient::{
    DEFAULT_MAX_QUOTIENT_BRANCHES, DEFAULT_MAX_QUOTIENT_Y_PAIRS, QuotientStratum,
    quotient_membership_locus,
};
pub use quotient_norm::{
    InfoLossWitness, NaturalityWitness, NormalizationSectionReport, PartialConflictReason,
    PartialOpCounterexample, PartialOpSystem, PartialUnaryOp, SectionObstruction,
    TotalizedQuotientReport, analyze_normalization_section, analyze_totalized_quotient,
};
pub use scalar::{FpElem, Rat, RingCoeff};
pub use scalar_lit::{
    PolyVarRef, compute_field_kernel_lits, eval_poly_expr_at_checked, map_poly_vars,
    mat_vec_mul_lits, subst_poly_lits, subst_poly_params, subst_poly_state_vars,
};
pub use snf::{SnfFactorizationQ, SnfFactorizationZ, SnfRhsSolutionQ, SnfRhsSolutionZ};
pub use spectral_monodromy::{
    MonodromySelectionReport, SpectralComparisonReport, analyze_parametric_monodromy_q,
    char_poly_ring, compare_spectral_patches, prod_char_poly_q,
};
pub use system_solve::{
    FpSolveMode, SystemCascadeOptions, SystemCascadeOutcome, SystemEmptyWitness,
    SystemQSuccessWitness, SystemZSuccessWitness, sample_affine_points_q, sample_affine_points_z,
    solve_fp_system_cascade, solve_poly_expr_system_cascade, solve_q_system_cascade,
    solve_z_system_cascade,
};
pub use syzygy::{
    DEFAULT_MAX_SYZYGY_PAIRS, FieldCoeff, SyzygyModule, compute_syzygies_field, compute_syzygies_z,
    ideal_membership_field, jacobian_polys,
};
pub use tower_lim1::{
    PeriodicTowerSpec, TowerLim1Report, TowerLim1Status, TowerStepSpec, analyze_periodic_tower_lim1,
};

/// 単項式順序の種別。
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum MonomialOrder {
    /// Graded reverse lexicographic order（既定の Gröbner 基底順序）。
    Grevlex,
    /// Lexicographic order（消去・逐次復元用）。
    Lex,
}
