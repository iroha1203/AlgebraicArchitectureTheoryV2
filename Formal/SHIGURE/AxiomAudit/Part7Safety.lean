import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part7.UniformPolynomialFiniteness.GuardedOperations
import Formal.SHIGURE.Part7.UniformPolynomialFiniteness.SafetyAffine
import Formal.SHIGURE.Part7.UniformPolynomialFiniteness.SafetyBaseChange
import Formal.SHIGURE.Part7.UniformPolynomialFiniteness.SafetyExamples
import Formal.SHIGURE.Part7.UniformPolynomialFiniteness.SafetyIdeals
import Formal.SHIGURE.Part7.UniformPolynomialFiniteness.SafetyIteration
import Formal.SHIGURE.Part7.UniformPolynomialFiniteness.SafetyQuotients
import Formal.SHIGURE.Part7.UniformPolynomialFiniteness.SafetySchemes

/-! # Kernel audit for maximal safety schemes and the guarded counterexample (Theorem 24.4 to Proposition 24.7) -/

namespace SHIGURE.AxiomAudit.Part7Safety

open PolynomialDynamics

/-- Every proposed length fails at the next step of the same guarded operation. -/
theorem check_guard (B : ℕ) :
    (∀ r ≤ B, (Guarded.step^[r] (B, 0)).2 = 0) ∧ (Guarded.step^[B + 1] (B, 0)).2 = 1 :=
  Guarded.fails_at_next B

#shigure_assert_standard_axioms_of [
  SHIGURE.PolynomialDynamics.Guarded.step,
  SHIGURE.PolynomialDynamics.Guarded.first_violation_one,
  SHIGURE.PolynomialDynamics.Guarded.iterate_le,
  SHIGURE.PolynomialDynamics.Guarded.iterate_succ,
  SHIGURE.PolynomialDynamics.Guarded.fails_at_next,
  SHIGURE.PolynomialDynamics.Guarded.no_uniform_bound,
  SHIGURE.PolynomialDynamics.quotientι,
  SHIGURE.PolynomialDynamics.quotientι_closed,
  SHIGURE.PolynomialDynamics.quotientι_lift_iff,
  SHIGURE.PolynomialDynamics.subobject_le_quotient_iff,
  SHIGURE.PolynomialDynamics.quotientι_test_iff,
  SHIGURE.PolynomialDynamics.quotientι_radical_test_iff,
  SHIGURE.PolynomialDynamics.map_ker_le_of_lift,
  SHIGURE.PolynomialDynamics.spec_square,
  SHIGURE.PolynomialDynamics.spec_pullback,
  SHIGURE.PolynomialDynamics.quotientι_pullback,
  SHIGURE.PolynomialDynamics.quotientChange,
  SHIGURE.PolynomialDynamics.quotientChange_comp_mk,
  SHIGURE.PolynomialDynamics.quotient_pushout,
  SHIGURE.PolynomialDynamics.polynomial_pushout,
  SHIGURE.PolynomialDynamics.stateBase,
  SHIGURE.PolynomialDynamics.quotientChange_comp_stateBase,
  SHIGURE.PolynomialDynamics.state_pushout,
  SHIGURE.PolynomialDynamics.quotientChange_comp_quotientPull,
  SHIGURE.PolynomialDynamics.AffineLine.operation,
  SHIGURE.PolynomialDynamics.AffineLine.residual,
  SHIGURE.PolynomialDynamics.AffineLine.identity,
  SHIGURE.PolynomialDynamics.AffineLine.integer_identity,
  SHIGURE.PolynomialDynamics.AffineLine.pull_identity,
  SHIGURE.PolynomialDynamics.AffineLine.stage_one,
  SHIGURE.PolynomialDynamics.AffineLine.stable_pair,
  SHIGURE.PolynomialDynamics.AffineLine.stable,
  SHIGURE.PolynomialDynamics.AffineLine.allIdeal_eq,
  SHIGURE.PolynomialDynamics.AffineLine.test_iff,
  SHIGURE.PolynomialDynamics.SquareZero.operation,
  SHIGURE.PolynomialDynamics.SquareZero.residual,
  SHIGURE.PolynomialDynamics.SquareZero.square,
  SHIGURE.PolynomialDynamics.SquareZero.linear,
  SHIGURE.PolynomialDynamics.SquareZero.wordPull_eq,
  SHIGURE.PolynomialDynamics.SquareZero.stage_eq,
  SHIGURE.PolynomialDynamics.SquareZero.allIdeal_eq,
  SHIGURE.PolynomialDynamics.SquareZero.mem_linear_iff,
  SHIGURE.PolynomialDynamics.SquareZero.radical_eq_iff,
  SHIGURE.PolynomialDynamics.SquareZero.epsilon,
  SHIGURE.PolynomialDynamics.SquareZero.epsilon_sq,
  SHIGURE.PolynomialDynamics.SquareZero.epsilon_ne_zero_iff,
  SHIGURE.PolynomialDynamics.SquareZero.epsilon_safe,
  SHIGURE.PolynomialDynamics.SquareZero.epsilon_lost,
  SHIGURE.PolynomialDynamics.SquareZero.field_example,
  SHIGURE.PolynomialDynamics.wordIdeal_le_eval_iff,
  SHIGURE.PolynomialDynamics.translation_point,
  SHIGURE.PolynomialDynamics.allIdeal_le_eval_iff,
  SHIGURE.PolynomialDynamics.finite_test_iff_of_ideal_eq,
  SHIGURE.PolynomialDynamics.safe_after_word,
  SHIGURE.PolynomialDynamics.finite_test_iff,
  SHIGURE.PolynomialDynamics.wordIdeal_isLeast,
  SHIGURE.PolynomialDynamics.wordIdeal_map_eq_allIdeal,
  SHIGURE.PolynomialDynamics.wordIdeal_stabilizes,
  SHIGURE.PolynomialDynamics.stage_preimage,
  SHIGURE.PolynomialDynamics.stage_succ_iff,
  SHIGURE.PolynomialDynamics.stage_intersection,
  SHIGURE.PolynomialDynamics.stageπ,
  SHIGURE.PolynomialDynamics.stage_over,
  SHIGURE.PolynomialDynamics.changeStage,
  SHIGURE.PolynomialDynamics.stage_state_pullback,
  SHIGURE.PolynomialDynamics.stage_base_pullback,
  SHIGURE.PolynomialDynamics.stage_stabilizes,
  SHIGURE.PolynomialDynamics.safeMap_base,
  SHIGURE.PolynomialDynamics.safety_base_change,
  SHIGURE.PolynomialDynamics.SquareZero.scheme_eq,
  SHIGURE.PolynomialDynamics.SquareZero.epsilon_test,
  SHIGURE.PolynomialDynamics.SquareZero.scheme_example_iff,
  SHIGURE.PolynomialDynamics.SquareZero.field_scheme_example,
  SHIGURE.PolynomialDynamics.quotient_factor_iff,
  SHIGURE.PolynomialDynamics.wordPoint_iff,
  SHIGURE.PolynomialDynamics.all_words_of_invariant,
  SHIGURE.PolynomialDynamics.quotientPull,
  SHIGURE.PolynomialDynamics.quotientPull_comp_mk,
  SHIGURE.PolynomialDynamics.quotientPull_point,
  SHIGURE.PolynomialDynamics.ker_quotient_point,
  SHIGURE.PolynomialDynamics.ideal_le_iff_points,
  SHIGURE.PolynomialDynamics.stable_iff_points,
  SHIGURE.PolynomialDynamics.safePoint_iff,
  SHIGURE.PolynomialDynamics.stateSpace,
  SHIGURE.PolynomialDynamics.wordMap,
  SHIGURE.PolynomialDynamics.wordMap_nil,
  SHIGURE.PolynomialDynamics.wordMap_append,
  SHIGURE.PolynomialDynamics.wordMap_base,
  SHIGURE.PolynomialDynamics.wordMap_global,
  SHIGURE.PolynomialDynamics.testArrow,
  SHIGURE.PolynomialDynamics.testArrow_word,
  SHIGURE.PolynomialDynamics.stage,
  SHIGURE.PolynomialDynamics.stageι,
  SHIGURE.PolynomialDynamics.stageι_closed,
  SHIGURE.PolynomialDynamics.stage_lift_iff,
  SHIGURE.PolynomialDynamics.le_stage_iff,
  SHIGURE.PolynomialDynamics.stage_test_iff,
  SHIGURE.PolynomialDynamics.stage_nested,
  SHIGURE.PolynomialDynamics.safeMap,
  SHIGURE.PolynomialDynamics.safeMap_comm,
  SHIGURE.PolynomialDynamics.stage_safe_iff,
  SHIGURE.PolynomialDynamics.maximal_invariant,
  SHIGURE.PolynomialDynamics.stage_isGreatest
]

end SHIGURE.AxiomAudit.Part7Safety

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part7Safety
