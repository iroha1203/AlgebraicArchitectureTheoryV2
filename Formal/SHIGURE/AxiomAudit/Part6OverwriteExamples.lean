import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part6.OverwritePareto.Examples.Chain
import Formal.SHIGURE.Part6.OverwritePareto.Examples.Costs
import Formal.SHIGURE.Part6.OverwritePareto.Examples.Counterexample
import Formal.SHIGURE.Part6.OverwritePareto.Examples.Independent
import Formal.SHIGURE.Part6.OverwritePareto.Examples.Parallel
import Formal.SHIGURE.Part6.OverwritePareto.Examples.Queries
import Formal.SHIGURE.Part6.OverwritePareto.Examples.Translation

/-! # Kernel audit for adaptive and static costs of concrete overwrites -/

namespace SHIGURE.AxiomAudit.Part6OverwriteExamples

open Ariadne.Overwrite
open scoped SHIGURE.Ariadne.Overwrite

/-- Example 21.29. The entire output for the second edge is forced. -/
theorem check_forced {R : Type} [CommRing R] (v : R) (z : Option (↥second → R)) :
    ((Chain.data R).overwriteSystem second).Valid v z ↔ z = some (fun _ => -v) :=
  Chain.valid_second_iff R v z

#shigure_assert_standard_axioms_of [
  SHIGURE.Ariadne.Overwrite.Chain.valid_second_iff,
  SHIGURE.Ariadne.Overwrite.Chain.incompatible_second,
  SHIGURE.Ariadne.Overwrite.Chain.correct_second,
  SHIGURE.Ariadne.Overwrite.Chain.cost_second,
  SHIGURE.Ariadne.Overwrite.Chain.cost_both,
  SHIGURE.Query.Decision.costs_zero_of_common,
  SHIGURE.Query.Decision.readAndDecode,
  SHIGURE.Query.Decision.runs_readAndDecode,
  SHIGURE.Query.Decision.correct_readAndDecode,
  SHIGURE.Query.Decision.price_le_worstCost_of_incompatible,
  SHIGURE.Query.Decision.costs_of_single_reading,
  SHIGURE.Ariadne.Overwrite.Independent.recheck,
  SHIGURE.Ariadne.Overwrite.Independent.old_rule_fails,
  SHIGURE.Ariadne.Overwrite.Independent.cost_noneSet,
  SHIGURE.Ariadne.Overwrite.Independent.incompatible_first,
  SHIGURE.Ariadne.Overwrite.Independent.first_answer,
  SHIGURE.Ariadne.Overwrite.Independent.correct_first,
  SHIGURE.Ariadne.Overwrite.Independent.cost_first,
  SHIGURE.Ariadne.Overwrite.Independent.increase,
  SHIGURE.Ariadne.Overwrite.Independent.residuals,
  SHIGURE.Ariadne.Overwrite.Independent.answer,
  SHIGURE.Ariadne.Overwrite.Independent.answer_zero,
  SHIGURE.Ariadne.Overwrite.Independent.answer_one,
  SHIGURE.Ariadne.Overwrite.Independent.solv_noneSet,
  SHIGURE.Ariadne.Overwrite.Independent.valid_noneSet_iff,
  SHIGURE.Ariadne.Overwrite.Independent.first_success_iff,
  SHIGURE.Ariadne.Overwrite.Independent.solv_first,
  SHIGURE.Ariadne.Overwrite.Independent.valid_first_iff,
  SHIGURE.Ariadne.Overwrite.Parallel.cost_noneSet,
  SHIGURE.Ariadne.Overwrite.Parallel.first_answer,
  SHIGURE.Ariadne.Overwrite.Parallel.correct_first,
  SHIGURE.Ariadne.Overwrite.Parallel.incompatible_first,
  SHIGURE.Ariadne.Overwrite.Parallel.cost_first,
  SHIGURE.Ariadne.Overwrite.Parallel.cost_both,
  SHIGURE.Ariadne.Overwrite.Parallel.permitted_cost,
  SHIGURE.Ariadne.Overwrite.reading,
  SHIGURE.Ariadne.Overwrite.reading_eq,
  SHIGURE.Ariadne.Overwrite.Chain.reading_f,
  SHIGURE.Ariadne.Overwrite.Parallel.reading_eq_input,
  SHIGURE.Ariadne.Overwrite.Independent.reading_g,
  SHIGURE.Ariadne.Overwrite.Parallel.additive,
  SHIGURE.Ariadne.Overwrite.Parallel.additive_valid_iff,
  SHIGURE.Ariadne.Overwrite.Parallel.additive_both_iff,
  SHIGURE.Ariadne.Overwrite.Parallel.additive_first_iff,
  SHIGURE.Ariadne.Overwrite.Parallel.additive_zero,
  SHIGURE.Ariadne.Overwrite.Parallel.additive_cost,
  SHIGURE.Ariadne.Overwrite.Parallel.additive_lt_first
]

end SHIGURE.AxiomAudit.Part6OverwriteExamples

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part6OverwriteExamples
