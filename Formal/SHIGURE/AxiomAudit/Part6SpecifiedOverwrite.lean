import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part6.OverwritePareto.Specified.Answers
import Formal.SHIGURE.Part6.OverwritePareto.Specified.Comparison
import Formal.SHIGURE.Part6.OverwritePareto.Specified.Costs
import Formal.SHIGURE.Part6.OverwritePareto.Specified.Dual
import Formal.SHIGURE.Part6.OverwritePareto.Specified.Examples
import Formal.SHIGURE.Part6.OverwritePareto.Specified.Finite
import Formal.SHIGURE.Part6.OverwritePareto.Specified.Impossible
import Formal.SHIGURE.Part6.OverwritePareto.Specified.Input
import Formal.SHIGURE.Part6.OverwritePareto.Specified.Kernel
import Formal.SHIGURE.Part6.OverwritePareto.Specified.Matrix
import Formal.SHIGURE.Part6.OverwritePareto.Specified.Network

/-! # Kernel audit for specified replacements and the output kernel test -/

namespace SHIGURE.AxiomAudit.Part6SpecifiedOverwrite

open Ariadne.Overwrite
open scoped SHIGURE.Ariadne.Overwrite

/-- An integer example for Theorem 21.28, equation (21.21).
Parity cannot determine the required integer replacement. -/
theorem check_parity :
    ¬ Query.Selects (fun x : {v : ℤ | v - 0 ∈ (⊤ : AddSubgroup ℤ)} => (x.val : ZMod 2))
      (fun x => ((Parallel.data ℤ).overwriteSystem first).Valid x.val) :=
  Parallel.parity_not_selects

#shigure_assert_standard_axioms_of [
  SHIGURE.Ariadne.Network.Primitives.overwrite_valid_physical,
  SHIGURE.Ariadne.Network.Primitives.overwrite_fiber_iff,
  SHIGURE.Ariadne.Network.Primitives.overwrite_common_iff,
  SHIGURE.Ariadne.Network.Primitives.overwrite_empty_iff,
  SHIGURE.Ariadne.Network.Primitives.overwrite_hidden_mono,
  SHIGURE.Ariadne.Network.Primitives.overwrite_selects_subset,
  SHIGURE.Ariadne.Network.Primitives.overwrite_costs_anti,
  SHIGURE.Ariadne.Network.Primitives.overwrite_counts_anti,
  SHIGURE.Ariadne.Network.Primitives.overwrite_counts,
  SHIGURE.Ariadne.Network.Primitives.overwrite_costs,
  SHIGURE.Ariadne.Network.Primitives.overwrite_infinite_iff,
  SHIGURE.Ariadne.Network.Primitives.overwrite_optimal,
  SHIGURE.Correction.rank_le_card_of_finite_range,
  SHIGURE.Correction.exists_rank_cover_of_finite_target,
  SHIGURE.Correction.dual_minima_of_finite_target,
  SHIGURE.Ariadne.Network.Primitives.overwrite_dual_counts,
  SHIGURE.Ariadne.Network.Primitives.overwrite_dual_costs,
  SHIGURE.Ariadne.Network.Primitives.overwrite_dual_optimal,
  SHIGURE.Ariadne.Overwrite.Parallel.first_soluble,
  SHIGURE.Ariadne.Overwrite.Parallel.integer_selects,
  SHIGURE.Ariadne.Overwrite.Parallel.parity_not_selects,
  SHIGURE.Ariadne.Overwrite.Parallel.parity_decides,
  SHIGURE.Ariadne.Overwrite.Parallel.sufficient_strict,
  SHIGURE.Ariadne.Overwrite.Parallel.dual_one,
  SHIGURE.Ariadne.Overwrite.Parallel.extra_row_iff,
  SHIGURE.Ariadne.Overwrite.Independent.hidden_impossible,
  SHIGURE.Ariadne.Overwrite.Commutation.cells,
  SHIGURE.Ariadne.Overwrite.Commutation.data,
  SHIGURE.Ariadne.Overwrite.Commutation.laws_iff,
  SHIGURE.Ariadne.Overwrite.Commutation.slope_changes_kernel,
  SHIGURE.Ariadne.Overwrite.Commutation.selection_vs_fixed,
  SHIGURE.Ariadne.Network.Primitives.exists_overwrite_rows,
  SHIGURE.Ariadne.Network.Primitives.overwrite_ker_iff_finite,
  SHIGURE.Ariadne.Network.Primitives.overwrite_valid_iff_none,
  SHIGURE.Ariadne.Network.Primitives.overwrite_impossible,
  SHIGURE.Ariadne.Network.Primitives.overwrite_impossible_costs,
  SHIGURE.Ariadne.Network.Primitives.read_on_inputs,
  SHIGURE.Ariadne.Network.Primitives.overwrite_read_kernel,
  SHIGURE.Ariadne.Network.Primitives.overwrite_read_cost,
  SHIGURE.Ariadne.Network.Primitives.overwrite_native_queries,
  SHIGURE.Ariadne.Network.Primitives.overwrite_solvable_of_laws,
  SHIGURE.Ariadne.Network.Primitives.overwrite_kernel,
  SHIGURE.Ariadne.Network.Primitives.overwrite_decision_kernel,
  SHIGURE.Ariadne.Network.Primitives.overwrite_selects_iff,
  SHIGURE.Ariadne.Network.Primitives.overwrite_integer_kernel,
  SHIGURE.Ariadne.Network.Primitives.matrixB_eq_comp,
  SHIGURE.Ariadne.Network.Primitives.matrixB_ker,
  SHIGURE.Ariadne.Network.Primitives.overwrite_rows,
  SHIGURE.Ariadne.Network.Primitives.overwrite_count_matrix,
  SHIGURE.Ariadne.Network.Primitives.overwrite_constrained_kernel,
  SHIGURE.Ariadne.Network.Primitives.overwrite_chosen_kernel,
  SHIGURE.Ariadne.Network.Primitives.overwrite_selects_slopes_iff
]

end SHIGURE.AxiomAudit.Part6SpecifiedOverwrite

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part6SpecifiedOverwrite
