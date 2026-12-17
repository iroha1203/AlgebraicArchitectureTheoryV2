import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.Ariadne.NetworkDualAlways
import Formal.SHIGURE.Part4.Ariadne.NetworkDualColumns
import Formal.SHIGURE.Part4.Ariadne.NetworkDualData
import Formal.SHIGURE.Part4.Ariadne.NetworkDualFamily
import Formal.SHIGURE.Part4.Ariadne.NetworkDualMinimal
import Formal.SHIGURE.Part4.Ariadne.NetworkDualProjection
import Formal.SHIGURE.Part4.Ariadne.NetworkDualQuotient
import Formal.SHIGURE.Part4.Ariadne.NetworkDualSplit
import Formal.SHIGURE.Part4.Ariadne.NetworkDualStraight

/-! # Kernel audit for the complete dual classification of Example 11.14 -/

namespace SHIGURE.AxiomAudit.Part4NetworkDual

/-- The Section 11.9 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Ariadne.Network.Core,
  SHIGURE.Ariadne.Network.fromPair,
  SHIGURE.Ariadne.Network.no_candidate,
  SHIGURE.Ariadne.Network.core_matrix,
  SHIGURE.Ariadne.Network.core_pair,
  SHIGURE.Ariadne.Network.entry_slot_other,
  SHIGURE.Ariadne.Network.column_b,
  SHIGURE.Ariadne.Network.column_c,
  SHIGURE.Ariadne.Network.facesLine,
  SHIGURE.Ariadne.Network.entryAt,
  SHIGURE.Ariadne.Network.full_matrix,
  SHIGURE.Ariadne.Network.both_detected,
  SHIGURE.Ariadne.Network.full_family,
  SHIGURE.Ariadne.Network.demand_zero,
  SHIGURE.Ariadne.Network.empty_family,
  SHIGURE.Ariadne.Network.minimal_nonempty,
  SHIGURE.Ariadne.Network.minimal_off,
  SHIGURE.Ariadne.Network.minimal_on,
  SHIGURE.Ariadne.Network.minimal_changed,
  SHIGURE.Ariadne.Network.target_pair,
  SHIGURE.Ariadne.Network.projected_target,
  SHIGURE.Ariadne.Network.projected_column,
  SHIGURE.Ariadne.Network.candidate_onto,
  SHIGURE.Ariadne.Network.difference,
  SHIGURE.Ariadne.Network.difference_onto,
  SHIGURE.Ariadne.Network.difference_kernel,
  SHIGURE.Ariadne.Network.obstructionLine,
  SHIGURE.Ariadne.Network.obstruction_project,
  SHIGURE.Ariadne.Network.splitLine,
  SHIGURE.Ariadne.Network.split_target,
  SHIGURE.Ariadne.Network.split_column,
  SHIGURE.Ariadne.Network.split_minimal,
  SHIGURE.Ariadne.Network.changedBlock,
  SHIGURE.Ariadne.Network.changed_onto,
  SHIGURE.Ariadne.Network.changed_zero
]

end SHIGURE.AxiomAudit.Part4NetworkDual

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4NetworkDual
