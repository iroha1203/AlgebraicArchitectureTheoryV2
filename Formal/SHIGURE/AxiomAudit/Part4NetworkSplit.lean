import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.Ariadne.NetworkSplitClasses
import Formal.SHIGURE.Part4.Ariadne.NetworkSplitData
import Formal.SHIGURE.Part4.Ariadne.NetworkSplitLabels
import Formal.SHIGURE.Part4.Ariadne.NetworkSplitMoves
import Formal.SHIGURE.Part4.Ariadne.NetworkSplitOperations
import Formal.SHIGURE.Part4.Ariadne.NetworkSplitTable
import Formal.SHIGURE.Part4.Ariadne.NetworkSplitWitness

/-! # Kernel audit for the repeated subdivision in Example 11.14 -/

namespace SHIGURE.AxiomAudit.Part4NetworkSplit

/-- The Section 11.9 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Ariadne.Network.expandedUniqueAut,
  SHIGURE.Ariadne.Network.expanded_iso_iff,
  SHIGURE.Ariadne.Network.expandedComponentsEquiv,
  SHIGURE.Ariadne.Network.repeated,
  SHIGURE.Ariadne.Network.firstOp,
  SHIGURE.Ariadne.Network.secondOp,
  SHIGURE.Ariadne.Network.factors,
  SHIGURE.Ariadne.Network.eligible,
  SHIGURE.Ariadne.Network.division,
  SHIGURE.Ariadne.Network.Expanded,
  SHIGURE.Ariadne.Network.contract,
  SHIGURE.Ariadne.Network.contractHom,
  SHIGURE.Ariadne.Network.alpha,
  SHIGURE.Ariadne.Network.beta,
  SHIGURE.Ariadne.Network.contraction,
  SHIGURE.Ariadne.Network.expansion,
  SHIGURE.Ariadne.Network.fixed_label,
  SHIGURE.Ariadne.Network.diagonal,
  SHIGURE.Ariadne.Network.repeated_path,
  SHIGURE.Ariadne.Network.pair_operations,
  SHIGURE.Ariadne.Network.evaluate_pair,
  SHIGURE.Ariadne.Network.expandedCounts,
  SHIGURE.Ariadne.Network.expandedClasses,
  SHIGURE.Ariadne.Network.finite_expanded,
  SHIGURE.Ariadne.Network.expanded_card,
  SHIGURE.Ariadne.Network.expanded_class_table,
  SHIGURE.Ariadne.Network.expanded_counts,
  SHIGURE.Ariadne.Network.two_expansions
]

end SHIGURE.AxiomAudit.Part4NetworkSplit

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4NetworkSplit
