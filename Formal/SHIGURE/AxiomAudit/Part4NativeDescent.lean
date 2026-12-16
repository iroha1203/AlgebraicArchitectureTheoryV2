import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.DoubleDescent.NativeDescentCarrier
import Formal.SHIGURE.Part4.DoubleDescent.NativeDescentComponent
import Formal.SHIGURE.Part4.DoubleDescent.NativeDescentExamples
import Formal.SHIGURE.Part4.DoubleDescent.NativeDescentInverse
import Formal.SHIGURE.Part4.DoubleDescent.NativeDescentMaps
import Formal.SHIGURE.Part4.DoubleDescent.NativeDescentTransition

/-! # Kernel audit for native arrows and carrier identifications in Theorem 10.3 -/

namespace SHIGURE.AxiomAudit.Part4NativeDescent

/-- The Theorem 10.3 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Inclusion.Native.carrier,
  SHIGURE.Inclusion.Native.carrier_chosen,
  SHIGURE.Inclusion.Native.carrier_omitted,
  SHIGURE.Inclusion.Native.transfer,
  SHIGURE.Inclusion.Native.identify,
  SHIGURE.Inclusion.Native.identify_transition,
  SHIGURE.Inclusion.Native.identify_symm,
  SHIGURE.Inclusion.Native.component,
  SHIGURE.Inclusion.Native.component_id,
  SHIGURE.Inclusion.Native.component_comp,
  SHIGURE.Inclusion.Native.component_pull,
  SHIGURE.Inclusion.Native.Example.recover,
  SHIGURE.Inclusion.Native.Example.reject,
  SHIGURE.Inclusion.Native.Example.map,
  SHIGURE.Inclusion.Native.Example.retained_two,
  SHIGURE.Inclusion.Native.isIso_iff_isIso_restrict,
  SHIGURE.Inclusion.Native.isIso_assemble,
  SHIGURE.Inclusion.Native.inv_assemble_piece,
  SHIGURE.Inclusion.Native.matchingMap,
  SHIGURE.Inclusion.Native.assemble,
  SHIGURE.Inclusion.Native.assemble_piece,
  SHIGURE.Inclusion.Native.comparison_assemble,
  SHIGURE.Inclusion.Native.comparisonFull,
  SHIGURE.Inclusion.Native.homEquiv,
  SHIGURE.Inclusion.Native.sortContext,
  SHIGURE.Inclusion.Native.retained,
  SHIGURE.Inclusion.Native.inside,
  SHIGURE.Inclusion.Native.pieceModel,
  SHIGURE.Inclusion.Native.transition,
  SHIGURE.Inclusion.Native.transition_eq,
  SHIGURE.Inclusion.Native.transition_self,
  SHIGURE.Inclusion.Native.transition_comp
]

end SHIGURE.AxiomAudit.Part4NativeDescent

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4NativeDescent
