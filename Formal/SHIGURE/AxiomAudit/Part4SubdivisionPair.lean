import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.Ariadne.SubdivisionPairBackward
import Formal.SHIGURE.Part4.Ariadne.SubdivisionPairExample
import Formal.SHIGURE.Part4.Ariadne.SubdivisionPairForward
import Formal.SHIGURE.Part4.Ariadne.SubdivisionPairInverse
import Formal.SHIGURE.Part4.Ariadne.SubdivisionPairIso
import Formal.SHIGURE.Part4.Ariadne.SubdivisionPairLabels
import Formal.SHIGURE.Part4.Ariadne.SubdivisionPairObjects

/-! # Kernel audit for the product groupoid of Theorem 11.12 -/

namespace SHIGURE.AxiomAudit.Part4SubdivisionPair

/-- The Section 11.8 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Ariadne.Subdivision.Factor.pairBackward,
  SHIGURE.Ariadne.Subdivision.Factor.pairBackward_app,
  SHIGURE.Ariadne.Subdivision.Factor.pairBackward_mid,
  SHIGURE.Ariadne.Subdivision.Factor.distinct_repairs,
  SHIGURE.Ariadne.Subdivision.Factor.pairForward,
  SHIGURE.Ariadne.Subdivision.Factor.pairForward_app,
  SHIGURE.Ariadne.Subdivision.Factor.middle_label,
  SHIGURE.Ariadne.Subdivision.Factor.forward_backward,
  SHIGURE.Ariadne.Subdivision.Factor.backward_forward,
  SHIGURE.Ariadne.Subdivision.Factor.pairEquivalence,
  SHIGURE.Ariadne.Subdivision.Factor.pairGroupoid,
  SHIGURE.Ariadne.Subdivision.Factor.pairIso,
  SHIGURE.Ariadne.Subdivision.Factor.oldHom,
  SHIGURE.Ariadne.Subdivision.Factor.oldHom_app,
  SHIGURE.Ariadne.Subdivision.Factor.pairForward_coord,
  SHIGURE.Ariadne.Subdivision.Factor.pairBackward_coord,
  SHIGURE.Ariadne.Subdivision.Factor.pairBackward_segments,
  SHIGURE.Ariadne.Subdivision.Factor.equation,
  SHIGURE.Ariadne.Subdivision.Factor.solutionPair,
  SHIGURE.Ariadne.Subdivision.Factor.repairPair
]

end SHIGURE.AxiomAudit.Part4SubdivisionPair

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4SubdivisionPair
