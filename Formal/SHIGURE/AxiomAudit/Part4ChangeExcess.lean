import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.DeformationsObstructions.ChangeExcessBoundary
import Formal.SHIGURE.Part4.DeformationsObstructions.ChangeExcessElement
import Formal.SHIGURE.Part4.DeformationsObstructions.ChangeExcessExample
import Formal.SHIGURE.Part4.DeformationsObstructions.ChangeExcessFamily
import Formal.SHIGURE.Part4.DeformationsObstructions.ChangeExcessModel
import Formal.SHIGURE.Part4.DeformationsObstructions.ChangeExcessTensor

/-! # Kernel audit for the intersection quotient in Theorem 12.9 -/

namespace SHIGURE.AxiomAudit.Part4ChangeExcess

/-- The Theorem 12.9 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.LawIntersection.boundaryMap,
  SHIGURE.LawIntersection.boundaryMap_change,
  SHIGURE.LawIntersection.firstMap_change,
  SHIGURE.LawIntersection.quotientTorIso_element,
  SHIGURE.LawIntersection.excessIso_element,
  SHIGURE.LawIntersection.excessIso_pure,
  SHIGURE.LawIntersection.rational_excess,
  SHIGURE.LawIntersection.Family.redundancy_change,
  SHIGURE.LawIntersection.Family.ideal_baseChange,
  SHIGURE.LawIntersection.Family.classical_change,
  SHIGURE.LawIntersection.firstIso,
  SHIGURE.LawIntersection.excessIso,
  SHIGURE.LawIntersection.imageElement,
  SHIGURE.LawIntersection.excessIso_comm,
  SHIGURE.LawIntersection.tensorChange,
  SHIGURE.LawIntersection.tensorChange_element
]

end SHIGURE.AxiomAudit.Part4ChangeExcess

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4ChangeExcess
