import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.DeformationsObstructions.JointDerived
import Formal.SHIGURE.Part4.DeformationsObstructions.JointExampleLaw
import Formal.SHIGURE.Part4.DeformationsObstructions.JointExamples
import Formal.SHIGURE.Part4.DeformationsObstructions.JointFamily
import Formal.SHIGURE.Part4.DeformationsObstructions.JointGenerators
import Formal.SHIGURE.Part4.DeformationsObstructions.JointPoints

/-! # Kernel audit for the primitive families of Theorem 12.9 -/

namespace SHIGURE.AxiomAudit.Part4Joint

/-- The Theorem 12.9 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.LawIntersection.Family.intersection,
  SHIGURE.LawIntersection.Family.classical,
  SHIGURE.LawIntersection.Family.classical_evaluation,
  SHIGURE.LawIntersection.Family.cohomology,
  SHIGURE.LawIntersection.Family.redundancy,
  SHIGURE.LawIntersection.Family.classical_iff,
  SHIGURE.LawIntersection.Family.sufficient,
  SHIGURE.LawIntersection.Family.coordinateLaw,
  SHIGURE.LawIntersection.Family.coordinate,
  SHIGURE.LawIntersection.Family.coordinate_ideal,
  SHIGURE.LawIntersection.Family.coordinates_iff,
  SHIGURE.LawIntersection.Family.repeated,
  SHIGURE.LawIntersection.Family.distinct,
  SHIGURE.LawIntersection.Family,
  SHIGURE.LawIntersection.Family.ideal,
  SHIGURE.LawIntersection.Family.ideal_le,
  SHIGURE.LawIntersection.Family.change,
  SHIGURE.LawIntersection.Family.holds_iff,
  SHIGURE.LawIntersection.Family.ideal_change,
  SHIGURE.LawIntersection.Family.ideal_eq_span_iff,
  SHIGURE.LawIntersection.Family.holds_iff_generators,
  SHIGURE.LawIntersection.Family.test_generators,
  SHIGURE.LawIntersection.Family.comparison_eq_of_generators,
  SHIGURE.LawIntersection.Family.Solutions,
  SHIGURE.LawIntersection.Family.test,
  SHIGURE.LawIntersection.Family.readPoint,
  SHIGURE.LawIntersection.Family.points,
  SHIGURE.LawIntersection.Family.points_natural,
  SHIGURE.LawIntersection.Family.test_change
]

end SHIGURE.AxiomAudit.Part4Joint

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4Joint
