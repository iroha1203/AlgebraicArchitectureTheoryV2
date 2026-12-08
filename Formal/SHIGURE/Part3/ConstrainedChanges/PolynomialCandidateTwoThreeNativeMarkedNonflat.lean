import Formal.SHIGURE.Part3.ConstrainedChanges.PrimitiveDiagramCoefficientContextExamples
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateTwoThreeNativeMarkedCoefficient

/-! # The same original whole marked comparison at the nonflat characteristic-two point -/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.FixedOverlapExample

open AlgebraicGeometry CategoryTheory
open PolynomialCandidateIndexedExecution PolynomialSupportedTerminals
open PrimitiveDiagramCoefficientContextExamples

private abbrev index := constantOriginalDiagramIndex markedSpec (SingleObj (Equiv.Perm Bool))
private abbrev specialBase : Over (Spec (.of ℤ)) := Over.mk reduction

private def specialMap : specialBase ⟶ integral :=
  Over.homMk reduction (Category.comp_id _)

private abbrev specialComparison :=
  letI := independentLawfulGroupoid index integral
  letI := independentLawfulGroupoid index specialBase
  (originalIndependentPullback index specialMap).map originalAllMarksSwap

private theorem specialMap_not_flat : ¬ Flat specialMap.left := by
  intro h
  have flatRing : (Int.castRingHom (ZMod 2)).Flat :=
    (HasRingHomProperty.Spec_iff (P := @Flat)).mp h
  exact reduction_not_flat ((RingHom.flat_algebraMap_iff).mp flatRing)

/-- Every original named equation remains on the same whole comparison
even at the independently verified nonflat coefficient specialization. -/
theorem nonflatCharacteristicTwo_namedEquations :
    (¬ Flat specialMap.left) ∧ type_of% (specialComparison.property) :=
  ⟨specialMap_not_flat, specialComparison.property⟩

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.FixedOverlapExample
