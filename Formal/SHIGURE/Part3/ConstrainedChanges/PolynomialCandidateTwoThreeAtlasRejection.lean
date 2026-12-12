import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalAtlasCriteria
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateTwoThreeOrdinaryExtraInvariance

/-! # An allowed failing affine test rules out every valid atlas

## Implementation notes

For Definition 8.5 prescribe the value −1 on the original state column.
The negative basis of the D(3) test now realizes the fixed data, so its
failure is an obstruction to an atlas by Theorem 8.6. Keeping the previous
prescription 1 would leave that test outside the admissible comparisons.
-/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.MarkedAtlasExample

open AlgebraicGeometry CategoryTheory IndependentMarkedDiagram

/-- Change only the prescribed section, keeping the coordinate labels. -/
def signedStatePrescription : OriginalExtraCoordinates ordinaryUnitSpec integral where
  labels := ordinaryStatePrescription.labels
  value _ := -1

/-- The D(3) test now agrees with the specified section of Definition 8.5. -/
theorem ordinaryUnit_signed_allowed :
    OriginalAffineTest.Allowed originalOrdinaryUnitDiagram
      (originalOrdinaryUnitTest true) signedStatePrescription := by
  intro i hi
  have same : i = ordinaryStateCoordinate := Set.mem_singleton_iff.mp hi
  subst i
  change (OriginalAffineTest.readout originalOrdinaryUnitDiagram (originalOrdinaryUnitTest true)).coordinates
    ordinaryStateCoordinate = (Scheme.ΓSpecIso (.of OrdinaryThreeRing)).commRingCatIsoToRingEquiv
      (ordinaryThreeMap.appTop.hom (-1))
  rw [originalOrdinaryUnitTest_coordinate, map_neg, map_one, map_neg, map_one]
  rfl

/-- A valid atlas would force the nonunit five to be invertible on D(3).
This excludes every choice of the covering charts and frames. -/
theorem ordinaryUnit_no_signed_atlas :
    ¬ ∃ (U : Scheme.AffineOpenCover.{0,0} integral.left)
      (tests : ∀ i, originalOrdinaryUnitDiagram.OriginalAffineTest (U.f i)),
      ∀ i, originalOrdinaryUnitDiagram.HasOriginalExtrasOn signedStatePrescription (tests i) := by
  rintro ⟨U, tests, valid⟩
  have inv : originalOrdinaryUnitDiagram.OriginalAllowedExtrasInvariant signedStatePrescription :=
    OriginalExtrasInvariant.allowed ordinaryUnit_originalExtrasInvariant
  exact ordinaryUnit_other_frame_rejected
    (originalOrdinaryUnitDiagram.originalAffineExtra_of_allowed_atlas signedStatePrescription inv
      U tests valid (originalOrdinaryUnitTest true) ordinaryUnit_signed_allowed)

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.MarkedAtlasExample
