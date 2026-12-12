import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateTwoThreeOrdinaryExtraInvariance

/-!
# Why Definition 8.5 fixes the ordinary state coordinate

On D(3) the same retained section has coordinates 1 and −1 in two frames
of the original diagram. The unit test for 4 − X distinguishes these frames.
Omitting the coordinate from the fixed data admits a comparison along which
the test changes truth value.
-/

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.MarkedAtlasExample

open IndependentMarkedDiagram

/-- Negative example for Definition 8.5's local extra conditions.
The signed frame fails the unit test on D(3) since 5 is a nonunit there. -/
theorem ordinaryUnit_other_frame_not_hasOriginalExtrasOn :
    ¬ originalOrdinaryUnitDiagram.HasOriginalExtrasOn ordinaryStatePrescription
      (originalOrdinaryUnitTest true) :=
  fun h => ordinaryUnit_other_frame_rejected h.2

/-- Positive example for Definition 8.5's coordinate preservation.
The identity comparison of the allowed frame respects the prescribed value 1. -/
theorem ordinaryUnit_positive_preserves_coordinates :
    OriginalAffineTest.PreservesCoordinates originalOrdinaryUnitDiagram
      ordinaryStatePrescription.labels (originalOrdinaryUnitTest false)
      (originalOrdinaryUnitTest false) :=
  allowed_preserves_coordinates originalOrdinaryUnitDiagram ordinaryStatePrescription
    ordinaryUnit_allowed_positive.1 ordinaryUnit_allowed_positive.1

/-- Negative example for Definition 8.5's coordinate preservation.
Preserving the prescribed entry under the sign change would transport the unit test. -/
theorem ordinaryUnit_other_frame_not_preserves_coordinates :
    ¬ OriginalAffineTest.PreservesCoordinates originalOrdinaryUnitDiagram
      ordinaryStatePrescription.labels (originalOrdinaryUnitTest false)
      (originalOrdinaryUnitTest true) := by
  intro preserves
  have hiff := ordinaryUnit_originalExtrasInvariant OrdinaryThreeRing ordinaryThreeMap
    (originalOrdinaryUnitTest false) (originalOrdinaryUnitTest true) preserves
  exact ordinaryUnit_other_frame_rejected (hiff.mp ordinaryUnit_allowed_positive.2)

/-- Negative example for Definition 8.5's comparison invariance.
With no fixed coordinate the sign change is permitted, yet 4 − X changes
from the unit 3 to the nonunit 5 on the same chart. -/
theorem ordinaryUnit_not_originalExtrasInvariant_empty :
    ¬ originalOrdinaryUnitDiagram.OriginalExtrasInvariant ∅ := by
  intro hinv
  have hiff := hinv OrdinaryThreeRing ordinaryThreeMap
    (originalOrdinaryUnitTest false) (originalOrdinaryUnitTest true)
    (fun i hi => (Set.notMem_empty i hi).elim)
  exact ordinaryUnit_other_frame_rejected (hiff.mp ordinaryUnit_allowed_positive.2)

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.MarkedAtlasExample
