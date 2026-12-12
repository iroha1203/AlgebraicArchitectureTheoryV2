import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateTwoThreeOrdinaryExtraInvariance
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentExtraWitnessCocycle

/-!
# Actual inverse records on the D(3) chart of Theorem 8.6

## Implementation notes

Construct the inverse from the original unit condition. Supplying a
candidate with an inverse already attached would bypass reconstruction.
Both frames use the same section of the original integral diagram.
-/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.MarkedAtlasExample

open IndependentMarkedDiagram

/-- In the prescribed frame, the unit test supplies the inverse variable. -/
def ordinaryUnitWitness :
    OriginalAffineTest.ExtraWitness originalOrdinaryUnitDiagram (originalOrdinaryUnitTest false) := by
  letI : Algebra ℤ OrdinaryThreeRing := (extraTestScalarMap (T := integral) ordinaryThreeMap).toAlgebra
  exact ordinaryUnit_allowed_positive.2.toWitness

/-- An allowed comparison to the original frame recovers the same record. -/
theorem ordinaryUnitWitness_transfer :
    originalOrdinaryUnitDiagram.transferAllowedExtraWitness ordinaryStatePrescription
      ordinaryUnit_allowed_invariant ordinaryUnit_allowed_positive.1 ordinaryUnit_allowed_positive.1
      ordinaryUnitWitness = ordinaryUnitWitness :=
  originalOrdinaryUnitDiagram.transferAllowedExtraWitness_self ordinaryStatePrescription
    ordinaryUnit_allowed_invariant ordinaryUnit_allowed_positive.1 ordinaryUnitWitness

/-- Even without checking the prescription, the other frame cannot have
an inverse record. Its unit polynomial evaluates to the nonunit five. -/
theorem ordinaryUnit_other_frame_no_witness :
    ¬ Nonempty (OriginalAffineTest.ExtraWitness originalOrdinaryUnitDiagram
      (originalOrdinaryUnitTest true)) := by
  rintro ⟨w⟩
  letI : Algebra ℤ OrdinaryThreeRing := (extraTestScalarMap (T := integral) ordinaryThreeMap).toAlgebra
  exact ordinaryUnit_other_frame_rejected w.conditions

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.MarkedAtlasExample
