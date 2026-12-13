import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentActualPathNegative
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentWholeTargetRecovery
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateCommonShape

/-! # Restricting a named relation along the identity quiver

API examples for restricted relations in Definition 8.5 and Theorem 8.6.
Keep the same quiver so that no difference can be attributed to
forgetting a generator during restriction.

## Implementation notes

The identity restriction retains both parallel generators. It therefore
detects the change of the second map from a collapse to the identity.
-/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.ActualPathExample

/-- API example for Definition 8.5 and Theorem 8.6 (restricted relations).
Restriction along the identity quiver preserves the two original collapse maps. -/
theorem parallelRestrictedRelations :
    OriginalRestrictedRelations (P := P) diagram
      (PolynomialCandidateCommonShape.quiverOfEq (P := P.shape) rfl) :=
  originalRelations

/-- API example for Definition 8.5 and Theorem 8.6 (restricted relations).
The same restriction detects the replacement of the second generator. -/
theorem changedParallel_not_restrictedRelations :
    ¬ OriginalRestrictedRelations (P := P) changedDiagram
      (PolynomialCandidateCommonShape.quiverOfEq (P := P.shape) rfl) :=
  changedDiagram_not_originalRelations

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.ActualPathExample
