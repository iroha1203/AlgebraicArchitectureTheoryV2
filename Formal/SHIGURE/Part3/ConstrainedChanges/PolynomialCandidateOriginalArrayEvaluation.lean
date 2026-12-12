import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalArrayShared

/-! # The whole marked evaluation of the original arrays

## Implementation notes

Supply the three overlap proofs derived from the original tests.
No compatibility data or global marks are taken from a second atlas.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations RealizationFamilies
open PolynomialCandidatePointPairwise
open SemanticChanges SemanticChanges.CompletionCandidates

attribute [local instance] independentFixedRelEmpty independentFixedPartialEmpty

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
    {T : Over (Spec (.of k))} (A : IndependentMarkedDiagram P T)
    (law : A.OriginalRelations) (U : Scheme.AffineOpenCover.{u,u} T.left)
    (tests : ∀ r, A.OriginalAffineTest (U.f r))

/-- For Theorem 8.6 the original relations and chart tests supply all the overlaps for this
construction.
Apply the candidate evaluation itself to the extracted arrays. -/
def evaluateOriginalArrays : IndependentMarkedDiagram P T :=
  (A.originalExplicitAtlas law U tests).evaluateMarked (T := T) (U := U)
    (A.originalExplicitAtlas_overlap law U tests) (A.originalFixedArrays law U tests)
    (A.originalFixedArrays_compatible law U tests) (A.originalArrays_sharedCompatible law U tests)
    (A.originalColumns_compatible law U tests)

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram
