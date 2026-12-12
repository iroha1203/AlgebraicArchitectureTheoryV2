import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateAdmittedAtlasPullback
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateAtlasInversePullback

/-! # Invariance on arbitrary changes of coefficients

## Implementation notes

Use the actual pair of allowed presentations on the new test.
Their composites still realize the prescribed sections. No
condition on other values of the same labels is needed.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialCandidatePointPairwise.RawPairwiseGL

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
    {T U : Over (Spec (.of k))} (A : IndependentMarkedDiagram P T) (f : U ⟶ T)
    (decl : OriginalExtraCoordinates P T)

/-- The comparison invariance in Definition 8.5 pulls back
along any morphism in Theorem 8.6. -/
theorem allowedExtrasInvariant_pullback (stable : A.OriginalAllowedExtrasInvariant decl) :
    (A.pullback f).OriginalAllowedExtrasInvariant (decl.pullback f) := by
  intro R _ q a b ha hb
  unfold OriginalAffineTest.Allowed at ha hb
  rw [A.compositeTest_data f q a] at ha
  rw [A.compositeTest_data f q b] at hb
  unfold OriginalAffineTest.ExtraConditions
  rw [A.compositeTest_data f q a, A.compositeTest_data f q b, compositeTest_scalar f q]
  exact stable R (q ≫ f.left) (A.compositeTest f q a) (A.compositeTest f q b) ha hb

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram
