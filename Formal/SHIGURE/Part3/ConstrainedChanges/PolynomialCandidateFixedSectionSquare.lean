import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateCompositeTestFixedSection

/-! # Fixed frames over the actual coefficient square

## Implementation notes

Use the original chart as the leg of a common test. The existing
overlap formula then reads every old GL entry on the new test.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialCandidateComparisonFrames
open PolynomialCandidatePointPairwise.RawPairwiseGL RealizationFamilies.Quotient

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
    {T U : Over (Spec (.of k))} (A : IndependentMarkedDiagram P T) (f : U ⟶ T)
    (b : P.FixedBlock) (s : (P.fixedSignature b).SortType)

attribute [local instance] independentFixedRelEmpty independentFixedPartialEmpty

variable {R S : Type u} [CommRing R] [CommRing S]
    (q : Spec (.of R) ⟶ U.left) (p : Spec (.of S) ⟶ T.left)
    (g : Spec (.of R) ⟶ Spec (.of S)) (w : g ≫ p = q ≫ f.left) (t : A.OriginalAffineTest p)

/-- The original chart leg in Theorem 8.6 transports the GL
of the named fixed identification to the pulled test. -/
theorem pulledOriginalTest_fixedSection :
    A.testFixedSection b s (A.pulledOriginalTest t g) =
      Matrix.GeneralLinearGroup.map g.appTop.hom (A.testFixedSection b s t) := by
  rw [A.testFixedSection_eq, A.testFixedSection_eq]
  let a : A.AffineChartLeg (g ≫ p) := ⟨OriginalAffineTest.toFramedAffineChart A t, g, rfl⟩
  exact A.chartFixedGLOn_pullback a b s

/-- Theorem 8.6 gives the same fixed GL for the re-extracted
chart as for the original leg after mapping its coefficients. -/
theorem coefficientSquareTest_fixedSection :
    (A.pullback f).testFixedSection b s (A.coefficientSquareTest f q p g w t) =
      Matrix.GeneralLinearGroup.map g.appTop.hom (A.testFixedSection b s t) := by
  have eqn : A.compositeTest f q (A.coefficientSquareTest f q p g w t) =
      (w ▸ A.pulledOriginalTest t g) :=
    (A.coefficientTestEquiv f q).apply_symm_apply _
  rw [A.compositeTest_fixedSection, eqn, ← A.pulledOriginalTest_fixedSection b s p g t]
  exact Eq.rec (motive := fun l h => A.testFixedSection b s
    (h ▸ A.pulledOriginalTest t g : A.OriginalAffineTest l) =
    A.testFixedSection b s (A.pulledOriginalTest t g)) rfl w

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram
