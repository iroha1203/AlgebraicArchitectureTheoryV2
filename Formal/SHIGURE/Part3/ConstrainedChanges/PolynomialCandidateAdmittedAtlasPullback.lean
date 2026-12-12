import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateCoefficientSquareTest

/-! # Coefficient stability of the independent admitted locus

## Implementation notes

Take an affine refinement of the preimage cover. Each of its maps
factors through the old chart and through the changed base. Compare
the two paths before reading a test on the new diagram.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialCandidatePointPairwise.RawPairwiseGL

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
    {T U : Over (Spec (.of k))} (A : IndependentMarkedDiagram P T) (f : U ⟶ T)
    (decl : OriginalExtraCoordinates P T)

variable (C : Scheme.AffineOpenCover.{u,u} T.left)
    (tests : ∀ i, A.OriginalAffineTest (C.f i))

/-- Preserve the exact chart choices in Theorem 8.6 using the
affine refinement of the inverse image of the original cover. -/
def changedTests (j : (actualAffineTestCover C f.left).I₀) :
    (A.pullback f).OriginalAffineTest ((actualAffineTestCover C f.left).f j) :=
  let i := actualAffineTestCover_chartIndex C f.left j
  A.coefficientSquareTest f _ (C.f i) (actualAffineTestCover_chartMap C f.left j)
    (actualAffineTestCover_chartMap_comp C f.left j) (tests i)

/-- The tests of Theorem 8.6 after coefficient change satisfy the
same prescribed values, extra equations and unit conditions. -/
theorem changedTests_valid (valid : ∀ i, A.HasOriginalExtrasOn decl (tests i))
    (j : (actualAffineTestCover C f.left).I₀) :
    (A.pullback f).HasOriginalExtrasOn (decl.pullback f) (A.changedTests f C tests j) :=
  let i := actualAffineTestCover_chartIndex C f.left j
  A.coefficientSquareTest_valid f _ (C.f i) (actualAffineTestCover_chartMap C f.left j)
    (actualAffineTestCover_chartMap_comp C f.left j) (tests i) decl (valid i)

/-- The independent locus of Definition 8.5 is stable under every
coefficient map of Theorem 8.6. Flatness of that map is unnecessary. -/
theorem admitsMarkedAtlas_pullback (h : A.admitsMarkedAtlas decl) :
    (A.pullback f).admitsMarkedAtlas (decl.pullback f) := by
  obtain ⟨C, tests, valid⟩ := h
  exact ⟨actualAffineTestCover C f.left, A.changedTests f C tests,
    A.changedTests_valid f decl C tests valid⟩

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram
