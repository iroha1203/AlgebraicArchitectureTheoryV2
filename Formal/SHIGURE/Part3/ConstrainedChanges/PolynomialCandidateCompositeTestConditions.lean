import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateCompositeTestData

/-! # The fixed sections and the extra equations after coefficient change

## Implementation notes

The algebra on an affine chart comes from the composite map to
the original base. Its equality uses the triangle in the over
category, independently of the chosen columns.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialCandidatePointPairwise.RawPairwiseGL

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
    {T U : Over (Spec (.of k))} (A : IndependentMarkedDiagram P T) (f : U ⟶ T)
    {R : Type u} [CommRing R] (q : Spec (.of R) ⟶ U.left)
    (t : (A.pullback f).OriginalAffineTest q)

/-- The coefficient map of Theorem 8.6 retains the original
scalar structure on a test over the changed base. -/
theorem compositeTest_scalar :
    extraTestScalarMap (T := U) q = extraTestScalarMap (T := T) (q ≫ f.left) := by
  unfold extraTestScalarMap
  rw [Category.assoc, show f.left ≫ T.hom = U.hom from f.w]

/-- Definition 8.5 tests the same fixed sections, extra equations
and unit conditions on either side of the change of base. -/
theorem compositeTest_valid_iff (decl : OriginalExtraCoordinates P T) :
    (A.pullback f).HasOriginalExtrasOn (decl.pullback f) t ↔
      A.HasOriginalExtrasOn decl (A.compositeTest f q t) := by
  unfold HasOriginalExtrasOn OriginalAffineTest.Allowed OriginalAffineTest.ExtraConditions
  rw [A.compositeTest_data f q t, compositeTest_scalar f q]
  rfl

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram
