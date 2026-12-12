import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateInvariantPullback
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateInverseFamily

/-! # All inverse entries after a change of base

## Implementation notes

Compare through the same composite affine test. The coefficient
algebras are propositionally equal by the triangle over the base.
Use their equality before comparing inverse entries.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialCandidatePointPairwise.RawPairwiseGL

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
    {T U : Over (Spec (.of k))} (A : IndependentMarkedDiagram P T) (f : U ⟶ T)
    (decl : OriginalExtraCoordinates P T)

variable {R : Type u} [CommRing R] (q : Spec (.of R) ⟶ U.left)
    (a : (A.pullback f).OriginalAffineTest q)
    (ha : OriginalAffineTest.Allowed (A.pullback f) a (decl.pullback f))

/-- The composite frame realizes the original values of Definition 8.5. -/
theorem compositeTest_allowed
    (h : OriginalAffineTest.Allowed (A.pullback f) a (decl.pullback f)) :
    OriginalAffineTest.Allowed A (A.compositeTest f q a) decl := by
  unfold OriginalAffineTest.Allowed at h
  rw [A.compositeTest_data f q a] at h
  exact h

/-- Theorem 8.6. On every new test the inverse family has
exactly its old entry on the composite test. -/
theorem inverseFamily_composite (w : A.InverseFamily decl)
    (v : (A.pullback f).InverseFamily (decl.pullback f)) (j : P.UnitName) :
    letI : Algebra k R := (extraTestScalarMap (T := U) q).toAlgebra
    let x := (v R q a ha).inverse j
    letI : Algebra k R := (extraTestScalarMap (T := T) (q ≫ f.left)).toAlgebra
    x = (w R (q ≫ f.left) _ (A.compositeTest_allowed f decl q a ha)).inverse j := by
  letI old : Algebra k R := (extraTestScalarMap (T := U) q).toAlgebra
  let x := (v R q a ha).inverse j
  have e : x * MvPolynomial.aeval (OriginalAffineTest.readout (A.pullback f) a).coordinates
      (P.unitValue j) = 1 := (v R q a ha).inverse_mul j
  rw [A.compositeTest_data f q a] at e
  letI : Algebra k R := (extraTestScalarMap (T := T) (q ≫ f.left)).toAlgebra
  let z := w R (q ≫ f.left) _ (A.compositeTest_allowed f decl q a ha)
  apply (z.conditions.unit j).mul_right_cancel
  refine Eq.trans ?_ (z.inverse_mul j).symm
  change x * _ = 1
  unfold old at e
  rw [compositeTest_scalar f q] at e
  exact e

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram
