import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateAtlasInverse

/-! # Reading the target of a two-step change of basis

## Implementation notes

The three presentations need only have the same structural
map. The scalar is determined on the last one, even when its
polynomial value differs from the first.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates

variable {k R : Type u} [CommRing k] [CommRing R]
    {P : PolynomialDiagramSpec k} {T : Over (Spec (.of k))}
    (A : IndependentMarkedDiagram P T) (decl : OriginalExtraCoordinates P T)
    (inv : A.OriginalAllowedExtrasInvariant decl) (admitted : A.admitsMarkedAtlas decl)
    {q : Spec (.of R) ⟶ T.left} {a b c : A.OriginalAffineTest q}
    (ha : OriginalAffineTest.Allowed A a decl) (hb : OriginalAffineTest.Allowed A b decl)
    (hc : OriginalAffineTest.Allowed A c decl)

/-- Theorem 8.6. Compare the actual local records of Definition
8.5, starting from any witness on the first presentation. -/
theorem transferredInverse_unique (w : OriginalAffineTest.ExtraWitness A a)
    (t : OriginalAffineTest.ExtraWitness A c) (j : P.UnitName) :
    letI : Algebra k R := (extraTestScalarMap (T := T) q).toAlgebra
    (A.transferAllowedExtraWitness decl inv hb hc
        (A.transferAllowedExtraWitness decl inv ha hb w)).inverse j = t.inverse j ∧
      (A.transferAllowedExtraWitness decl inv ha hc w).inverse j = t.inverse j := by
  letI : Algebra k R := (extraTestScalarMap (T := T) q).toAlgebra
  rw [A.allowedExtraWitness_cocycle decl inv ha hb hc w,
    PolynomialDiagramSpec.RawData.OriginalExtraWitness.unique
      (A.transferAllowedExtraWitness decl inv ha hc w) t]
  exact ⟨rfl,rfl⟩

/-- Theorem 8.6. Move an allowed test along an equality of
structural maps. Its actual frame is retained. -/
def allowedTestOver {q' : Spec (.of R) ⟶ T.left} (e : q = q')
    (h : OriginalAffineTest.Allowed A a decl) :
    {d : A.OriginalAffineTest q' // OriginalAffineTest.Allowed A d decl} := by
  subst q'
  exact ⟨a,h⟩

/-- Theorem 8.6. Rewriting a composite leg to the common affine
test does not change a single entry of Definition 8.5. -/
theorem allowedTestOver_inverse {q' : Spec (.of R) ⟶ T.left} (e : q = q')
    (j : P.UnitName) (x : R)
    (h : letI : Algebra k R := (extraTestScalarMap (T := T) q).toAlgebra
         ∀ w : OriginalAffineTest.ExtraWitness A a, w.inverse j = x) :
    letI : Algebra k R := (extraTestScalarMap (T := T) q').toAlgebra
    ∀ w : OriginalAffineTest.ExtraWitness A (A.allowedTestOver decl e ha).val,
      w.inverse j = x := by
  subst q'
  exact h

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram
