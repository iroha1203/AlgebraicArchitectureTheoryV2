import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateCompareAllowedTest
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateFixedAtlas

/-! # Transfer of the atlas test and its inverse variables

## Implementation notes

Construct every target witness from local invariance and
reflection on the original source cover. The chosen target
frames are only needed for admission, not for individual tests.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialCandidatePointPairwise.RawPairwiseGL

variable {k : Type u} [CommRing k] {P Q : PolynomialDiagramSpec k}
    {T : Over (Spec (.of k))} (A : IndependentMarkedDiagram P T)
    (B : IndependentMarkedDiagram Q T)
    (d : OriginalExtraCoordinates P T) (e : OriginalExtraCoordinates Q T)
    (preserves : ∀ (R : Type u) [CommRing R] (q : Spec (.of R) ⟶ T.left)
      (a : A.OriginalAffineTest q) (b : B.OriginalAffineTest q),
      OriginalAffineTest.Allowed A a d → OriginalAffineTest.Allowed B b e →
        OriginalAffineTest.ExtraConditions A a → OriginalAffineTest.ExtraConditions B b)

include preserves

/-- Theorem 8.6. Recover all target inverse variables without
a global identification of the source and target unit values. -/
def compareInverseFamily (h : A.admitsMarkedAtlas d) : B.InverseFamily e := by
  intro R inst q b hb
  letI : Algebra k R := (extraTestScalarMap (T := T) q).toAlgebra
  exact (A.compareAtAllowedTest B d e preserves h b hb).toWitness

/-- Theorem 8.6. On an independently specified target, only
realizability of the fixed declarations is needed to conclude
admission from the comparison on common affine tests. -/
theorem compareAdmission (h : A.admitsMarkedAtlas d) (t : B.FixedAtlas e) :
    B.admitsMarkedAtlas e :=
  ⟨t.1, fun r => (t.2 r).val, fun r =>
    ⟨(t.2 r).property, A.compareAtAllowedTest B d e preserves h _ (t.2 r).property⟩⟩

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram
