import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateInverseFamily

/-! # Descent across two different marked diagrams

## Implementation notes

Compare only allowed frames over a single affine test map.
The two diagrams may have different signatures, presentations,
unit names and chosen trivializing covers.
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

/-- Align the underlying affine maps of Definition 8.5 without
identifying either of the two bases or their raw coordinates. -/
private theorem compareOnSameMap {R : Type u} [CommRing R]
    {p q : Spec (.of R) ⟶ T.left} (w : p = q)
    (a : A.OriginalAffineTest p) (b : B.OriginalAffineTest q)
    (ha : OriginalAffineTest.Allowed A a d) (hb : OriginalAffineTest.Allowed B b e)
    (h : OriginalAffineTest.ExtraConditions A a) : OriginalAffineTest.ExtraConditions B b := by
  subst q
  exact preserves R p a b ha hb h

/-- Theorem 8.6. A comparison preserving the local conditions
carries admission on the source to the equations and unit tests
in every allowed frame of the target. -/
theorem compareAtAllowedTest (h : A.admitsMarkedAtlas d)
    {R : Type u} [CommRing R] {q : Spec (.of R) ⟶ T.left}
    (t : B.OriginalAffineTest q) (ht : OriginalAffineTest.Allowed B t e) :
    OriginalAffineTest.ExtraConditions B t := by
  obtain ⟨U, charts, valid⟩ := h
  apply (B.originalAffineExtra_iff_of_cover t (originalExtraRefinementCover U (q := q))
    (originalExtraRefinementCover_affine U (q := q))).mpr
  intro r
  let i := actualAffineTestCover_chartIndex U q r
  let g := actualAffineTestCover_chartMap U q r
  let f := (actualAffineTestCover U q).f r
  apply (B.pulledOriginalTest_extra_iff t f).mpr
  exact compareOnSameMap A B d e preserves (actualAffineTestCover_chartMap_comp U q r)
    (A.pulledOriginalTest (charts i) g) (B.pulledOriginalTest t f)
    (A.pulledOriginalTest_allowed d (charts i) g (valid i).1)
    (B.pulledOriginalTest_allowed e t f ht)
    (A.pulledOriginalTest_extra (charts i) g (valid i).2)

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram
