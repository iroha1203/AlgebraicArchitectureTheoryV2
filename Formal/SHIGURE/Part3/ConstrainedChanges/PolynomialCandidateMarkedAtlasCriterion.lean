import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalAtlasCriteria

/-! # The semantic locus and presentations with inverse records

## Implementation notes

Use the same existential test on the independent objects as the atlas
criterion. Existence of a frame realizing the prescribed coordinates
is important, as quantifying over allowed charts alone can be vacuous.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations RealizationFamilies
open IndependentMarkedDiagram
open SemanticChanges SemanticChanges.CompletionCandidates

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k} {T : Over (Spec (.of k))}

/-- Definition 8.5 on an independent diagram asks for the prescribed
sections and extra tests on a trivializing cover, before any extraction. -/
def IndependentMarkedDiagram.admitsMarkedAtlas (A : IndependentMarkedDiagram P T)
    (decl : OriginalExtraCoordinates P T) : Prop :=
  ∃ (U : Scheme.AffineOpenCover.{u,u} T.left) (tests : ∀ r, A.OriginalAffineTest (U.f r)),
    ∀ r, A.HasOriginalExtrasOn decl (tests r)

/-- Under the comparison invariance of Definition 8.5 this criterion
for Theorem 8.6 imposes the extra conditions on every allowed chart. -/
theorem IndependentMarkedDiagram.admitsMarkedAtlas_iff (A : IndependentMarkedDiagram P T)
    (decl : OriginalExtraCoordinates P T) (inv : A.OriginalAllowedExtrasInvariant decl) :
    A.admitsMarkedAtlas decl ↔
    (∃ (U : Scheme.AffineOpenCover.{u,u} T.left) (tests : ∀ r, A.OriginalAffineTest (U.f r)),
      ∀ r, OriginalAffineTest.Allowed A (tests r) decl) ∧
    ∀ (R : Type u) [CommRing R] (q : Spec (.of R) ⟶ T.left) (t : A.OriginalAffineTest q),
      OriginalAffineTest.Allowed A t decl → OriginalAffineTest.ExtraConditions A t := by
  constructor
  · rintro ⟨U, tests, valid⟩
    exact ⟨⟨U, tests, fun r => (valid r).1⟩, fun _ _ _ t ht =>
      A.originalAffineExtra_of_allowed_atlas decl inv U tests valid t ht⟩
  · rintro ⟨⟨U, tests, allowed⟩, all⟩
    exact ⟨U, tests, fun r => ⟨allowed r, all _ _ _ (allowed r)⟩⟩

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent
