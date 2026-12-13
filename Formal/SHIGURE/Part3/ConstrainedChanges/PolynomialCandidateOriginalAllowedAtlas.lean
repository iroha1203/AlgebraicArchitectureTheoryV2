import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentExtraInvariant
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateCommonActualAffineCover
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidatePulledOriginalConditions
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalAffineExtraCover

/-! # Reflection from an allowed atlas in Theorem 8.6

## Implementation notes

Use the fppf family of an affine refinement of the pulled open cover.
Keep the two original frames distinct over the common base map so the
comparison uses only the prescribed-value hypothesis of Definition 8.5.
Equating the frames would restrict the conclusion to inherited tests.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialCandidatePointPairwise.RawPairwiseGL

section

variable {R : Type u} [CommRing R] {X : Scheme.{u}} (U : Scheme.AffineOpenCover.{u,u} X)
    {q : Spec (.of R) ⟶ X}

/-- The affine refinement of the pulled atlas in Theorem 8.6. -/
private noncomputable abbrev testCover (q : Spec (.of R) ⟶ X) :=
  actualAffineTestCover U q

/-- Use the actual affine refinement pulled from the original atlas as
the fppf test family, with no fixed choice of trivialization for q. -/
noncomputable def originalExtraRefinementCover :
    FppfCover.{u,u} (Spec (.of R)) :=
  (testCover U q).openCover.changeProp (fun r => by
    letI : IsOpenImmersion ((testCover U q).openCover.f r) := (testCover U q).openCover.map_prop r
    exact ⟨inferInstanceAs (Flat ((testCover U q).openCover.f r)),
      inferInstanceAs (LocallyOfFinitePresentation ((testCover U q).openCover.f r))⟩)

/-- Refinement lemma for Theorem 8.6. Each member of the refined pullback cover is a spectrum,
allowing the extra conditions to be tested in chart rings. -/
theorem originalExtraRefinementCover_affine (r : (originalExtraRefinementCover U (q := q)).I₀) :
    IsAffine ((originalExtraRefinementCover U (q := q)).X r) :=
  inferInstanceAs (IsAffine (Spec ((testCover U q).X r)))

end

variable {k R : Type u} [CommRing k] [CommRing R] {P : PolynomialDiagramSpec k}
    {T : Over (Spec (.of k))} (A : IndependentMarkedDiagram P T)
    (fixed : OriginalExtraCoordinates P T)

/-- Invariance compares the actual frames over equal base maps.
Substitution only identifies the maps, leaving both choices of frame intact. -/
theorem original_extra_of_equal_map (inv : A.OriginalAllowedExtrasInvariant fixed)
    {p q : Spec (.of R) ⟶ T.left} (w : p = q)
    (a : A.OriginalAffineTest p) (b : A.OriginalAffineTest q)
    (ha : OriginalAffineTest.Allowed A a fixed) (hb : OriginalAffineTest.Allowed A b fixed)
    (valid : OriginalAffineTest.ExtraConditions A a) : OriginalAffineTest.ExtraConditions A b := by
  subst q
  exact (inv R p a b ha hb).mp valid

/-- Theorem 8.6. Every allowed test is detected by one actual allowed atlas.
Its restriction and the atlas restriction use the same map on each member
of the affine refinement. Their bases need not coincide. -/
theorem originalAffineExtra_of_allowed_atlas (inv : A.OriginalAllowedExtrasInvariant fixed)
    (U : Scheme.AffineOpenCover.{u,u} T.left) (charts : ∀ i, A.OriginalAffineTest (U.f i))
    (valid : ∀ i, A.HasOriginalExtrasOn fixed (charts i))
    {q : Spec (.of R) ⟶ T.left} (t : A.OriginalAffineTest q)
    (allowed : OriginalAffineTest.Allowed A t fixed) : OriginalAffineTest.ExtraConditions A t := by
  apply (A.originalAffineExtra_iff_of_cover t (originalExtraRefinementCover U (q := q))
    (originalExtraRefinementCover_affine U (q := q))).mpr
  intro r
  let i := actualAffineTestCover_chartIndex U q r
  let g := actualAffineTestCover_chartMap U q r
  let f := (actualAffineTestCover U q).f r
  apply (A.pulledOriginalTest_extra_iff t f).mpr
  exact A.original_extra_of_equal_map fixed inv (actualAffineTestCover_chartMap_comp U q r)
    (A.pulledOriginalTest (charts i) g) (A.pulledOriginalTest t f)
    (A.pulledOriginalTest_allowed fixed (charts i) g (valid i).1)
    (A.pulledOriginalTest_allowed fixed t f allowed)
    (A.pulledOriginalTest_extra (charts i) g (valid i).2)

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram
