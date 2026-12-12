import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalAllowedAtlas
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentExtraWitnessCocycle

/-!
# Characterizing valid original atlases by all affine tests in Theorem 8.6

## Implementation notes

Validity lives on the independently given original diagram. We separate
the existence of a presentation realizing the fixed values from the
additional equations and unit conditions. The universal condition alone
could be vacuous if an allowed atlas were unavailable.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram

open AlgebraicGeometry CategoryTheory
open SemanticChanges SemanticChanges.CompletionCandidates

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
    {T : Over (Spec (.of k))} (A : IndependentMarkedDiagram P T)
    (fixed : OriginalExtraCoordinates P T)
    (invariance : A.OriginalAllowedExtrasInvariant fixed)
    (U : Scheme.AffineOpenCover.{u,u} T.left) (charts : ∀ i, A.OriginalAffineTest (U.f i))
    (allowed : ∀ i, OriginalAffineTest.Allowed A (charts i) fixed)

include invariance allowed

/-- On an allowed atlas of Definition 8.5, testing the chosen frames
is equivalent to testing every allowed presentation on every affine map. -/
theorem originalExtraConditions_atlas_iff_all_tests :
    (∀ i, OriginalAffineTest.ExtraConditions A (charts i)) ↔
      ∀ (R : Type u) [CommRing R] (q : Spec (.of R) ⟶ T.left) (t : A.OriginalAffineTest q),
        OriginalAffineTest.Allowed A t fixed → OriginalAffineTest.ExtraConditions A t := by
  constructor
  · intro valid R _ q t ht
    exact A.originalAffineExtra_of_allowed_atlas fixed invariance U charts
      (fun i => ⟨allowed i, valid i⟩) t ht
  · intro tests i
    exact tests (U.X i) (U.f i) (charts i) (allowed i)

/-- Given a presentation realizing the specified sections, existence of
some valid atlas suffices. The forward implication need not use the supplied
atlas, and the reverse implication does not assume it is valid. -/
theorem hasOriginalExtraAtlas_iff_of_allowedAtlas :
    (∃ (V : Scheme.AffineOpenCover.{u,u} T.left) (tests : ∀ j, A.OriginalAffineTest (V.f j)),
      ∀ j, A.HasOriginalExtrasOn fixed (tests j)) ↔
      ∀ (R : Type u) [CommRing R] (q : Spec (.of R) ⟶ T.left) (t : A.OriginalAffineTest q),
        OriginalAffineTest.Allowed A t fixed → OriginalAffineTest.ExtraConditions A t := by
  constructor
  · rintro ⟨V, tests, valid⟩ R _ q t ht
    exact A.originalAffineExtra_of_allowed_atlas fixed invariance V tests valid t ht
  · intro allTests
    exact ⟨U, charts, fun i => ⟨allowed i, allTests (U.X i) (U.f i) (charts i) (allowed i)⟩⟩

/-- The inverse variables of Theorem 8.6 recover exactly the same locus.
The witnesses on the right are uniquely determined on each allowed test. -/
theorem originalExtraConditions_atlas_iff_inverse_records :
    (∀ i, OriginalAffineTest.ExtraConditions A (charts i)) ↔
      ∀ (R : Type u) [CommRing R] (q : Spec (.of R) ⟶ T.left) (t : A.OriginalAffineTest q),
        OriginalAffineTest.Allowed A t fixed → Nonempty (OriginalAffineTest.ExtraWitness A t) := by
  rw [A.originalExtraConditions_atlas_iff_all_tests fixed invariance U charts allowed]
  constructor
  · intro valid R _ q t ht
    letI : Algebra k R := (extraTestScalarMap (T := T) q).toAlgebra
    exact ⟨(valid R q t ht).toWitness⟩
  · intro records R _ q t ht
    letI : Algebra k R := (extraTestScalarMap (T := T) q).toAlgebra
    obtain ⟨w⟩ := records R q t ht
    exact w.conditions

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram
