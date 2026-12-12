import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateAtlasInversePullback

/-! # The complete family of inverse records on the independent diagram

## Implementation notes

An allowed chart need not exist at every point. Require an
allowed cover separately, so the universal part cannot certify
an inadmissible object merely by being empty.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialCandidatePointPairwise.RawPairwiseGL

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
    {T : Over (Spec (.of k))} (A : IndependentMarkedDiagram P T)
    (decl : OriginalExtraCoordinates P T)

/-- Theorem 8.6. Take the inverse records on all the original
affine tests of Definition 8.5 realizing the prescribed sections. -/
abbrev InverseFamily :=
  ∀ (R : Type u) [CommRing R] (q : Spec (.of R) ⟶ T.left) (a : A.OriginalAffineTest q),
    OriginalAffineTest.Allowed A a decl → OriginalAffineTest.ExtraWitness A a

/-- The inverse variables of Theorem 8.6 add no choices, even
when a reframe changes the value of a unit polynomial. -/
theorem inverseFamily_unique (x y : A.InverseFamily decl) : x = y := by
  funext R inst q a ha
  letI : Algebra k R := (extraTestScalarMap (T := T) q).toAlgebra
  exact PolynomialDiagramSpec.RawData.OriginalExtraWitness.unique _ _

/-- Theorem 8.6. A single valid atlas suffices to determine
the entire family on the original diagram. -/
def recoveredInverses (stable : A.OriginalAllowedExtrasInvariant decl)
    (h : A.admitsMarkedAtlas decl) : A.InverseFamily decl :=
  fun _ _ _ _ ha => A.atlasInverseRecord decl stable h ha

/-- Theorem 8.6. Characterize the semantic locus by local
realizability of the fixed data and the complete inverse family. -/
theorem admitsMarkedAtlas_iff_family (stable : A.OriginalAllowedExtrasInvariant decl) :
    A.admitsMarkedAtlas decl ↔
      (∃ (U : Scheme.AffineOpenCover.{u,u} T.left) (tests : ∀ r, A.OriginalAffineTest (U.f r)),
        ∀ r, OriginalAffineTest.Allowed A (tests r) decl) ∧ Nonempty (A.InverseFamily decl) := by
  constructor
  · intro h
    exact ⟨((A.admitsMarkedAtlas_iff decl stable).mp h).1, ⟨A.recoveredInverses decl stable h⟩⟩
  · rintro ⟨⟨U, tests, ha⟩, ⟨w⟩⟩
    refine ⟨U, tests, fun r => ⟨ha r, ?_⟩⟩
    letI : Algebra k (U.X r) := (extraTestScalarMap (T := T) (U.f r)).toAlgebra
    exact (w (U.X r) (U.f r) (tests r) (ha r)).conditions

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram
