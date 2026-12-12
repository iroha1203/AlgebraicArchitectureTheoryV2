import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateInverseFamily

/-! # Presentations of the fixed data before the extra conditions

## Implementation notes

Use this input for comparisons restricted to diagrams with
the prescribed coordinates. With no such entries the original
shared frames already provide the required cover.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialCandidatePointPairwise.RawPairwiseGL

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
    {T : Over (Spec (.of k))} (A : IndependentMarkedDiagram P T)
    (d : OriginalExtraCoordinates P T)

/-- Definition 8.5. Choose an affine cover and frames realizing the
specified sections, without requiring any extra equation or unit. -/
abbrev FixedAtlas :=
  Σ U : Scheme.AffineOpenCover.{u,u} T.left,
    ∀ r, {a : A.OriginalAffineTest (U.f r) // OriginalAffineTest.Allowed A a d}

/-- Definition 8.5. No fixed scalar labels requires no extra
realizability hypothesis on the independent diagrams. -/
def fixedAtlasOfEmpty (h : d.labels = ∅) : A.FixedAtlas d := by
  refine ⟨A.affineCover, fun r => ⟨⟨A.affineFrame r, A.affineFrame_shared r⟩, ?_⟩⟩
  intro i hi
  exact (Set.notMem_empty i (h ▸ hi)).elim

/-- Theorem 8.6. Separate the prescribed part of a valid atlas
before comparing it to a different indexed diagram. -/
theorem fixedAtlas_of_admission (h : A.admitsMarkedAtlas d) : Nonempty (A.FixedAtlas d) := by
  obtain ⟨U, tests, valid⟩ := h
  exact ⟨⟨U, fun r => ⟨tests r, (valid r).1⟩⟩⟩

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram
