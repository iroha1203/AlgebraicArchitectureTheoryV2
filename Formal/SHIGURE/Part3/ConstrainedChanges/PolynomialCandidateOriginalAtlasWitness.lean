import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalAtlasExecution
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalExtraWitnessUniqueness

/-! # Extra equations on the very arrays that evaluate to the original action

## Implementation notes

Definition 8.5 specifies the pullback of each prescribed section.
For Theorem 8.6 the inverse variables belong to the chart coefficient
rings. Their uniqueness removes the choice of witnesses while the same
atlas supplies the matrix overlap and the evaluation isomorphism.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent

open IndependentMarkedDiagram

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
    {T : Over (Spec (.of k))}

/-- Inverse variables and equations of the decoded chart over its actual
base map, before any comparison with an independent diagram. -/
abbrev ExplicitAffineAtlas.chartWitness {U : Scheme.AffineOpenCover.{u,u} T.left}
    (D : ExplicitAffineAtlas P U) (r : U.I₀) :=
  letI : Algebra k (U.X r) := (extraTestScalarMap (T := T) (U.f r)).toAlgebra
  (D.core r).data.OriginalExtraWitness

/-- The inverse coordinates carry no additional choice on a fixed chart. -/
theorem ExplicitAffineAtlas.chartWitness_unique {U : Scheme.AffineOpenCover.{u,u} T.left}
    (D : ExplicitAffineAtlas P U) (r : U.I₀) (a b : D.chartWitness (T := T) r) : a = b := by
  letI : Algebra k (U.X r) := (extraTestScalarMap (T := T) (U.f r)).toAlgebra
  exact PolynomialDiagramSpec.RawData.OriginalExtraWitness.unique a b

namespace IndependentMarkedDiagram

variable (A : IndependentMarkedDiagram P T)
    (law : A.OriginalRelations) (U : Scheme.AffineOpenCover.{u,u} T.left)
    (tests : ∀ r, A.OriginalAffineTest (U.f r))

/-- Read the prescribed coordinates and the extra equations directly on
the output of the common chart construction. -/
theorem originalExplicitAtlas_chart_iff (fixed : OriginalExtraCoordinates P T) (r : U.I₀) :
    A.HasOriginalExtrasOn fixed (tests r) ↔
      (∀ i (h : i ∈ fixed.labels), ((A.originalExplicitAtlas law U tests).core r).data.coordinates i =
        (Scheme.ΓSpecIso (U.X r)).commRingCatIsoToRingEquiv ((U.f r).appTop.hom (fixed.value ⟨i, h⟩))) ∧
      Nonempty ((A.originalExplicitAtlas law U tests).chartWitness (T := T) r) := by
  letI : Algebra k (U.X r) := (extraTestScalarMap (T := T) (U.f r)).toAlgebra
  unfold ExplicitAffineAtlas.chartWitness
  rw [A.originalExplicitAtlas_data law U tests r]
  exact ⟨fun h => ⟨h.1, ⟨h.2.toWitness⟩⟩, fun ⟨ha, ⟨w⟩⟩ => ⟨ha, w.conditions⟩⟩

/-- The prescribed affine atlas is valid precisely when the explicit
arrays have the prescribed coordinates and a family of inverse records. -/
theorem originalExplicitAtlas_valid_iff (fixed : OriginalExtraCoordinates P T) :
    (∀ r, A.HasOriginalExtrasOn fixed (tests r)) ↔
      (∀ r i (h : i ∈ fixed.labels), ((A.originalExplicitAtlas law U tests).core r).data.coordinates i =
        (Scheme.ΓSpecIso (U.X r)).commRingCatIsoToRingEquiv ((U.f r).appTop.hom (fixed.value ⟨i, h⟩))) ∧
      Nonempty (∀ r, (A.originalExplicitAtlas law U tests).chartWitness (T := T) r) := by
  constructor
  · intro valid
    have records := fun r => (A.originalExplicitAtlas_chart_iff law U tests fixed r).mp (valid r)
    exact ⟨fun r => (records r).1, ⟨fun r => Classical.choice (records r).2⟩⟩
  · rintro ⟨ha, ⟨w⟩⟩ r
    exact (A.originalExplicitAtlas_chart_iff law U tests fixed r).mpr ⟨ha r, ⟨w r⟩⟩

end IndependentMarkedDiagram
end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent
