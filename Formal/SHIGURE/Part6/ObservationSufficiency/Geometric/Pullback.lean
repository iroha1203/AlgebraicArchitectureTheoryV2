import Formal.SHIGURE.Part6.ObservationSufficiency.Geometric.Etale
import Formal.SHIGURE.Part6.ObservationSufficiency.Geometric.Surjective
import Mathlib.AlgebraicGeometry.Sites.MorphismProperty

/-! # A regular section after the étale cover of Example 20.11

## Implementation notes

The singleton family is a cover in the precoverage generating the étale
topology. Use the diagonal of the actual self-pullback. The two projection
identities show that the corresponding regular choice is z itself.
-/

noncomputable section
namespace SHIGURE.Query.Geometric
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CommRingCat
open SHIGURE.Diagnostic.Numbering
universe u
variable (k : Type u) [Field k]

/-- Squaring alone forms a covering family for the étale precoverage. -/
theorem cover (h₂ : (2 : k) ≠ 0) :
    Presieve.singleton (square k) ∈ Scheme.precoverage @Etale (torus k) := by
  letI := surjective k
  exact (Scheme.singleton_mem_precoverage_iff _ _).mpr
    ⟨(square k).surjective, etale k h₂⟩

/-- A regular section of the self-pullback with first projection the identity. -/
def diagonal : Section (pullback.fst (square k) (square k)) :=
  fiberEquiv _ _ ⟨𝟙 _, Category.id_comp _⟩

/-- The chosen lifted point is the input point of the covering torus. -/
theorem diagonal_snd :
    (diagonal k).val ≫ pullback.snd (square k) (square k) = 𝟙 _ :=
  fiberEquiv_snd _ _ _

/-- In Laurent coordinates the chosen square root on the cover is z. -/
theorem diagonal_coordinate :
    (Spec.preimage ((diagonal k).val ≫ pullback.snd (square k) (square k))).hom
      (parameter k) = parameter k := by
  rw [diagonal_snd, Spec.preimage_id]
  rfl

/-- This coordinate solves the pulled-back equation of the original square map. -/
theorem diagonal_square :
    (Spec.preimage ((diagonal k).val ≫ pullback.snd (square k) (square k))).hom
      (parameter k) ^ 2 = (Spec.preimage (square k)).hom (parameter k) := by
  rw [diagonal_coordinate, square_parameter]

end SHIGURE.Query.Geometric
