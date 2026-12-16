import Formal.SHIGURE.Part4.Ariadne.SectionsExact
import Formal.SHIGURE.Part4.Ariadne.SectionsExample

/-! # Visible disagreement on a shared candidate in Theorem 11.6 -/

noncomputable section
namespace SHIGURE.Ariadne.ReferenceExample
open CategoryTheory CellExample Piece
universe u
variable {G : Type u} [CommGroup G]

/-- A nonidentity correction on the right loop survives restriction to the face. -/
theorem onFace_ne (g : G) (hg : g ≠ 1) : onFace g ≠ 0 := by
  intro h
  have e := onFace_equation g
  rw [h] at e
  exact local_unchanged g hg e

/-- Equal repairs on repeated pieces glue. -/
theorem compatible_pair (g : G) :
    (onFace g, onFace g) ∈ Set.range (pair (fibers G) firstLoop.edges
      boundary.edges boundary.edges) :=
  ⟨⟨rightOnly g, discarded g⟩, rfl⟩

/-- Disagreement on the second loop cannot come from a global relative cochain. -/
theorem incompatible_pair (g : G) (hg : g ≠ 1) :
    (onFace g, 0) ∉ Set.range (pair (fibers G) firstLoop.edges
      boundary.edges boundary.edges) := by
  rintro ⟨d, e⟩
  have h : project (fibers G) firstLoop.edges boundary.edges d = onFace g := congrArg Prod.fst e
  exact onFace_ne g hg (h.symm.trans (congrArg Prod.snd e))

end SHIGURE.Ariadne.ReferenceExample
