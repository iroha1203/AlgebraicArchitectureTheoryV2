import Formal.SHIGURE.Part4.Ariadne.ReferenceExample
import Formal.SHIGURE.Part4.Ariadne.ReferenceAgreement

/-! # Nonzero face defects with equal transport in Construction 11.2 -/

noncomputable section
namespace SHIGURE.Ariadne.ReferenceExample
open CategoryTheory
universe u
variable {G : Type u} [CommGroup G]

/-- The observed discrepancy is precisely the given comparison. -/
theorem delta_coordinate (g : G) (f : CellExample.cells.F) :
    (frame g).delta f = coordinate (CellExample.cells.tgt f) g := by
  symm
  apply (frame g).delta_unique
  rw [path_eq_id, path_eq_id]
  rfl

/-- The defect vanishes exactly for the neutral loop. -/
theorem delta_iff (g : G) (f : CellExample.cells.F) :
    (frame g).delta f = 0 ↔ g = 1 := by
  rw [(frame g).delta_zero_iff, path_eq_id, path_eq_id, Category.id_comp]
  rfl

/-- Equal transport does not imply the face equation. -/
theorem contrast [Nontrivial G] (f : CellExample.cells.F) :
    (frame (1 : G)).delta f = 0 ∧
    ∃ g : G, (frame g).delta f ≠ 0 ∧
      (selection G).rho (CellExample.cells.left f) =
      (selection G).rho (CellExample.cells.right f) := by
  obtain ⟨g, h⟩ := exists_ne (1 : G)
  exact ⟨(delta_iff 1 f).mpr rfl, g, fun e => h ((delta_iff g f).mp e),
    (frame g).rho_face f⟩

end SHIGURE.Ariadne.ReferenceExample
