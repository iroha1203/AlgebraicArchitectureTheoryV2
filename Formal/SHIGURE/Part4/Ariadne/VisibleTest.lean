import Formal.SHIGURE.Part4.Ariadne.VisibleActual
import Formal.SHIGURE.Part4.Ariadne.VisibleExample
import Formal.SHIGURE.Part4.Ariadne.VisibleHidden
import Formal.SHIGURE.Part4.Ariadne.VisibleRepair
import Formal.SHIGURE.Part4.Ariadne.FiberTest

/-! # Existence and inconsistency on actual loop presentations -/

noncomputable section
namespace SHIGURE.Ariadne.ReferenceExample
open CategoryTheory CellExample Assembly Visible Fiber
universe u
variable (k : Type u) [Field k]

/-- Fixing the two loops and changing the defect to one enforces the
inconsistent affine equation, even when there are no public variables. -/
theorem fixed_inconsistent :
    ∀ z, z ∈ relation (frozenSystem k 1) ↔ (0 : k) = 1 :=
  inconsistent (frozenSystem k 1) (frozen_empty k).1

/-- A singleton cover with no visible edges reconstructs an actual global
repair at empty permissions from a public value and zero internal entries. -/
theorem hidden_exists : Nonempty (Repair (frame (1 : Multiplicative k)) hiddenLayout ∅) := by
  let C := fun _ : Unit => hiddenChart k
  have outside : ∀ i j : Unit, j ≠ i → (C j).U.edges ⊆ (C i).O :=
    fun i j h => False.elim (h (Subsingleton.elim j i))
  apply (nonempty_repair_iff C outside (hidden_cover k).1.2 ∅).mpr
  exact ⟨⟨fun _ => (hiddenPoint k 1).point.1, fun _ e => False.elim e.property,
    fun _ _ _ _ _ => rfl⟩⟩

end SHIGURE.Ariadne.ReferenceExample
