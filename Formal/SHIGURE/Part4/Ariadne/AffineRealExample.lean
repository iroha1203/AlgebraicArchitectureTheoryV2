import Formal.SHIGURE.Part4.Ariadne.AffineRealData
import Formal.SHIGURE.Part4.Ariadne.AffineLawExample
import Formal.SHIGURE.Part4.Ariadne.ScopeExample
import Formal.SHIGURE.Part4.Ariadne.RepairLoopExample

/-! # Detecting a comparison and a stabilizer from tables in Theorem 11.13 -/

noncomputable section
namespace SHIGURE.Ariadne.AffineTower.Sample
open CellExample ReferenceExample
universe u
variable (k : Type u) [Field k]

/-- The zero row on the actual identity loops solves the face
equation precisely for the identity comparison. -/
theorem zero_row (b : k) :
    (∃ a : Rows (table ∘ loops k) cells (fun _ => b) layout ∅, a.val = 0) ↔ b = 0 := by
  have he : edgeTest (table ∘ loops k) cells 0 = 0 := by
    rw [show table ∘ loops k = fun e x => loops k e x from rfl,
      edge_test (loops k) (loops k), map_zero]
  have hd (f : cells.F) : faceDefect (table ∘ loops k) cells (fun _ => b) f = b := by
    change b + 0 - 0 = b
    rw [add_zero, sub_zero]
  constructor
  · rintro ⟨⟨_, _, _, eq⟩, rfl⟩
    rw [he, eq_comm, neg_eq_zero] at eq
    exact (hd ()).symm.trans (congrFun eq ())
  · rintro rfl
    refine ⟨⟨0, fun _ _ => rfl, fun _ _ => rfl, ?_⟩, rfl⟩
    rw [he, show faceDefect (table ∘ loops k) cells (fun _ => 0) = 0 from funext hd, neg_zero]

/-- The same nonzero translation of the unique vertex is retained
on the free presentation and rejected when that vertex is fixed. -/
theorem constant_move :
    (∃ v : Moves (table ∘ loops k) cells freeLayout 0 0, v.val = fun _ => 1) ∧
      ¬ ∃ v : Moves (table ∘ loops k) cells layout 0 0, v.val = fun _ => 1 := by
  constructor
  · refine ⟨⟨fun _ => 1, fun _ hx => False.elim hx, ?_⟩, rfl⟩
    rw [zero_add]
    funext e
    change (0 : k) = 1 - (1 - 0)
    rw [sub_zero, sub_self]
  · rintro ⟨v, hv⟩
    have hz := v.property.1 vertex trivial
    rw [hv] at hz
    exact one_ne_zero hz

end SHIGURE.Ariadne.AffineTower.Sample
