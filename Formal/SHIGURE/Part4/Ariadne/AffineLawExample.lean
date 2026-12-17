import Formal.SHIGURE.Part4.Ariadne.AffineLawDefect
import Formal.SHIGURE.Part4.Ariadne.CellDiagramExample

/-! # A face with variable comparison in Theorem 11.13 -/

noncomputable section
namespace SHIGURE.Ariadne.AffineTower.Sample
open CellExample
universe u

/-- Both loop operations are identities on the field. -/
def loops (k : Type u) [Field k] : Edge (Quiver.SingleObj Bool) → (k ≃ᵃ[k] k) :=
  fun _ => 1

/-- The two distinct edge names give agreeing linear parts. -/
theorem same (k : Type u) [Field k] :
    ∀ f, (AffineTower.word (loops k) (cells.left f)).linear =
      (AffineTower.word (loops k) (cells.right f)).linear := fun _ => rfl

/-- On a finite diagram, even equal reference operations can fail
the face law. Comparison zero works, while one fails over any field. -/
theorem law (k : Type u) [Field k] (b : k) :
    (frame (loops k) (loops k) cells (fun _ => b) (same k)).delta () = 0 ↔ b = 0 := by
  rw [← (label (loops k) (loops k) (cells.tgt ())).injective.eq_iff, map_zero, delta]
  change b + 0 - 0 = 0 ↔ b = 0
  rw [add_zero, sub_zero]

end SHIGURE.Ariadne.AffineTower.Sample
