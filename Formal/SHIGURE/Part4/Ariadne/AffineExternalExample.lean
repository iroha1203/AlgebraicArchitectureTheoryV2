import Formal.SHIGURE.Part4.Ariadne.AffineExternalRead
import Formal.SHIGURE.Part4.Ariadne.AffineRealExample

/-! # A visible change of attainable readings in Theorem 11.13 -/

noncomputable section
namespace SHIGURE.Ariadne.AffineTower
open CategoryTheory
universe u v w t r s
variable {k : Type u} [Field k] {A : Type v} [AddCommGroup A] [Module k A]
variable {V : Type w} [Quiver.{t} V] (L R : Edge V → (A ≃ᵃ[k] A))
variable (T : Edge V → A → A)
variable (K : Cells.{w,t,r,s} V) (c : K.F → A)
  (align : ∀ f, (word R (K.left f)).linear = (word R (K.right f)).linear)
  (D : Layout K) (S : Set D.Candidate)

open CellExample ReferenceExample

/-- With all loop names exposed, the zero shared value is attained
exactly at the zero comparison. In particular a change to one is visible. -/
theorem shared_zero (k : Type u) [Field k] (b : k) :
    (0 : Edge (Quiver.SingleObj Bool) → k) ∈
      sharedRows (table ∘ Sample.loops k) cells (fun _ => b) layout ∅ id ↔ b = 0 :=
  Sample.zero_row k b

/-- One admissible change of comparison removes an actual public value
without changing the edge tables, layout or permissions. -/
theorem shared_change (k : Type u) [Field k] :
    sharedRows (table ∘ Sample.loops k) cells (fun _ => 0) layout ∅ id ≠
    sharedRows (table ∘ Sample.loops k) cells (fun _ => 1) layout ∅ id := by
  intro h
  have hz := (shared_zero k 0).mpr rfl
  rw [h] at hz
  exact one_ne_zero ((shared_zero k 1).mp hz)

end SHIGURE.Ariadne.AffineTower
