import Formal.SHIGURE.Part4.Ariadne.PinPointRecover
import Formal.SHIGURE.Part4.Ariadne.PinPointImage
import Formal.SHIGURE.Part4.Ariadne.ScopeExample

/-! # A repair selected by one comparison in Proposition 11.10 -/

noncomputable section
namespace SHIGURE.Ariadne.Pin
open Quiver AffineTower
universe w t
variable {k : Type w} [Field k] {A : Type t} [AddCommGroup A] [Module k A]

open CellExample
namespace Loops

/-- Let both actual loops have the identity reference. -/
def unit (k : Type w) [Field k] : Edge (Quiver.SingleObj Bool) → (k ≃ᵃ[k] k) := fun _ => 1

/-- Change only the second, nonfixed loop. -/
def chosen (a : A) (e : Edge (Quiver.SingleObj Bool)) : A :=
  if (e.2.2 : Bool) then a else 0

/-- For the permitted candidate and comparison by any vector,
the two loop values are realized by an actual repair. -/
theorem permitted (a : k) :
    chosen a ∈ Set.range (value ReferenceExample.layout (unit k) (unit k) (fun _ => a)
      (fun _ => rfl) (S := Set.univ)) := by
  rw [mem_value_iff]
  refine ⟨?_, ?_, fun e he => (he trivial).elim⟩
  · intro f
    change shift k a * (shift k 0 * 1 * 1) = shift k a * 1 * 1
    have z : shift k (0 : k) = 1 := AffineEquiv.ext fun x => zero_add x
    simp only [z, mul_one]
  · intro e he
    exact if_neg (show (e.2.2 : Bool) ≠ true from fun h =>
      Bool.false_ne_true ((show (e.2.2 : Bool) = false from he).symm.trans h))

/-- The concrete point environment keeps exactly the chosen value.
The zero tuple is in its shared image precisely for zero comparison. -/
theorem distinguishes (a : k) :
    ∃ p : Repair (frame (unit k) (unit k) cells (fun _ => a) (fun _ => rfl))
        ReferenceExample.layout Set.univ,
      Set.range (output ReferenceExample.layout (unit k) (unit k) (fun _ => a)
        (fun _ => rfl) p) = {chosen a} ∧
      ((0 : Edge (Quiver.SingleObj Bool) → k) ∈ Set.range (output ReferenceExample.layout
        (unit k) (unit k) (fun _ => a) (fun _ => rfl) p) ↔ a = 0) := by
  obtain ⟨p, hp⟩ := permitted a
  refine ⟨p, ?_⟩
  rw [singleton, hp]
  refine ⟨rfl, ?_⟩
  change (0 : Edge (Quiver.SingleObj Bool) → k) = chosen a ↔ _
  constructor
  · intro h
    exact (congrFun h ⟨vertex, vertex, true⟩).symm
  · rintro rfl
    funext e
    change (0 : k) = if (e.2.2 : Bool) then 0 else 0
    exact (ite_self _).symm

end Loops

end SHIGURE.Ariadne.Pin
