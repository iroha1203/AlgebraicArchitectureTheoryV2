import Formal.SHIGURE.Part4.Ariadne.PinFrameDefect
import Formal.SHIGURE.Part4.Ariadne.ScopeExample

/-! # One fixed loop and one fresh comparison in Proposition 11.10 -/

noncomputable section
namespace SHIGURE.Ariadne.Pin
open Quiver AffineTower
universe u v w t r s i j
variable {V : Type u} [Quiver.{v} V]
variable {K : Cells.{u,v,r,s} V} (D : Layout K)
variable {k : Type w} [Field k] {A : Type t} [AddCommGroup A] [Module k A]
  (L R : Edge V → (A ≃ᵃ[k] A)) (c : K.F → A) (v : Edge V → A)
  (align : ∀ f, (word R (K.left f)).linear = (word R (K.right f)).linear)
variable {x y : V}

open CellExample

/-- The nonfixed loop of `ReferenceExample.layout` in `ScopeExample`. -/
def second : Free ReferenceExample.layout :=
  ⟨⟨vertex, vertex, true⟩, Ne.symm Bool.false_ne_true⟩

/-- Even allowing every old candidate does not authorize the
new parallel name. -/
theorem denied :
    fresh ReferenceExample.layout second ∉ scope ReferenceExample.layout Set.univ :=
  forbidden _ _ _

/-- With identity reference operations, a new comparison law
holds before adjustment exactly when its prescribed value is zero. -/
theorem initial_test (k : Type w) [Field k] (a : k) :
    let R : Edge (Quiver.SingleObj Bool) → (k ≃ᵃ[k] k) := fun _ => 1
    let H := environment ReferenceExample.layout R R (fun _ => 0) (fun _ => a)
      (fun _ => rfl)
    H.delta (Sum.inr second) = 0 ↔ a = 0 := by
  intro R H
  exact new_zero ReferenceExample.layout R R (fun _ => 0) (fun _ => a) (fun _ => rfl) second

end SHIGURE.Ariadne.Pin
