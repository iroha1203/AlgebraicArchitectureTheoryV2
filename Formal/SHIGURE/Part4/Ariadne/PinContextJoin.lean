import Formal.SHIGURE.Part4.Ariadne.PinPointImage

/-! # Strict existence in Proposition 11.10 -/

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
variable {S : Set D.Candidate} (p : Repair (frame L R K c align) D S)
variable {I : Type*} {J : Type*} {B : Type*} {E : Type*} (X : E → Type*)

/-- A strict pair remembers both actual repairs and equates
every shared value. This is the object test, before quotienting. -/
abbrev Join (f : I → B) (g : J → B) := {a : I × J // f a.1 = g a.2}

/-- Elimination of internal variables is exactly taking the image. -/
theorem join_iff (f : I → B) (g : J → B) :
    Nonempty (Join f g) ↔ (Set.range f ∩ Set.range g).Nonempty := by
  constructor
  · rintro ⟨⟨⟨a, b⟩, h⟩⟩
    exact ⟨g b, ⟨a, h⟩, b, rfl⟩
  · rintro ⟨_, ⟨a, rfl⟩, ⟨b, hb⟩⟩
    exact ⟨⟨(a, b), hb.symm⟩⟩

/-- A test by the actual point environment detects precisely the
membership of the prescribed correction in the shared relation. -/
theorem join_pin (f : I → Edge V → A) :
    Nonempty (Join f (output D L R c align p)) ↔ value D L R c align p ∈ Set.range f := by
  rw [join_iff, singleton]
  exact ⟨fun ⟨_, h, g⟩ => (Set.mem_singleton_iff.mp g) ▸ h, fun h => ⟨_, h, rfl⟩⟩

end SHIGURE.Ariadne.Pin
