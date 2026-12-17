import Formal.SHIGURE.Part4.Ariadne.PinContextJoin

/-! # Testing any two shared relations in Proposition 11.10 -/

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

/-- Proposition 11.10 for one shared scope. The internal repairs
may come from unrelated types and permission sets. Only their
restrictions must be actual shared repairs. The environment family
may use any presentations realizing the same tests as the pins. -/
theorem detect (f : I → Edge V → A) (g : J → Edge V → A)
    (ext : ∀ e, X e → Edge V → A)
    (hf : ∀ a, f a ∈ Set.range (value D L R c align (S := S)))
    (hg : ∀ b, g b ∈ Set.range (value D L R c align (S := S)))
    (pins : ∀ q : Repair (frame L R K c align) D S,
      ∃ e, Set.range (ext e) = Set.range (output D L R c align q)) :
    Set.range f = Set.range g ↔
      ∀ e, Nonempty (Join f (ext e)) ↔ Nonempty (Join g (ext e)) := by
  constructor
  · intro h e
    rw [join_iff, join_iff, h]
  · intro h
    have test (q : Repair (frame L R K c align) D S) :
        value D L R c align q ∈ Set.range f ↔ value D L R c align q ∈ Set.range g := by
      obtain ⟨e, he⟩ := pins q
      rw [← join_pin, ← join_pin, join_iff, join_iff, ← he]
      exact (join_iff f (ext e)).symm.trans ((h e).trans (join_iff g (ext e)))
    apply Set.Subset.antisymm
    · rintro _ ⟨a, rfl⟩
      obtain ⟨q, hq⟩ := hf a
      rw [← hq, ← test q]
      exact ⟨a, hq.symm⟩
    · rintro _ ⟨b, rfl⟩
      obtain ⟨q, hq⟩ := hg b
      rw [← hq, test q]
      exact ⟨b, hq.symm⟩

/-- A literal copy of the actual pin among the admissible
environments always supplies the required range equality. -/
theorem pin_range (f : I → Edge V → A)
    (e : Repair (pin D L R c align p) (layout D) (scope D S) ≃ I)
    (he : ∀ q, f (e q) = output D L R c align p q) :
    Set.range f = Set.range (output D L R c align p) := by
  rw [← show f ∘ e = output D L R c align p from funext he]
  exact (e.surjective.range_comp f).symm

end SHIGURE.Ariadne.Pin
