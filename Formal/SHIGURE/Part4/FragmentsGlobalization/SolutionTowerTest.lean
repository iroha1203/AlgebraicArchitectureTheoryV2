import Formal.SHIGURE.Part4.FragmentsGlobalization.SolutionTower
import Formal.SHIGURE.Part4.FragmentsGlobalization.SolutionFinite
import Mathlib.CategoryTheory.Functor.OfSequence

/-! # Two independent sufficient hypotheses of Theorem 13.3 -/

noncomputable section
namespace SHIGURE.Solutions
universe u v w t r z
open CategoryTheory Limits Opposite

namespace Test

/-- A single self-map, repeated at every transition. -/
def repeatMap {X : Type} (f : X → X) : ℕᵒᵖ ⥤ Type :=
  Functor.ofOpSequence (X := fun _ => X) (fun _ => f)

/-- The transition really is the stated map at every level. -/
theorem repeated {X : Type} (f : X → X) (n : ℕ) (x : X) :
    step (repeatMap f) n x = f x := by
  unfold step repeatMap
  rw [Functor.ofOpSequence_map_homOfLE_succ]

/-- A constant bit transition is not onto, yet the finite theorem applies. -/
theorem constant_bits :
    Nonempty (limit (repeatMap (fun _ : Bool => false))) ∧
      ¬ Function.Surjective (step (repeatMap (fun _ : Bool => false)) 0) := by
  let f := fun _ : Bool => false
  haveI : ∀ i, Nonempty ((repeatMap f).obj i) := fun _ => ⟨false⟩
  haveI : ∀ i, Finite ((repeatMap f).obj i) := fun _ => inferInstanceAs (Finite Bool)
  refine ⟨nonempty_limit (repeatMap f),?_⟩
  intro h
  obtain ⟨x,hx⟩ := h true
  exact Bool.false_ne_true ((repeated f 0 x).symm.trans hx)

/-- An infinite fiber causes no problem in a surjective tower. -/
theorem infinite_onto : Nonempty (limit (repeatMap (id : ℕ → ℕ))) := by
  haveI : Nonempty ((repeatMap (id : ℕ → ℕ)).obj (op 0)) := ⟨(0 : ℕ)⟩
  exact tower_nonempty _ (fun n y => ⟨y,repeated id n y⟩)

/-- Successor on naturals has inhabited levels but no compatible family. -/
theorem successor : ¬ (repeatMap Nat.succ).sections.Nonempty := by
  rintro ⟨x,h⟩
  let a : ℕ → ℕ := fun n => x (op n)
  have e (n : ℕ) : a (n+1) + 1 = a n :=
    (repeated Nat.succ n (a (n+1))).symm.trans (h (homOfLE (Nat.le_succ n)).op)
  have b (n : ℕ) : a n + n = a 0 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [← ih,← e n]; omega
  have := b (a 0 + 1)
  omega

end Test

end SHIGURE.Solutions
