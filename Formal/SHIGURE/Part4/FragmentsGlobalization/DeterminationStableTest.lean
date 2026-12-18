import Formal.SHIGURE.Part4.FragmentsGlobalization.DeterminationSections
import Mathlib.CategoryTheory.Functor.OfSequence

/-! # Stabilization after a nonbijective transition

Proposition 13.9 requires bijections only from the specified
stage onward. The two evaluations test the role of that stage.
-/

noncomputable section
namespace SHIGURE.Determination
universe u v w t r z
open CategoryTheory Limits Opposite Solutions
namespace Stable

/-- At zero both bits restrict to false. All later maps are identities. -/
def bits : ℕᵒᵖ ⥤ Type :=
  Functor.ofOpSequence (X := fun _ => Bool) (fun n b => if n = 0 then false else b)

/-- Evaluate the actual adjacent morphism. -/
theorem bits_apply (n : ℕ) (b : Bool) :
    step bits n b = if n = 0 then false else b := by
  unfold step bits
  rw [Functor.ofOpSequence_map_homOfLE_succ]

/-- Stage one determines the full compatible sequence. -/
theorem one_determines : Function.Bijective (limit.π bits (op 1)) := by
  apply stable
  intro n hn
  have e : step bits n = (id : Bool → Bool) := funext fun b =>
    (bits_apply n b).trans (if_neg (by omega))
  rw [e]
  exact Function.bijective_id

/-- The previous stage misses true, even though stage one suffices. -/
theorem zero_misses : ¬ Function.Surjective (limit.π bits (op 0)) := by
  intro h
  obtain ⟨x,hx⟩ := h true
  have e := ConcreteCategory.congr_hom (limit.w bits (homOfLE (Nat.le_succ 0)).op) x
  change step bits 0 (limit.π bits (op 1) x) = limit.π bits (op 0) x at e
  rw [bits_apply,hx] at e
  contradiction

end Stable

end SHIGURE.Determination
