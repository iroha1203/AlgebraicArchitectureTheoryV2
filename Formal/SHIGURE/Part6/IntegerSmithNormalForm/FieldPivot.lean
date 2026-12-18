import Formal.SHIGURE.Part6.IntegerSmithNormalForm.SmithNormalForm
import Mathlib.Algebra.Field.Basic

/-! # Elimination over a field in Lemma 19.6

## Implementation notes

Multiplying the pivot row by the inverse entry normalizes every nonzero
pivot to one. Thus clearing the two axes is ordinary elimination and no
improvement step can occur. Only field operations and equality are needed.
-/

namespace SHIGURE.Smith

universe u

/-- Gaussian elimination, with a unit at every pivot and no bad entries. -/
def fieldStrategy (K : Type u) [Field K] [DecidableEq K] : Strategy K where
  quot b a := b / a
  exact_mul := by
    intro a b h
    by_cases ha : a = 0
    · subst a
      rw [zero_dvd_iff.mp h]
      simp
    · exact div_mul_cancel₀ b ha
  normal := fun a => a = 1
  factor := fun a => if h : a = 0 then 1 else (Units.mk0 a h)⁻¹
  normalize := by
    intro a ha
    simp [ha]
  nonzero := fun _ h => h.symm ▸ one_ne_zero
  smaller := fun _ _ => False
  wf := ⟨fun _ => .intro _ fun _ h => False.elim h⟩
  improve := by
    intro m n A i h hbad
    exact False.elim (hbad (by rw [h]; exact one_dvd _))

variable {K : Type u} [Field K] [DecidableEq K] {m n : ℕ}

/-- Field implementation of the two-sided reduction of Lemma 19.6. -/
def fieldForm (A : Mat K m n) : Form (fieldStrategy K).toArithmetic A :=
  (fieldStrategy K).reduce A

/-- All nonzero diagonal entries produced by Gaussian elimination are one. -/
theorem field_entry (A : Mat K m n) (i) : (fieldForm A).diag.entries i = 1 :=
  (fieldForm A).diag.normal i

end SHIGURE.Smith
