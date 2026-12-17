import Mathlib.Algebra.Module.CharacterModule

/-! # The prescribed character values in Theorem 11.23 -/

noncomputable section
namespace SHIGURE.Ariadne.Freeze
variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

/-- The subgroup of ℚ/ℤ killed by m. For positive m the next lemma
identifies it with the fractions of denominator m, modulo integers. -/
def fractions (m : ℕ) : AddSubgroup (AddCircle (1 : ℚ)) where
  carrier := {x | m • x = 0}
  zero_mem' := smul_zero m
  add_mem' := by
    intro x y hx hy
    exact (smul_add m x y).trans ((congrArg₂ (· + ·) hx hy).trans (zero_add _))
  neg_mem' := by
    intro x hx
    exact (smul_neg m x).trans ((congrArg Neg.neg hx).trans neg_zero)

/-- The specified value group consists exactly of the classes of j/m. -/
theorem mem_fractions {m : ℕ} (hm : 0 < m) (x : AddCircle (1 : ℚ)) :
    x ∈ fractions m ↔ ∃ j : ℕ, j < m ∧ ((j / (m : ℚ) : ℚ) : AddCircle (1 : ℚ)) = x := by
  letI : Fact (0 < (1 : ℚ)) := ⟨zero_lt_one⟩
  change m • x = 0 ↔ _
  simpa only [mul_one] using (AddCircle.nsmul_eq_zero_iff (u := x) hm)

/-- The finite coefficient dual of Theorem 11.23. -/
abbrev Characters (m : ℕ) (A : Type*) [AddCommGroup A] := A →+ fractions m

end SHIGURE.Ariadne.Freeze
