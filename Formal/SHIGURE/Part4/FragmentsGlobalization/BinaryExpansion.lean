import Formal.SHIGURE.Part4.FragmentsGlobalization.BinaryRecursion

/-! # Surjectivity by the binary expansion in Proposition 13.7 -/

noncomputable section
namespace SHIGURE.Binary
universe u v w t r z
open Filter Topology

/-- Least nonnegative digit given by reduction modulo two. -/
def digit (x : ℤ_[2]) := x.appr 1

/-- After deleting this digit, dividing by two stays in the same ring. -/
theorem step_exists (x : ℤ_[2]) : ∃ y : ℤ_[2], x - digit x = 2 * y := by
  have h := Ideal.mem_span_singleton.mp (PadicInt.appr_spec 1 x)
  simpa [digit] using h

/-- The remaining integer after n digits. -/
def tail (x : ℤ_[2]) : ℕ → ℤ_[2]
  | 0 => x
  | n+1 => (step_exists (tail x n)).choose

/-- A sequence of ordinary integers lying in the range zero to one. -/
def expansion (x : ℤ_[2]) (n : ℕ) : ℤ := digit (tail x n)

/-- The coefficients are binary digits. -/
theorem binary (x : ℤ_[2]) (n : ℕ) :
    expansion x n = 0 ∨ expansion x n = 1 := by
  have h : digit (tail x n) < 2 := by simpa [digit] using (tail x n).appr_lt 1
  unfold expansion
  omega

/-- The weighted sum of those digits is the original 2-adic integer. -/
theorem total_expansion (x : ℤ_[2]) : total (expansion x) = x := by
  refine initial _ (tail x) (fun n => ?_)
  have h := (step_exists (tail x n)).choose_spec
  rw [expansion,Int.cast_natCast,tail,← h,sub_sub_cancel]

/-- No restriction on the target 2-adic integer is needed. -/
theorem onto : Function.Surjective total := fun x => ⟨_,total_expansion x⟩

end SHIGURE.Binary
