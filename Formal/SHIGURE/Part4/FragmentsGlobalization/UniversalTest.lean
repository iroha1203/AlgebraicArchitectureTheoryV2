import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalPolynomial

/-! # Testing the two sets of variables in Proposition 13.7 -/

noncomputable section
namespace SHIGURE.Universal
universe u v w t r z
open MvPolynomial

namespace Test

/-- The zero family kills the parameters. -/
theorem zero (n : ℕ) :
    eval (fun _ => (0 : ℤ)) (eliminate (algebraMap S A (y n))) = 0 := by
  simp [eliminate_y]

/-- Constant changes of one give parameter minus one. -/
theorem ones (n : ℕ) :
    eval (fun _ => (1 : ℤ)) (eliminate (algebraMap S A (y n))) = -1 := by
  norm_num [eliminate_y]

/-- The two polynomial copies must not be identified by the identity map. -/
theorem distinct (n : ℕ) : algebraMap S A (y n) ≠ c n := by
  intro h
  have e := ones n
  rw [h,eliminate_c,eval_X] at e
  exact (by decide : (1 : ℤ) ≠ -1) e

end Test

end SHIGURE.Universal
