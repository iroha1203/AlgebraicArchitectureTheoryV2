import Formal.SHIGURE.Part4.FragmentsGlobalization.BinaryRecursion
import Formal.SHIGURE.Part4.HomologicalFoundations.TowerProtocol

/-! # The integer kernel test for equation (13.6) -/

noncomputable section
namespace SHIGURE.Binary
universe u v w t r z
open Filter Topology

/-- An integral total forces the exact divisibilities of all prefixes. -/
theorem divisible {a : ℕ → ℤ} {m : ℤ} (h : total a = m) (n : ℕ) :
    (2 : ℤ)^n ∣ m - partialSum a n := by
  have t := telescope a (remainder a) (recurrence a) n
  have e : remainder a 0 = m := by simpa [remainder] using h
  rw [e,← Int.cast_sub] at t
  have v : (2 : ℤ_[2])^n ∣ ((m - partialSum a n : ℤ) : ℤ_[2]) := ⟨_,t⟩
  simpa only [Nat.cast_ofNat] using
    (PadicInt.pow_p_dvd_int_iff (p := 2) n (m - partialSum a n)).mp (by simpa using v)

/-- The actual integer solution from a total equal to m. -/
def primitive (a : ℕ → ℤ) (m : ℤ) (n : ℕ) := (m - partialSum a n) / 2^n

/-- Consecutive prefix equations imply the prescribed integer recurrence. -/
theorem primitive_eq {a : ℕ → ℤ} {m : ℤ} (h : total a = m) (n : ℕ) :
    primitive a m n - 2 * primitive a m (n+1) = a n := by
  apply mul_left_cancel₀ (show (2 : ℤ)^n ≠ 0 by positivity)
  rw [mul_sub,← mul_assoc,← pow_succ,primitive,primitive,
    Int.mul_ediv_cancel' (divisible h n),Int.mul_ediv_cancel' (divisible h (n+1)),
    partialSum,partialSum,Finset.sum_range_succ]
  abel

/-- The integer image of the difference operator is the exact
preimage of the integers under the weighted sum. -/
theorem integral_iff (a : ℕ → ℤ) :
    (∃ m : ℤ, total a = m) ↔
      (Submodule.Quotient.mk a : CountableTower.LimOne
        (M := fun _ => ℤ) (CountableTower.doubling ℤ)) = 0 := by
  rw [CountableTower.class_eq_zero_iff]
  simp only [CountableTower.doubling_apply]
  constructor
  · rintro ⟨m,h⟩
    exact ⟨primitive a m,primitive_eq h⟩
  · rintro ⟨c,h⟩
    refine ⟨c 0,initial a (fun n => c n) (fun n => ?_)⟩
    simpa only [Int.cast_sub,Int.cast_mul,Int.cast_ofNat] using
      congrArg (fun x : ℤ => (x : ℤ_[2])) (h n)

end SHIGURE.Binary
