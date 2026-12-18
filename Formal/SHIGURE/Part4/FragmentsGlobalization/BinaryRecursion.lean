import Formal.SHIGURE.Part4.FragmentsGlobalization.BinarySum
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-! # Partial sums and the remainder of equation (13.6) -/

noncomputable section
namespace SHIGURE.Binary
universe u v w t r z
open Filter Topology

/-- The integer prefix of the weighted series. -/
def partialSum (a : ℕ → ℤ) (n : ℕ) : ℤ := ∑ i ∈ Finset.range n, 2^i * a i

/-- The remainder sequence in the complete ring. -/
def remainder (a : ℕ → ℤ) (n : ℕ) : ℤ_[2] := total (fun i => a (n+i))

/-- The initial remainder is the entire weighted sum. -/
theorem remainder_zero (a : ℕ → ℤ) : remainder a 0 = total a := by
  simp [remainder]

/-- The next prefix adds precisely the next weighted coefficient. -/
theorem partialSum_succ (a : ℕ → ℤ) (n : ℕ) :
    partialSum a (n+1) = partialSum a n + 2^n * a n :=
  Finset.sum_range_succ _ _

/-- Splitting off the constant term gives the preservation equation. -/
theorem recurrence (a : ℕ → ℤ) (n : ℕ) :
    remainder a n - 2 * remainder a (n+1) = a n := by
  have h := converges (fun i => (a (n+i) : ℤ_[2]))
  have k := converges (fun i => (a (n+1+i) : ℤ_[2]))
  apply sub_eq_iff_eq_add.mpr
  refine h.tsum_eq_zero_add.trans (congrArg₂ (· + ·) (by simp) ?_)
  refine Eq.trans ?_ (k.tsum_mul_left 2)
  apply tsum_congr
  intro i
  rw [pow_succ',mul_assoc,show n+(i+1) = n+1+i by omega]

/-- The finite telescoping identity for arbitrary 2-adic solutions. -/
theorem telescope (a : ℕ → ℤ) (c : ℕ → ℤ_[2])
    (e : ∀ n, c n - 2 * c (n+1) = a n) (n : ℕ) :
    c 0 - (partialSum a n : ℤ_[2]) = 2^n * c n := by
  induction n with
  | zero => simp [partialSum]
  | succ n ih =>
    rw [partialSum_succ,Int.cast_add,← sub_sub,ih,
      Int.cast_mul,Int.cast_pow,Int.cast_ofNat,← mul_sub,← e n]
    rw [sub_sub_cancel,pow_succ,mul_assoc]

/-- The geometric remainder goes to zero, so every such solution
has initial value exactly the weighted sum. -/
theorem initial (a : ℕ → ℤ) (c : ℕ → ℤ_[2])
    (e : ∀ n, c n - 2 * c (n+1) = a n) : total a = c 0 := by
  have t : Tendsto (fun n => (partialSum a n : ℤ_[2])) atTop (𝓝 (total a)) := by
    simpa only [partialSum,Int.cast_sum,Int.cast_mul,Int.cast_pow,Int.cast_ofNat] using
      (hasSum a).tendsto_sum_nat
  have f := tendsto_nhds_unique
    ((tendsto_const_nhds (x := c 0)).sub t)
    (show Tendsto (fun n => c 0 - (partialSum a n : ℤ_[2])) atTop (𝓝 0) from by
      simp_rw [telescope a c e]
      exact (converges c).tendsto_atTop_zero)
  exact (sub_eq_zero.mp f).symm

end SHIGURE.Binary
