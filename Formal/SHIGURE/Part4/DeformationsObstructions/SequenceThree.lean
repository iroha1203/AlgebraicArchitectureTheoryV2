import Formal.SHIGURE.Part4.DeformationsObstructions.SequenceDenominator
import Formal.SHIGURE.Part4.DeformationsObstructions.SequenceDivisible
import Formal.SHIGURE.Part4.DeformationsObstructions.SequenceHomogeneous
import Mathlib.RingTheory.Coprime.Lemmas

/-! # The homogeneous group on D(3) in Example 12.8 and Proposition 13.7 -/

namespace SHIGURE.Alternating

/-- In the intersection of all powers of two in ℤ[1/3], the denominator of each
quotient is coprime to the divisor, so divisibility descends to a fixed numerator. -/
theorem vanish_three (x : away 3) (h : ∀ k : ℕ, (2 : away 3)^k ∣ x) : x = 0 := by
  obtain ⟨a, s, ha⟩ := (clear 3 x.val).mp x.property
  have hz : a = 0 := by
    apply vanish_int
    intro k
    obtain ⟨y, hy⟩ := h k
    obtain ⟨b, t, hb⟩ := (clear 3 y.val).mp y.property
    have hxy : x.val = (2 : ℚ)^k * y.val := by
      have e := congrArg (away 3).val hy
      rw [map_mul, map_pow, map_ofNat] at e
      exact e
    have hc : IsCoprime (2 : ℤ) 3 := ⟨-1, 1, by decide⟩
    have hp : IsCoprime ((2 : ℤ)^k) (3^t) := hc.pow
    apply hp.dvd_of_dvd_mul_right
    refine ⟨b * 3^s, ?_⟩
    apply Int.cast_injective (α := ℚ)
    simp only [Int.cast_mul, Int.cast_pow]
    rw [← ha, ← hb, hxy, mul_right_comm ((2 : ℚ)^k * y.val)]
    simp only [Int.cast_ofNat, mul_assoc]
  rw [hz, Int.cast_zero] at ha
  apply Subtype.ext
  exact (mul_eq_zero.mp ha).resolve_right (pow_ne_zero _ (Int.cast_ne_zero.mpr (by decide)))

/-- The full recurrence (13.4) supplies all powers of two at every stage on D(3). -/
theorem three_zero (g : Group (away 3)) : g = 0 := by
  apply Subtype.ext
  funext n
  exact vanish_three (g.val n) fun k => ⟨g.val (n+k), power g n k⟩

/-- The D(3) term in the Čech calculation (13.5) contributes no translations. -/
theorem three_trivial : Subsingleton (Group (away 3)) :=
  ⟨fun g h => (three_zero g).trans (three_zero h).symm⟩

end SHIGURE.Alternating
