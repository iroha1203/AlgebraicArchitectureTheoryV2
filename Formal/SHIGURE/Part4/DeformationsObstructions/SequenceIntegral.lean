import Formal.SHIGURE.Part4.DeformationsObstructions.SequenceDenominator
import Mathlib.RingTheory.Coprime.Lemmas

/-! # Gluing a matching coordinate on the principal cover in Example 12.8 -/

namespace SHIGURE.Alternating

/-- For strict matching in Example 12.8, a common coordinate on the overlap
belongs to both localizations `away 2` and `away 3`. Bézout coefficients for
the two denominators recover an integer with this coordinate. -/
theorem integral (x : ℚ) (a : x ∈ away 2) (b : x ∈ away 3) :
    ∃ z : ℤ, (z : ℚ) = x := by
  obtain ⟨p, n, hp⟩ := (clear 2 x).mp a
  obtain ⟨q, m, hq⟩ := (clear 3 x).mp b
  have hc : IsCoprime (2 : ℤ) 3 := ⟨-1, 1, by decide⟩
  obtain ⟨u, v, huv⟩ : IsCoprime ((2 : ℤ)^n) (3^m) := hc.pow
  have h := congrArg (fun z : ℤ => (z : ℚ)) huv
  simp only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_one] at h
  refine ⟨u * p + v * q, ?_⟩
  rw [Int.cast_add, Int.cast_mul, Int.cast_mul, ← hp, ← hq,
    mul_left_comm (u : ℚ) x, mul_left_comm (v : ℚ) x, ← mul_add, h, mul_one]

end SHIGURE.Alternating
