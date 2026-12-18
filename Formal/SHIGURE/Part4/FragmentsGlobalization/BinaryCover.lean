import Formal.SHIGURE.Part4.DeformationsObstructions.SequenceIntegral
import Formal.SHIGURE.Part4.DeformationsObstructions.SequenceOverlap

/-! # The difference map of the principal cover in Proposition 13.7 -/

noncomputable section
namespace SHIGURE.Binary
universe u v w t r z


open Alternating

/-- Every overlap element is a difference, with the right chart first. -/
theorem split (x : away 6) :
    ∃ u : away 2, ∃ v : away 3, fromThree v - fromTwo u = x := by
  obtain ⟨p, n, hp⟩ := (clear 6 x.val).mp x.property
  have part (d e c : ℤ) [NeZero d] (he : e * d = 6) :
      x.val * ((c : ℚ) * (e : ℚ)^n) ∈ away d := by
    refine (clear d _).mpr ⟨c * p, n, ?_⟩
    rw [mul_left_comm x.val, mul_assoc, mul_assoc x.val, ← mul_pow,
      ← Int.cast_mul, he, hp, Int.cast_mul]
  have hc : IsCoprime (2 : ℤ) 3 := ⟨-1, 1, by decide⟩
  obtain ⟨a, b, hab⟩ : IsCoprime ((2 : ℤ)^n) (3^n) := hc.pow
  refine ⟨-⟨_, part 2 3 b (by decide)⟩, ⟨_, part 3 2 a (by decide)⟩, ?_⟩
  rw [map_neg, sub_neg_eq_add]
  apply Subtype.ext
  have h := congrArg (fun z : ℤ => x.val * (z : ℚ)) hab
  simp only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_one, mul_add, mul_one] at h
  exact h

end SHIGURE.Binary
