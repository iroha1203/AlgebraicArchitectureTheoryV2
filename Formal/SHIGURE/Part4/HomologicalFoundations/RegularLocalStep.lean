import Mathlib.RingTheory.Ideal.Cotangent
import Mathlib.RingTheory.KrullDimension.Regular

/-! # Lower bound on the dimension after removing a parameter (C.2) -/

namespace SHIGURE.RationalPoint
open IsLocalRing
variable {R : Type*} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]

/-- In the dimension induction, killing a parameter costs at most one dimension. -/
theorem dimension_after_parameter {n : ℕ} (hd : (n : WithBot ℕ∞) + 1 ≤ ringKrullDim R)
    {x : R} (hx : x ∈ maximalIdeal R) :
    (n : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ Ideal.span {x}) := by
  rw [← maximalIdeal_height_eq_ringKrullDim] at hd
  have h := hd.trans (Ideal.height_le_ringKrullDim_quotient_add_one hx)
  generalize ringKrullDim (R ⧸ Ideal.span {x}) = d at *
  cases d with
  | bot => simp at h
  | coe d =>
    induction d using ENat.recTopCoe with
    | top =>
      rw [← WithBot.coe_natCast, WithBot.coe_le_coe]
      exact le_top
    | coe m =>
      have hnm : n + 1 ≤ m + 1 := by exact_mod_cast h
      exact_mod_cast (Nat.le_of_succ_le_succ hnm)

end SHIGURE.RationalPoint
