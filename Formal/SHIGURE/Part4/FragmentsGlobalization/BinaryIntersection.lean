import Formal.SHIGURE.Part4.DeformationsObstructions.SequenceDenominator
import Mathlib.NumberTheory.Padics.RingHoms

/-! # Dyadic rationals inside the 2-adic field -/

noncomputable section
namespace SHIGURE.Binary
universe u v w t r z


open Alternating

/-- A dyadic rational in the 2-adic integer ring is an ordinary integer. -/
theorem intersection (u : away 2) (z : ℤ_[2]) (h : (z : ℚ_[2]) = u.val) :
    ∃ m : ℤ, z = m := by
  obtain ⟨a,n,ha⟩ := (Alternating.clear 2 _).mp u.property
  have eq : (a : ℤ_[2]) = 2^n * z := by
    apply Subtype.ext
    rw [PadicInt.coe_intCast, PadicInt.coe_mul,h,mul_comm]
    have e := congrArg (fun t : ℚ => (t : ℚ_[2])) ha.symm
    push_cast at e
    exact e
  have div : (2 : ℤ)^n ∣ a := by
    simpa only [Nat.cast_ofNat] using
      (PadicInt.pow_p_dvd_int_iff (p := 2) n a).mp ⟨z, by simpa using eq⟩
  obtain ⟨m,rfl⟩ := div
  refine ⟨m, mul_left_cancel₀ (show (2 : ℤ_[2])^n ≠ 0 from pow_ne_zero _ (by norm_num)) ?_⟩
  simpa only [Int.cast_mul,Int.cast_pow,Int.cast_ofNat] using eq.symm

/-- Powers of three are units at two. -/
theorem odd (v : away 3) : ∃ z : ℤ_[2], (z : ℚ_[2]) = v.val := by
  obtain ⟨a,n,ha⟩ := (Alternating.clear 3 _).mp v.property
  have hu : IsUnit (3 : ℤ_[2]) := PadicInt.isUnit_iff.mpr
    (by simpa using (PadicInt.norm_natCast_eq_one_iff (p := 2) (n := 3)).mpr (by decide))
  obtain ⟨z,h⟩ : (3 : ℤ_[2])^n ∣ (a : ℤ_[2]) := (hu.pow n).dvd
  refine ⟨z,mul_left_cancel₀ (show (3 : ℚ_[2])^n ≠ 0 from pow_ne_zero _ (by norm_num)) ?_⟩
  have e := congrArg (fun t : ℚ => (t : ℚ_[2])) ha
  push_cast at e
  rw [mul_comm _ (v.val : ℚ_[2]), e, ← PadicInt.coe_intCast, h, PadicInt.coe_mul]
  rfl

end SHIGURE.Binary
