import Formal.SHIGURE.Part4.FragmentsGlobalization.DyadicFree
import Formal.SHIGURE.Part4.DeformationsObstructions.SequenceUnits

/-! # The augmentation to the actual localization in Proposition 13.7 -/

noncomputable section
namespace SHIGURE.Dyadic
universe u v w t r z
open Alternating

/-- Send the nth generator to one over two to the nth power. -/
def fraction : F ℤ →ₗ[ℤ] away 2 :=
  Finsupp.lift _ ℤ ℕ (fun i => reciprocal 2 ^ i)

/-- The specified choice of sign on the generators. -/
theorem fraction_e (n : ℕ) : fraction (e ℤ n) = reciprocal 2 ^ n := by
  simp [fraction,e]

/-- Integer multiples at the nth stage have the expected rational value. -/
theorem fraction_val (a : ℤ) (n : ℕ) :
    (fraction (a • e ℤ n)).val = (a : ℚ) / 2^n := by
  rw [map_smul,fraction_e,zsmul_eq_mul]
  change (a : ℚ) * (1 / ((2 : ℤ) : ℚ))^n = _
  rw [Int.cast_ofNat,div_pow,one_pow,mul_one_div]

/-- Every dyadic fraction is obtained at one finite stage. -/
theorem onto : Function.Surjective fraction := by
  intro x
  obtain ⟨a,n,h⟩ := (mem_away 2 _).mp x.property
  refine ⟨a • e ℤ n,Subtype.ext ?_⟩
  rw [fraction_val,h,Int.cast_ofNat]

/-- The consecutive relations evaluate to zero. -/
theorem fraction_comp : fraction.comp (b ℤ) = 0 := by
  apply (Finsupp.lift (away 2) ℤ ℕ).symm.injective
  funext n
  change fraction (b ℤ (e ℤ n)) = 0
  rw [relation,map_sub,map_smul,fraction_e,fraction_e,zsmul_eq_mul,Int.cast_ofNat,
    pow_succ',← mul_assoc,two_unit,one_mul,sub_self]

end SHIGURE.Dyadic
