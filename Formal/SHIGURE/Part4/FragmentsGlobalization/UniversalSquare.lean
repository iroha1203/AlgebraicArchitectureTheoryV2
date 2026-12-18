import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalLinear

/-! # Descent of each equation coefficient modulo the square -/

noncomputable section
namespace SHIGURE.Universal
universe u v w t r z
open MvPolynomial

/-- On the ideal the linear part is linear over the quotient. -/
theorem linear_smul (i : ℕ) (p z : P) (hz : z ∈ I) :
    linear i (p * z) = Ideal.Quotient.mk I p * linear i z := by
  rw [← span] at hz
  induction hz using Submodule.span_induction generalizing p with
  | mem z hz =>
    obtain ⟨j,rfl⟩ := hz
    have h := linear_mul i j 1
    rw [one_mul,map_one] at h
    rw [linear_mul,h]
    split <;> simp
  | zero => simp
  | add x y hx hy h k => rw [mul_add,map_add,map_add,h,k,mul_add]
  | smul q x hx h =>
    change linear i (p * (q * x)) = _ * linear i (q * x)
    rw [← mul_assoc,h,h,map_mul,mul_assoc]

/-- Every product in the square has vanishing linear part. -/
theorem linear_zero (i : ℕ) {z : P} (hz : z ∈ I ^ 2) : linear i z = 0 := by
  rw [pow_two] at hz
  refine Submodule.smul_induction_on (I := I) (N := I) (p := fun z => linear i z = 0) hz ?_ ?_
  · intro p hp q hq
    change linear i (p * q) = 0
    rw [linear_smul i p q hq,Ideal.Quotient.eq_zero_iff_mem.mpr hp,zero_mul]
  · intro x y hx hy
    rw [map_add,hx,hy,add_zero]

end SHIGURE.Universal
