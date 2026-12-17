import Formal.SHIGURE.Part4.DeformationsObstructions.SequenceHomogeneous
import Formal.SHIGURE.Part4.DeformationsObstructions.SequenceUnits

/-! # Reading the homogeneous solutions when two is invertible -/

noncomputable section
namespace SHIGURE.Alternating


variable {R : Type*} [CommRing R] (u : R) (hu : 2 * u = 1)

/-- Recover all entries from the initial value using the chosen inverse of two. -/
def series (a : R) (n : ℕ) : R := u^n * a

include hu in
/-- Successive entries solve the homogeneous recurrence. -/
theorem series_zero (a : R) : diff R (series u a) = 0 := by
  funext n
  rw [diff_apply,series,series,pow_succ',← mul_assoc,← mul_assoc,hu,one_mul,
    sub_self,Pi.zero_apply]

include hu in
/-- No two homogeneous solutions can have the same first entry. -/
theorem recover (g : Group R) : series u (initialMap R g) = g.val := by
  funext n
  change u^n * g.val 0 = g.val n
  rw [power g 0 n,zero_add,← mul_assoc,← mul_pow,mul_comm u,hu,one_pow,one_mul]

/-- The full group, not just a chosen collection of sequences. -/
def atZero (hu : 2 * u = 1) : Group R ≃+ R where
  toFun := initialMap R
  invFun a := ⟨series u a,series_zero u hu a⟩
  left_inv g := Subtype.ext (recover u hu g)
  right_inv a := by change u^0 * a = a; rw [pow_zero,one_mul]
  map_add' := map_add _

/-- Initial coordinate on D(2). -/
def dyadic : Group (away 2) ≃+ away 2 := atZero _ two_unit

/-- The inclusion into D(6) preserves the inverse of two. -/
theorem inverse_six : (2 : away 6) * cut (by decide : (2 : ℤ) ∣ 6) (reciprocal 2) = 1 := by
  simpa using congrArg (cut (by decide : (2 : ℤ) ∣ 6)) two_unit

/-- Initial coordinate on the double overlap. -/
def six : Group (away 6) ≃+ away 6 := atZero _ inverse_six

end SHIGURE.Alternating
