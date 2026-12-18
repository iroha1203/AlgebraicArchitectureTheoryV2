import Formal.SHIGURE.Part4.FragmentsGlobalization.DyadicStage

/-! # Injective transitions through the two-generator stages -/

noncomputable section
namespace SHIGURE.Dyadic
universe u v w t r z
open Alternating
namespace Extension
variable (a : ℕ → ℤ)

/-- Passing to the next stage preserves the constant generator. -/
def transition (n : ℕ) : ℤ × ℤ →ₗ[ℤ] ℤ × ℤ where
  toFun p := (p.1 + p.2 * a n, p.2 * 2)
  map_add' x y := by simp [add_mul,add_add_add_comm]
  map_smul' r x := by simp [mul_add,mul_assoc]

/-- The relation in the quotient identifies the two adjacent presentations. -/
theorem compatible (n : ℕ) (p : ℤ × ℤ) :
    stage a (n+1) (transition a n p) = stage a n p := by
  change includeInt a (p.1 + p.2 * a n) + sectionMap a ((p.2 * 2) • e ℤ (n+1)) =
    includeInt a p.1 + sectionMap a (p.2 • e ℤ n)
  have h := sub_eq_iff_eq_add.mp (step a n)
  rw [map_add,show p.2 * a n = p.2 • a n from rfl,map_smul,mul_smul,map_smul,map_smul,
    map_smul,h,smul_add,add_assoc]

/-- Every finite transition is injective. -/
theorem transition_mono (n : ℕ) : Function.Injective (transition a n) :=
  fun x y h => stage_mono a n
    ((compatible a n x).symm.trans ((congrArg (stage a (n+1)) h).trans (compatible a n y)))

end Extension

end SHIGURE.Dyadic
