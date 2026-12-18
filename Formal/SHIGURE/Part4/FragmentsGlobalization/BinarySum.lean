import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Convergence in the 2-adic integers in equation (13.6)

## Implementation notes

Work in the complete ring of 2-adic integers so that convergence gives
an integral remainder at each stage. Convergence in the ambient field
alone would still require a separate integrality argument.
-/

noncomputable section
namespace SHIGURE.Binary
universe u v w t r z
open Filter Topology

/-- Each term is bounded by a geometric progression uniformly in the input. -/
theorem converges (a : ℕ → ℤ_[2]) :
    Summable (fun n => (2 : ℤ_[2])^n * a n) := by
  have e : ‖(2 : ℤ_[2])‖ = (2 : ℝ)⁻¹ := by
    simpa using PadicInt.norm_p (p := 2)
  apply Summable.of_norm_bounded (summable_geometric_of_lt_one
    (norm_nonneg (2 : ℤ_[2])) (by rw [e]; norm_num))
  intro i
  rw [norm_mul,norm_pow]
  exact mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one _)

/-- The weighted sum of any integer sequence. -/
def total : (ℕ → ℤ) →+ ℤ_[2] where
  toFun a := ∑' n, (2 : ℤ_[2])^n * a n
  map_zero' := by simp
  map_add' a b := by
    simp only [Pi.add_apply,Int.cast_add,mul_add]
    exact (converges (fun i => a i)).tsum_add (converges (fun i => b i))

/-- The actual infinite series, with integer rather than binary coefficients. -/
theorem hasSum (a : ℕ → ℤ) :
    HasSum (fun n => (2 : ℤ_[2])^n * a n) (total a) :=
  (converges (fun i => a i)).hasSum

end SHIGURE.Binary
