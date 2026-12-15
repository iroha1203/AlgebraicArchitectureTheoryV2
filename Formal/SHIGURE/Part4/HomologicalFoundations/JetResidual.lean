import Formal.SHIGURE.Part4.HomologicalFoundations.JetRing
import Mathlib.Tactic.LinearCombination

/-!
# Residuals of all ambient lifts in Example 12.3

Implementation notes. Multiplication by the highest surviving power
extracts the constant coefficient of the remaining factor. This computes
the entire fiber over ε and its two residuals over any base ring.
-/

noncomputable section
namespace SHIGURE.Jet
open Polynomial
universe u
variable (k : Type u) [CommRing k]

/-- The kernel consists of the multiples of ε² by scalars in k. -/
theorem reduce_zero_iff (x : RingAt k 3) :
    reduce k x = 0 ↔ ∃ c : k, x = algebraMap k (RingAt k 3) c * eps k 3 ^ 2 := by
  constructor
  · induction x using AdjoinRoot.induction_on with
    | ih p =>
      rw [reduce_mk, AdjoinRoot.mk_eq_zero]
      rintro ⟨q, rfl⟩
      refine ⟨q.coeff 0, ?_⟩
      rw [map_mul, map_pow, AdjoinRoot.mk_X]
      exact top_mul k 2 q
  · rintro ⟨c, rfl⟩
    rw [map_mul, map_pow, reduce_eps, eps_pow, mul_zero]

/-- All lifts of ε form a single affine line in the ring modulo ε³. -/
theorem lift_iff (y : RingAt k 3) :
    reduce k y = eps k 2 ↔ ∃ c : k, y = eps k 3 + algebraMap k (RingAt k 3) c * eps k 3 ^ 2 := by
  rw [← reduce_eps, ← sub_eq_zero, ← map_sub, reduce_zero_iff]
  exact exists_congr fun c => by rw [sub_eq_iff_eq_add, add_comm]

/-- The square residual is independent of the chosen lift. -/
theorem lift_square {y : RingAt k 3} (hy : reduce k y = eps k 2) :
    y ^ 2 = eps k 3 ^ 2 := by
  obtain ⟨c, rfl⟩ := (lift_iff k y).mp hy
  linear_combination (2 * algebraMap k (RingAt k 3) c +
    (algebraMap k (RingAt k 3) c)^2 * eps k 3) * eps_pow k 3

/-- All the same lifts kill the cubic relation. -/
theorem lift_cube {y : RingAt k 3} (hy : reduce k y = eps k 2) : y ^ 3 = 0 := by
  rw [pow_succ y 2, lift_square k hy]
  obtain ⟨c, rfl⟩ := (lift_iff k y).mp hy
  linear_combination (1 + algebraMap k (RingAt k 3) c * eps k 3) * eps_pow k 3

/-- The square surviving in the third-order ring detects precisely nontriviality. -/
theorem eps_square_ne [Nontrivial k] : eps k 3 ^ 2 ≠ 0 := by
  intro he
  apply one_ne_zero (α := k)
  apply top_injective k 2
  simp [he]

/-- Example 12.3 uses a square-zero extension. -/
theorem reduce_square : RingHom.ker (reduce k) ^ 2 = ⊥ := by
  rw [sq, eq_bot_iff, Ideal.mul_le]
  intro x hx y hy
  obtain ⟨a, rfl⟩ := (reduce_zero_iff k x).mp hx
  obtain ⟨b, rfl⟩ := (reduce_zero_iff k y).mp hy
  rw [Ideal.mem_bot]
  linear_combination (algebraMap k (RingAt k 3) a *
    algebraMap k (RingAt k 3) b * eps k 3) * eps_pow k 3

end SHIGURE.Jet
