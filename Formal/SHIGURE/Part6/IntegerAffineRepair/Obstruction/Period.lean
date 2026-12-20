import Formal.SHIGURE.Part6.ObservationSufficiency.Factorization
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

/-! # A free obstruction defeating all fixed residue observations

Example 21.26, third case.

## Implementation notes

The product of the positive moduli is a computable positive common
multiple, also for the empty product. The argument covers any additive
reading into those cyclic groups, so first applying a fixed linear
functional cannot evade the two inputs.
-/

namespace SHIGURE.IntegerAffineRepair.Obstruction.Period

universe u
variable {I : Type u} [Fintype I] (d : I → ℕ)

/-- A positive common period for a finite list of positive moduli. -/
def period : ℕ := ∏ i, d i

/-- No zero factor occurs, so the second test input differs from zero. -/
theorem period_pos (hd : ∀ i, 0 < d i) : 0 < period d :=
  Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => (hd i).ne')

/-- Every supplied modulus divides the chosen period. -/
theorem dvd_period (i : I) : d i ∣ period d :=
  Finset.dvd_prod_of_mem d (Finset.mem_univ i)

variable (O : ∀ i, ℤ →+ ZMod (d i))

/-- The two inputs have the same tuple of responses, even for arbitrary
integer multiples before reduction. -/
theorem equal_readings :
    (fun i => O i 0) = (fun i => O i (period d)) := by
  funext i
  have h := (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_period d i)
  calc
    O i 0 = 0 := map_zero _
    _ = (period d : ℤ) • O i 1 := by
      rw [zsmul_eq_mul, Int.cast_natCast, h, zero_mul]
    _ = O i (period d) := by
      rw [← map_zsmul, zsmul_eq_mul, Int.cast_id, mul_one]

/-- Example 21.26. Of these indistinguishable inputs only zero is
feasible for the scalar zero matrix. -/
theorem obstruction_pair (hd : ∀ i, 0 < d i) :
    (fun i => O i 0) = (fun i => O i (period d)) ∧
      (∃ h : ℤ, 0 * h = 0) ∧ ¬ ∃ h : ℤ, 0 * h = period d := by
  refine ⟨equal_readings d O, ⟨0, zero_mul _⟩, ?_⟩
  rintro ⟨h, hh⟩
  rw [zero_mul] at hh
  have hp := period_pos d hd
  omega

/-- No finite fixed family of positive-modulus observations determines
feasibility of `0h = v` for all integer inputs. -/
theorem insufficient (hd : ∀ i, 0 < d i) :
    ¬ Query.Sufficient (fun v => fun i => O i v) (fun v => ∃ h : ℤ, 0 * h = v) := by
  intro h
  obtain ⟨he, hy, hn⟩ := obstruction_pair d O hd
  exact hn ((h he).mp hy)

/-- In particular even taking the input itself modulo every fixed
modulus in the list is insufficient. -/
theorem direct_insufficient (hd : ∀ i, 0 < d i) :
    ¬ Query.Sufficient (fun v : ℤ => fun i => (v : ZMod (d i)))
      (fun v => ∃ h : ℤ, 0 * h = v) :=
  insufficient d (fun i => (Int.castRingHom (ZMod (d i))).toAddMonoidHom) hd

end SHIGURE.IntegerAffineRepair.Obstruction.Period
