import Formal.SHIGURE.Part7.ChangePathsCosts.TreeOptimization
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.ENat.Basic

/-! # Exact cost units for the finite optimization in Theorem E.6

## Implementation notes

The local data in Appendix E are nonnegative rationals. The algorithm
uses `WithTop ℚ≥0` so it can add and compare costs directly and return
infinity for an empty minimum. A finite input also admits a common cost
unit. Its denominator is computed from the local tables, before any
global assignment is considered. Counting units in `ENat` then retains
both infinity and every tie. We identify this ordered type with its
image among the rational costs, with no rounding of admissible entries.

No division or search is needed in the ordering proofs at infinity.
The empty table has denominator one, even when an entire bag has no rows.
-/

namespace SHIGURE.TreeOptimization

open Finset
open scoped ENat

namespace Value

/-- The denominator of a local charge. A forbidden row places no restriction on the unit. -/
def denominator (v : Value) : ℕ := WithTop.recTopCoe 1 NNRat.den v

/-- Number of units in a local charge, to be used when its denominator divides `d`. -/
def count (d : ℕ) (v : Value) : ℕ∞ :=
  WithTop.map (fun q : ℚ≥0 => q.num * (d / q.den)) v

/-- A finite count `n` is worth `n / d` in the original currency. -/
def unitValue (d : ℕ) : ℕ →+ ℚ≥0 where
  toFun n := (n : ℚ≥0) / d
  map_zero' := by rw [Nat.cast_zero, zero_div]
  map_add' m n := by rw [Nat.cast_add, add_div]

/-- The additive reading of a count preserves infinity as well as the empty sum. -/
def decode (d : ℕ) : ℕ∞ →+ Value := (unitValue d).ENatMap

/-- Simplification sends an impossible count to the infinite cost. -/
@[simp] theorem decode_top (d : ℕ) : decode d ⊤ = ⊤ := rfl

/-- Simplification evaluates a finite count as a rational cost. -/
@[simp] theorem decode_coe (d n : ℕ) :
    decode d n = ((n : ℚ≥0) / d : ℚ≥0) := rfl

/-- Positive units preserve and reflect order, including ties at infinity. -/
theorem decode_le {d : ℕ} (hd : 0 < d) {x y : ℕ∞} :
    decode d x ≤ decode d y ↔ x ≤ y := by
  have hp : (0 : ℚ≥0) < d := Nat.cast_pos.mpr hd
  apply WithTop.map_le_iff (unitValue d)
  intro a b
  exact (div_le_div_iff_of_pos_right hp).trans Nat.cast_le

/-- Exact order comparison with the subset of costs expressible in the chosen unit. -/
noncomputable def countOrderIso (d : ℕ) (hd : 0 < d) :
    ℕ∞ ≃o Set.range (decode d) where
  toEquiv := Equiv.ofInjective (decode d) (fun _ _ e =>
    le_antisymm ((decode_le hd).mp e.le) ((decode_le hd).mp e.ge))
  map_rel_iff' := decode_le hd

/-- Reading a table via the order comparison gives the additive decoder itself. -/
theorem countOrderIso_apply (d : ℕ) (hd : 0 < d) (x : ℕ∞) :
    (countOrderIso d hd x).val = decode d x := rfl

/-- Counting is exact for every charge with denominator dividing the common denominator. -/
theorem decode_count {d : ℕ} (hd : 0 < d) (v : Value) (h : denominator v ∣ d) :
    decode d (count d v) = v := by
  induction v using WithTop.recTopCoe with
  | top => rfl
  | coe q =>
    change q.den ∣ d at h
    change (((↑(q.num * (d / q.den)) : ℚ≥0) / d : ℚ≥0) : Value) = ↑q
    apply WithTop.coe_eq_coe.mpr
    rw [div_eq_iff (Nat.cast_ne_zero.mpr hd.ne'), Nat.cast_mul]
    calc
      _ = q * (q.den : ℚ≥0) * ↑(d / q.den) := by rw [NNRat.mul_den_eq_num]
      _ = q * d := by rw [mul_assoc, ← Nat.cast_mul, Nat.mul_div_cancel' h]

end Value

universe u v w
variable {T : Type u} {Y : T → Type v} {Z : T → Type w}
  {P : Layout T} (A : Problem P Y Z)

namespace Problem

variable [Fintype T] [∀ t, Fintype (Y t)]

/-- Common denominator of all local charges, computed without materializing global rows. -/
def denominator : ℕ := ∏ i : Σ t, Y t, (A.fee i.1 i.2).denominator

/-- Even in the presence of impossible rows the selected cost unit is positive. -/
theorem denominator_pos : 0 < A.denominator := by
  apply Finset.prod_pos
  intro i _
  generalize A.fee i.1 i.2 = v
  induction v using WithTop.recTopCoe with
  | top => exact Nat.zero_lt_one
  | coe q => exact q.den_pos

/-- Decode any bag entry using the single unit determined by the full list of local fees. -/
theorem decode_row (t : T) (y : Y t) :
    Value.decode A.denominator (Value.count A.denominator (A.fee t y)) = A.fee t y :=
  Value.decode_count A.denominator_pos _ (Finset.dvd_prod_of_mem
    (fun i : Σ t, Y t => (A.fee i.1 i.2).denominator) (mem_univ ⟨t, y⟩))

/-- Counting local charges first recovers the exact total of each assignment. -/
theorem decode_total (x : ∀ t, Y t) :
    Value.decode A.denominator (∑ t, Value.count A.denominator (A.fee t (x t))) =
      A.total x := by
  rw [map_sum, A.total_eq_sum]
  exact Finset.sum_congr rfl fun t _ => A.decode_row t (x t)

end Problem
end SHIGURE.TreeOptimization
