import Formal.SHIGURE.Part7.ChangePathsCosts.AdmissiblePathsCosts
import Formal.SHIGURE.Part7.ChangePathsCosts.TreeCostUnits
import Formal.SHIGURE.Part7.ChangePathsCosts.TreeOptimality

/-! # Comparing finite optimization with the costs of Appendix E

## Implementation notes

The tree solver compares exact rational entries. Its output is compatible
both with counting integral units in `ENat` and with extended real costs
as in E.1. Additivity carries the local charges to totals. Monotonicity
and preservation of the top element carry finite minima, including the
empty minimum. Reflection of order makes the same witnesses optimal in
the two conventions, even when some local charges are infinite.
-/

namespace SHIGURE.TreeOptimization

open Finset
open scoped ENat ENNReal NNReal

namespace Value

/-- Read a rational charge as an extended nonnegative real cost of E.1. -/
noncomputable def price : Value →+ ℝ≥0∞ :=
  (NNRat.castHom ℝ≥0).toAddMonoidHom.withTopMap

/-- Simplification reads a forbidden charge as the infinite cost. -/
@[simp] theorem price_top : price ⊤ = ⊤ := rfl

/-- Simplification reads finite charges by the canonical nonnegative rational cast. -/
@[simp] theorem price_coe (q : ℚ≥0) : price q = ((q : ℝ≥0) : ℝ≥0∞) := rfl

/-- Ordering charges as real costs also reflects their rational ordering. -/
theorem price_le {x y : Value} : price x ≤ price y ↔ x ≤ y := by
  apply WithTop.map_le_iff (fun q : ℚ≥0 => (q : ℝ≥0))
  intro a b
  exact NNRat.cast_le

/-- The solver's cost type identifies with its precise range of E.1 costs. -/
noncomputable def priceOrderIso : Value ≃o Set.range price where
  toEquiv := Equiv.ofInjective price fun _ _ e =>
    le_antisymm (price_le.mp e.le) (price_le.mp e.ge)
  map_rel_iff' := price_le

/-- The comparison with the range agrees with the additive map on every charge. -/
theorem priceOrderIso_apply (x : Value) : (priceOrderIso x).val = price x := rfl

/-- Directly comparing prices in the nonnegative part of `EReal` gives the same tests. -/
theorem ereal_le {x y : Value} :
    AdmissiblePathsCosts.costOrderIso (price x) ≤ AdmissiblePathsCosts.costOrderIso (price y) ↔
      x ≤ y := by
  rw [OrderIso.le_iff_le, price_le]

end Value

universe u v w
variable {T : Type u} {Y : T → Type v} {Z : T → Type w}
  [DecidableEq T] [Fintype T] {P : Layout T} (A : Problem P Y Z)
  [∀ t, Fintype (Y t)] [∀ t, DecidableEq (Z t)] [∀ t, Fintype (Z t)]

namespace Problem

/-- Minimizing the number of common units and then decoding gives the computed optimum. -/
theorem decode_minimum (ho : P.Ordered) (σ : Z P.root) :
    Value.decode A.denominator ((univ.filter (A.Linked σ)).inf
      (fun x => ∑ t, Value.count A.denominator (A.fee t (x t)))) = (A.solve σ).1 := by
  rw [Finset.comp_inf_eq_inf_comp_of_is_total _
    (fun _ _ h => (Value.decode_le A.denominator_pos).mpr h)
    (Value.decode_top A.denominator), (A.solve_spec ho σ).1]
  exact Finset.inf_congr rfl (fun x _ => A.decode_total x)

/-- Counting units also preserves the entire set of minimizers, discarding all infinite rows. -/
theorem mem_solve_count (ho : P.Ordered) (σ : Z P.root) (x : ∀ t, Y t) :
    x ∈ (A.solve σ).2 ↔ A.Linked σ x ∧
      (∑ t, Value.count A.denominator (A.fee t (x t))) ≠ ⊤ ∧
      (∑ t, Value.count A.denominator (A.fee t (x t))) =
        (univ.filter (A.Linked σ)).inf
          (fun y => ∑ t, Value.count A.denominator (A.fee t (y t))) := by
  have inj : Function.Injective (Value.decode A.denominator) := fun _ _ e =>
    le_antisymm ((Value.decode_le A.denominator_pos).mp e.le)
      ((Value.decode_le A.denominator_pos).mp e.ge)
  rw [(A.solve_spec ho σ).2.1 x, ← A.decode_total x, ← A.decode_minimum ho σ,
    ← Value.decode_top A.denominator, ne_eq, ne_eq, inj.eq_iff, inj.eq_iff]

/-- The computed optimum equals the minimum of the real totals, including no feasible row. -/
theorem price_minimum (ho : P.Ordered) (σ : Z P.root) :
    Value.price (A.solve σ).1 = (univ.filter (A.Linked σ)).inf
      (fun x => ∑ t, Value.price (A.fee t (x t))) := by
  rw [(A.solve_spec ho σ).1, Finset.comp_inf_eq_inf_comp_of_is_total Value.price
    (fun _ _ h => Value.price_le.mpr h) Value.price_top]
  refine Finset.inf_congr rfl fun x _ => ?_
  exact map_sum Value.price (fun t => A.fee t (x t)) univ

/-- The materialized witnesses are exactly the linked rows with finite, minimal real cost. -/
theorem mem_solve_price (ho : P.Ordered) (σ : Z P.root) (x : ∀ t, Y t) :
    x ∈ (A.solve σ).2 ↔ A.Linked σ x ∧
      (∑ t, Value.price (A.fee t (x t))) ≠ ⊤ ∧
      (∑ t, Value.price (A.fee t (x t))) = Value.price (A.solve σ).1 := by
  have inj : Function.Injective Value.price := fun _ _ e =>
    le_antisymm (Value.price_le.mp e.le) (Value.price_le.mp e.ge)
  rw [(A.solve_spec ho σ).2.1 x, ← map_sum, ← Value.price_top, ne_eq, ne_eq,
    inj.eq_iff, inj.eq_iff]
  rfl

end Problem
end SHIGURE.TreeOptimization
