import Formal.SHIGURE.Part6.IntegerAffineRepair.Plans.Decoders
import Formal.SHIGURE.Part6.IntegerAffineRepair.Obstruction.Components

/-! # Computed decision tests in the coordinates of the obstruction

## Implementation notes

Theorem 21.25. Every invisible direction is tested against the actual
pivot rows and the trailing rows of the fixed integral matrix. The
solver can accept an observation even when these tests fail if the
entire translate is insoluble. The first disjunct keeps this case.
-/

namespace SHIGURE.Correction.Effective.Data

open Matrix Smith Query Query.Decision Query.Enumeration
universe j
variable {n p q k : ℕ} {J : Type j} [LinearOrder J] (P : Data ℤ n p q k) (O : Rows ℤ J n)

local notation "Q" => (fun j (v : P.F) => O.ask j (Subtype.val v))
local notation "δ" => (fun v : P.F => P.E.Decision (Subtype.val v))
local notation "ν" => (fun v : P.F => P.E.Valid (Subtype.val v))

open IntegerAffineRepair.Obstruction

/-- On arbitrary selected questions, the computed kernel scan tests
precisely the pivot divisibilities and the free zero rows. -/
theorem decisionFailure_iff_rows (S : Finset J) :
    P.decisionFailure integerStrategy O S = none ↔
      (∀ i : Fin (IntegerAffineRepair.Obstruction.rank P.D), ∀ u ∈ P.N,
        O.observe S u = 0 → (integerForm P.D).diag.entries i ∣
          ((U P.D * P.B) *ᵥ u) (pivot P.D i)) ∧
      ∀ i : Fin q, IntegerAffineRepair.Obstruction.rank P.D ≤ i.val →
        ∀ u ∈ P.N, O.observe S u = 0 → ((U P.D * P.B) *ᵥ u) i = 0 :=
  (P.decisionFailure_iff_observe O S).trans (hidden_iff P.D P.B P.N (O.observe S))

/-- Refusal requires an actual anchor as well as a failed column test. -/
theorem integerDecision_reject_iff (js : List J) :
    P.integerDecision O js = none ↔ (∃ a, P.anchor integerStrategy = some a) ∧
      ∃ u, P.decisionFailure integerStrategy O js.toFinset = some u := by
  rw [P.integerDecision_eq]
  exact fromScan_none_iff (P.anchor integerStrategy) false (P.decisionFailure integerStrategy O)
    (fun S h => (P.output integerStrategy O S (replies O.liftAnswer h)).isSome) js

/-- On a soluble family the computed decision decoder is present
exactly when the Smith obstruction vanishes on every invisible change. -/
theorem integerDecision_iff_obstruction (js : List J) :
    (P.integerDecision O js).isSome ↔
      (¬ ∃ v ∈ P.F, P.E.Solvable v) ∨
        ∀ u ∈ P.N, O.observe js.toFinset u = 0 →
          IntegerAffineRepair.Obstruction.omega P.D (P.B *ᵥ u) = 0 := by
  rw [Option.isSome_iff_ne_none, ne_eq, P.integerDecision_reject_iff,
    ← P.anchor_none_iff integerStrategy]
  cases P.anchor integerStrategy with
  | none => simp
  | some a =>
    have eh : P.decisionFailure integerStrategy O js.toFinset = none ↔
        ∀ u ∈ P.N, O.observe js.toFinset u = 0 →
          IntegerAffineRepair.Obstruction.omega P.D (P.B *ᵥ u) = 0 := by
      rw [P.decisionFailure_iff_observe]
      refine (map_le_range_iff_forall P.D P.B
        (P.N ⊓ LinearMap.ker (O.observe js.toFinset).toIntLinearMap)).trans ?_
      simp only [omega_eq_zero_iff,
        Submodule.mem_inf, LinearMap.mem_ker, AddMonoidHom.coe_toIntLinearMap, and_imp]
    rw [← eh]
    cases P.decisionFailure integerStrategy O js.toFinset <;> simp

end SHIGURE.Correction.Effective.Data
