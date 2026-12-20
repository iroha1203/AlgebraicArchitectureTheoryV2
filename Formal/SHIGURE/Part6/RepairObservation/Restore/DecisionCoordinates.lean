import Formal.SHIGURE.Part6.RepairObservation.Restore.DecisionSolver

/-! # Optimal Boolean decisions on the original known fiber

Proposition 21.9(2). A successful search in finite coordinates provides
both a minimum sufficient set and a correct procedure attaining the
adaptive optimum of Theorem 21.6.

## Implementation notes

The input chart covers the whole known fiber and preserves the answer
to each named query. The same history rule therefore has the same cost
on either representation. Comparing all rules in this way also handles
an empty fiber. For the static guarantee, replay the actual schedule
and compare its length with the cardinality after removing repeats.
-/

namespace SHIGURE.Correction
open Query Query.Decision Effective

variable {k X H Y I J : Type*} [Field k] [AddCommGroup X] [Module k X]
  [AddCommGroup H] [Module k H] [AddCommGroup Y] [Module k Y]
  [AddCommGroup I] [Module k I] {n d t l : ℕ}
  (E : Correction k X H Y) (a : X ≃ₗ[k] (Fin n → k))
  (b : H ≃ₗ[k] (Fin d → k)) (c : Y ≃ₗ[k] (Fin t → k))
  (i : I ≃ₗ[k] (Fin l → k)) (L : X →ₗ[k] I) (s : I) (query : J → X →ₗ[k] k)
  [DecidableEq k] [DecidableEq J] (cols : List J) (all : ∀ j, j ∈ cols)

local notation "Q" => (fun j (v : {v // L v = s}) => query j (Subtype.val v))
local notation "P" => ask (inputs (coordinateMatrix a i L) (i s)) (probes (coordinateRows a query))

/-- Proposition 21.9(2). With finite charts and the complete table of
queries, the returned rule is correct on the original fiber and attains
the minimum over all adaptive rules, counting every repeated question. -/
theorem solveDecisionInCoordinates_optimal {js rule}
    (plan : E.solveDecisionInCoordinates a b c i L s query cols all = .inr (js, rule)) :
    Correct Q (fun v => E.Decision v.val) rule ∧
      worstCount Q rule = js.length ∧ worstCount Q rule =
        adaptiveCount Q (fun v => E.Decision v.val) := by
  have mat := (E.solveDecisionInCoordinates_inr_iff a b c i L s query cols all js rule).mp plan
  obtain ⟨ok, budget, optimal⟩ := solveDecision_positive _ _ _ _ _ _ cols all mat
  let f := coordinateInputs a i L s
  let valid := fun v : inputs (coordinateMatrix a i L) (i s) =>
    (E.inCoordinates a b c).Decision v.val
  have replies : ∀ j v, Q j v = P j (f v) :=
    fun j v => (coordinateInputs_probe a i L s query v j).symm
  have decisions : (fun v : {v // L v = s} => E.Decision v.val) = fun v => valid (f v) :=
    funext fun v => funext fun z => propext (E.decision_inCoordinates_iff a b c v.val z).symm
  have cost : worstCount Q rule = worstCount P rule :=
    worst_on_input f replies f.surjective rule (fun js => (js.length : ℕ∞))
  have best : adaptiveCount Q (fun v => valid (f v)) = adaptiveCount P valid :=
    adaptive_on_input f replies f.surjective valid (fun js => (js.length : ℕ∞))
  rw [decisions]
  exact ⟨(correct_on_input_iff f replies f.surjective valid rule).mpr ok,
    cost.trans budget, cost.trans (optimal.trans best.symm)⟩

/-- Proposition 21.9(2). The returned list itself represents a minimum
sufficient set for decision, even if the complete input table contains
repeated labels or the original known fiber is empty. -/
theorem solveDecisionInCoordinates_minimum {js rule}
    (plan : E.solveDecisionInCoordinates a b c i L s query cols all = .inr (js, rule)) :
    js.Nodup ∧ Selects (observe Q (js.toFinset : Set J)) (fun v => E.Decision v.val) ∧
      ∀ t : Finset J, Selects (observe Q (t : Set J)) (fun v => E.Decision v.val) →
        js.length ≤ t.card := by
  obtain ⟨ok, budget, optimal⟩ :=
    E.solveDecisionInCoordinates_optimal a b c i L s query cols all plan
  have sel : Selects (observe Q (js.toFinset : Set J)) (fun v => E.Decision v.val) := by
    apply (selects_iff_common _ _).mpr
    intro x
    obtain ⟨z, run, _, _⟩ := E.solveDecisionInCoordinates_runs a b c i L s query cols all plan x
    exact ⟨z, fun _ agree => ok.valid_of_observe_eq run agree⟩
  have least (t : Finset J)
      (ht : Selects (observe Q (t : Set J)) (fun v => E.Decision v.val)) : js.length ≤ t.card := by
    apply ENat.coe_le_coe.mp
    rw [← budget, optimal]
    exact (adaptiveCount_le_staticCount _ _).trans (minCount_le (s := t) ht)
  have card := Nat.le_antisymm (List.toFinset_card_le js) (least _ sel)
  exact ⟨(Multiset.toFinset_card_eq_card_iff_nodup (m := (js : Multiset J))).mp card, sel, least⟩

end SHIGURE.Correction
