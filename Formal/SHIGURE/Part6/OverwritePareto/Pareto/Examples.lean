import Formal.SHIGURE.Part6.OverwritePareto.Pareto.Algorithm

/-! # Two scopes with different output types

## Implementation notes

For Theorem 21.34 the cheap scope needs the unknown bit itself. The
other scope costs two units but accepts a fixed answer. Reading the
bit costs three. Both tradeoffs are Pareto minimal. Changing the weight
on the scope switches the designated minimum. A second table checks
the failure certificate when no listed observation distinguishes the
required outputs.
-/

namespace SHIGURE.Overwrite.Pareto.Examples

open Query Query.Decision
open scoped NNRat

/-- The sole available observation reads the bit. -/
def read (_ : Unit) : Bool → Bool := id

/-- The type of a successful answer can vary with the scope. -/
def Answer : Bool → Type
  | false => Bool
  | true => Unit

/-- One scope requires the bit and the other accepts its unique answer. -/
def target : ∀ s, Bool → Answer s → Prop
  | false => Eq
  | true => fun _ _ => True

/-- The bit scope rejects a flipped answer. The other scope accepts
its unique answer on both inputs. -/
theorem target_pair :
    target false true true ∧ ¬ target false true false ∧
      target true false () ∧ target true true () :=
  ⟨rfl, fun h => Bool.noConfusion h, trivial, trivial⟩

/-- A history decoder for the bit, or a constant decoder when no reading is needed. -/
def test : Solver (fun _ : Unit => Bool) Answer
  | false, [] => none
  | false, j :: js => some fun h => some (decide (record read true (j :: js) = h))
  | true, _ => some fun _ => some ()

/-- The bit cannot be recovered from an empty schedule. -/
theorem no_empty :
    ¬ Selects (observe read (([] : List Unit).toFinset : Set Unit)) (target false) := by
  rw [selects_iff_common]
  intro h
  obtain ⟨z, hz⟩ := h false
  have a : false = z := hz false rfl
  have b : true = z := hz true (observe_eq_iff.mpr (by simp))
  exact Bool.false_ne_true (a.trans b.symm)

/-- The changing decoder and answer type satisfy the algorithm's full contract. -/
theorem solves_test : Solves read target test where
  none_iff s js := by
    cases s with
    | false =>
      cases js with
      | nil => exact iff_of_true rfl no_empty
      | cons j js =>
        have hs : Selects (observe read ((j :: js).toFinset : Set Unit)) (target false) :=
          ⟨fun b => b.val ⟨j, List.mem_toFinset.mpr List.mem_cons_self⟩, fun _ => rfl⟩
        exact iff_of_false (by simp [test]) (not_not.mpr hs)
    | true =>
      have hs : Selects (observe read (js.toFinset : Set Unit)) (target true) :=
        ⟨fun _ => (), fun _ => trivial⟩
      exact iff_of_false (by simp [test]) (not_not.mpr hs)
  sound s js d e x := by
    cases s with
    | false =>
      cases js with
      | nil => cases e
      | cons j js =>
        cases e
        refine ⟨x, ?_, rfl⟩
        cases x <;> simp [record_eq_iff, read]
    | true =>
      cases e
      exact ⟨(), rfl, trivial⟩

/-- A solver returning no decoder for any schedule would fail the contract. -/
theorem not_solves :
    ¬ Solves read target (fun _ _ => none) := by
  intro h
  apply (h.none_iff true []).mp rfl
  exact ⟨fun _ => (), fun _ => trivial⟩

/-- The scope accepting a fixed answer costs two units. -/
def scopeCost (s : Bool) : ℚ≥0 := if s then 2 else 0

/-- Read the prices of the actual solver result, including its preferred plan. -/
def tradeoff (α β : ℚ≥0) : List Price × Option Price :=
  match solve test scopeCost (fun _ => 3) [false, true] [()] α β with
  | .inl _ => ([], none)
  | .inr (ps, p) => (prices scopeCost (fun _ => 3) ps, some (p.price scopeCost (fun _ => 3)))

/-- Theorem 21.34. The same two Pareto plans yield opposite choices for
two specified pairs of positive weights. -/
theorem switch :
    tradeoff 1 1 = ([(0, 3), (2, 0)], some (2, 0)) ∧
      tradeoff 2 1 = ([(0, 3), (2, 0)], some (0, 3)) := by
  decide +kernel

/-- Theorem 21.34. The two-unit scope could waste the cost of reading
the bit, but that feasible price is absent from the reduced family.
No scope can supply zero costs simultaneously. -/
theorem price_pair :
    (2, 0) ∈ reduced read target scopeCost (fun _ => 3) ∧
      (2, 3) ∉ reduced read target scopeCost (fun _ => 3) ∧
      (2, 3) ∈ attainable read target scopeCost (fun _ => 3) ∧
      (0, 0) ∉ attainable read target scopeCost (fun _ => 3) := by
  have rows : ∀ s : Bool, s ∈ [false, true] := by decide
  have cols : ∀ j : Unit, j ∈ [()] := by decide
  have testPrice (x : Price) :
      x ∈ reduced read target scopeCost (fun _ => 3) ↔
        x ∈ prices scopeCost (fun _ => 3) (minima test (fun _ => 3) [false, true] [()]) :=
    (solves_test.minima_iff rows cols scopeCost (fun _ => 3) x).symm.trans mem_prices.symm
  have low := (solves_test.frontier_prices rows cols scopeCost (fun _ => 3) (2, 0)).mp
    (by decide +kernel)
  refine ⟨(testPrice _).mpr (by decide +kernel), mt (testPrice _).mp (by decide +kernel), ?_, ?_⟩
  · refine ⟨true, {()}, ⟨fun _ => (), fun _ => trivial⟩, ?_⟩
    decide +kernel
  · intro h
    have e := low.2 h ⟨by decide +kernel, le_rfl⟩
    exact (by decide +kernel : ¬ (2 : ℚ≥0) ≤ 0) e.1

/-- A realized minimum and a realized nonminimum on the same table.
The second price wastes a query on a scope with a constant reply. -/
theorem minimal_pair :
    Minimal (· ∈ attainable read target scopeCost (fun _ => 3)) (2, 0) ∧
      (2, 3) ∈ attainable read target scopeCost (fun _ => 3) ∧
      ¬ Minimal (· ∈ attainable read target scopeCost (fun _ => 3)) (2, 3) := by
  have rows : ∀ s : Bool, s ∈ [false, true] := by decide
  have cols : ∀ j : Unit, j ∈ [()] := by decide
  exact ⟨(solves_test.frontier_prices rows cols scopeCost (fun _ => 3) (2, 0)).mp
    (by decide +kernel), price_pair.2.2.1,
    fun h => price_pair.2.1 ((minimal_iff_reduced _ _ _ _ _).mp h).1⟩

/-- Check the filter on the original prices, before minimizing within
the scope. The dominated price is removed and both tradeoffs survive. -/
theorem filter_dominated :
    frontier id [(2, 3), (0, 3), (2, 0)] = [(0, 3), (2, 0)] := by
  decide +kernel

/-- An input table on which every available question is constant. -/
def hidden (_ : Unit) (_ : Bool) : Bool := false

/-- No scope or schedule can recover a required bit from constant observations. -/
theorem hidden_solves : Solves hidden (fun _ : Unit => @Eq Bool) (fun _ _ => none) where
  none_iff _ _ := by
    refine iff_of_true rfl ?_
    rw [selects_iff_common]
    intro h
    obtain ⟨_, hz⟩ := h false
    exact Bool.false_ne_true ((hz false rfl).trans (hz true rfl).symm)
  sound _ _ _ e := by cases e

/-- §21.14. The failure branch lists the scope with its entire question table. -/
theorem impossible_result :
    solve (A := fun _ : Unit => Bool) (Z := fun _ : Unit => Bool)
      (fun _ _ => none) (fun _ => 0) (fun _ => 0) [()] [()] 1 1 = .inl [((), [()])] := by
  rfl

end SHIGURE.Overwrite.Pareto.Examples
