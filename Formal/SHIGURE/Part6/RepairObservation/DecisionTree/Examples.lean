import Formal.SHIGURE.Part6.RepairObservation.DecisionTree.Algorithm

/-! # Basic cases of finite weighted observation

## Implementation notes

The terminal tests include an instance with all three types empty. The
two candidates of Example 20.6 provide both a separable output and an
unresolvable disagreement, using the same desired output and alphabet.
The last examples compute rational prices from a table with two
informative questions, whose cheaper entry comes second.
-/

namespace SHIGURE.Query.DecisionTree.Examples

open Decision
open scoped NNRat NNReal ENNReal

/-- §21.10. No need for a default reply or output in the empty problem. -/
theorem terminal_empty :
    value (A := fun _ : Empty => Empty) (fun _ => id) (@id Empty)
      (fun _ => 0) ∅ = 0 :=
  value_empty _ _ _

/-- The two candidates with opposite Boolean outputs, as in Example 20.6. -/
def bits : Finset Bool := {false, true}

/-- §21.10. There are two candidates but a constant output costs nothing. -/
theorem terminal_constant (c : Unit → ℝ≥0) :
    Uniform (fun _ => false) bits ∧
      value (fun _ : Unit => id) (fun _ => false) c bits = 0 :=
  ⟨fun _ _ _ _ => rfl, value_uniform _ _ (fun _ _ _ _ => rfl)⟩

/-- Example 20.6. Two opposite outputs give opposite validity conditions. -/
theorem goal_pair :
    goal id bits ⟨false, by decide⟩ false ∧ ¬ goal id bits ⟨true, by decide⟩ false ∧
      ¬ Uniform id bits :=
  ⟨rfl, Ne.symm Bool.false_ne_true, fun h => Bool.false_ne_true (h false (by decide) true (by decide))⟩

/-- §21.10. A constant query cannot meet the separating edge for opposite outputs. -/
theorem cannot_separate :
    ¬ Hits (fun _ : Unit => fun _ : Bool => false) id bits Set.univ := by
  intro h
  obtain ⟨j, _, hj⟩ := h false (by decide) true (by decide) Bool.false_ne_true
  exact hj rfl

/-- §21.10. Even repeated adaptive use of the constant query cannot help. -/
theorem unresolved (c : Unit → ℝ≥0) :
    value (fun _ : Unit => fun _ : Bool => false) id c bits = ∞ := by
  apply adaptive_eq_top_of_no_correct
  refine no_correct_of_indistinguishable (x := ⟨false, by decide⟩)
    (y := ⟨true, by decide⟩) (fun _ => rfl) ?_
  exact fun _ hf ht => Bool.false_ne_true (Eq.trans hf (Eq.symm ht))

/-- §21.10. With the identity query the only separating edge is hit, and
the query produces two nonempty branches. -/
theorem can_separate :
    Hits (fun _ : Unit => id) id bits Set.univ ∧
      (replies (fun _ : Unit => id) bits ()).card = 2 ∧
      fiber (fun _ : Unit => id) bits () false = {false} ∧
      fiber (fun _ : Unit => id) bits () true = {true} := by
  refine ⟨fun _ _ _ _ h => ⟨(), Set.mem_univ _, h⟩, ?_⟩
  decide

/-- §21.10. A negative calculation returns the two conflicting rows themselves. -/
theorem finite_collision :
    solve (fun _ : Unit => fun _ : Bool => false) id (fun _ => 0) [false, true] [()] bits =
      .inl (false, true) := by
  apply solve_inl_iff.mpr
  decide

/-- §21.10. Either question reveals the bit, at different rational prices. -/
def prices (j : Bool) : ℚ≥0 := if j then 1 / 2 else 1

/-- Theorem 21.20. The static scan rejects the first, more expensive choice. -/
theorem finite_static :
    staticPlan (fun _ : Bool => id) id prices [false, true] bits = some [true] := by
  decide +kernel

/-- Theorem 21.20. The adaptive optimizer obtains the exact same half-unit price. -/
theorem finite_adaptive :
    (optimize (fun _ : Bool => id) id prices [false, true] [false, true] bits).1 =
      ((1 / 2 : ℚ≥0) : WithTop ℚ≥0) := by
  decide +kernel

/-- Theorem 21.20. The computed tree reads the cheaper bit and returns its answer. -/
theorem finite_execution :
    let tree := (optimize (fun _ : Bool => id) id prices [false, true] [false, true] bits).2
    tree.compile [] = some (.inl true) ∧
      execute tree.compile (fun _ => false) [] 1 = some false ∧
      execute tree.compile (fun _ => true) [] 1 = some true := by
  decide +kernel

end SHIGURE.Query.DecisionTree.Examples
