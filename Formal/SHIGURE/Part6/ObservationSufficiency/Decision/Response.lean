import Formal.SHIGURE.Part6.ObservationSufficiency.Decision.Count
import Formal.SHIGURE.Part6.ObservationSufficiency.Decision.Weighted

/-! # Testing a rule on the two candidates of Example 20.6

## Implementation notes

Example 20.6 uses a single Boolean-valued query. Keeping the rule fixed while changing
the observation isolates the role of the reply in both execution and
correctness. An additional natural-valued example tests pointwise
termination and charging repeated queries.
-/

namespace SHIGURE.Query.Decision

/-- Example 20.6. Ask the sole question and return the received candidate. -/
def readOnce : Rule (fun _ : Unit => Bool) Bool
  | [] => some (.inl ())
  | a :: _ => some (.inr a.snd)

/-- Example 20.6 with the extra identity query. Every run takes one step,
and stopping earlier is impossible. -/
theorem readOnce_identity (x : Bool) :
    Runs (fun _ => id) readOnce x [] [()] x ∧ ¬ Runs (fun _ => id) readOnce x [] [] x := by
  refine ⟨.ask rfl (.stop rfl), ?_⟩
  intro e
  have h := runs_nil_iff.mp e
  cases h

/-- Example 20.6. The identity query gives a correct procedure using the
same input and output relation as static selection. -/
theorem readOnce_correct :
    Correct (fun _ => id) Eq readOnce ∧ Selects (fun u : Bool => ((), u)) Eq :=
  ⟨fun x => ⟨[()], x, (readOnce_identity x).1, rfl⟩, ⟨fun b => b.val.2, fun _ => rfl⟩⟩

/-- Example 20.6. With only the constant reply the same rule fails on
the second input, in agreement with the static obstruction. -/
theorem readOnce_incorrect :
    ¬ Correct (fun _ _ => false) (@Eq Bool) readOnce ∧ ¬ Selects (fun _ : Bool => ()) Eq := by
  refine ⟨?_, fun h => ?_⟩
  case refine_2 =>
    obtain ⟨g, hg⟩ := h
    exact Bool.false_ne_true ((hg false).trans (hg true).symm)
  intro h
  obtain ⟨js, z, e, rfl⟩ := h true
  cases e with
  | stop h => cases h
  | ask _ e =>
    cases e with
    | stop h => cases h
    | ask h _ => cases h

/-- Test for §21.4. Query once and repeat the same query as many times
as the answer indicates. -/
def repeatReply : Rule (fun _ : Unit => ℕ) ℕ
  | [] => some (.inl ())
  | a :: h => if h.length < a.snd then some (.inl ()) else some (.inr a.snd)

/-- API for the repeated-query example. The latest reply determines how
many more steps are needed. -/
theorem repeatReply_tail (x k : ℕ) (h : History (fun _ : Unit => ℕ)) (hk : h.length + k = x) :
    Runs (fun _ => id) repeatReply x (⟨(), x⟩ :: h) (List.replicate k ()) x := by
  induction k generalizing h with
  | zero =>
    have e : h.length = x := hk
    apply Runs.stop
    simp only [repeatReply, e, lt_self_iff_false, if_false]
  | succ k ih =>
    have lt : h.length < x := hk ▸ Nat.lt_add_of_pos_right (Nat.zero_lt_succ k)
    rw [List.replicate_succ]
    refine Runs.ask (by simp only [repeatReply, if_pos lt]) (ih _ ?_)
    rwa [List.length_cons, Nat.succ_add]

/-- §21.4. This rule genuinely stops on every input, without a common
finite upper bound on the number of calls. -/
theorem unbounded_correct :
    Correct (fun _ => id) Eq repeatReply ∧ worstCount (fun _ => id) repeatReply = ⊤ := by
  have run (x : ℕ) :
      Runs (fun _ => id) repeatReply x [] (() :: List.replicate x ()) x :=
    .ask rfl (repeatReply_tail x x [] (Nat.zero_add _))
  refine ⟨fun x => ⟨_, x, run x, rfl⟩, top_unique ?_⟩
  rw [← ENat.iSup_natCast]
  apply iSup_le
  intro x
  refine le_trans ?_ (run x).length_le_worstCount
  rw [List.length_cons, List.length_replicate, ENat.coe_le_coe]
  exact Nat.le_succ x

open scoped NNReal ENNReal in
/-- §21.10. On input one the same valid run is charged twice, while the
underlying singleton set costs just one copy of the weight. -/
theorem repeated_cost (c : Unit → ℝ≥0) :
    Runs (fun _ => id) repeatReply 1 [] [(), ()] 1 ∧
      runCost c [(), ()] = (c () : ℝ≥0∞) + c () ∧ setCost c {()} = (c () : ℝ≥0∞) := by
  refine ⟨.ask rfl (.ask rfl (.stop rfl)), ?_, ?_⟩
  · rw [runCost_cons, runCost_cons, runCost_nil, add_zero]
  · rw [setCost, Finset.sum_singleton]

end SHIGURE.Query.Decision
