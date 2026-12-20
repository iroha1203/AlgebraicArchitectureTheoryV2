import Formal.SHIGURE.Part6.ObservationSufficiency.Decision.Count

/-! # Transport of procedures along comparisons preserving replies

Section 21.9. A target input supplies a source input with the same known
data. Each requested answer can be read back from its corresponding
query. The output conversion is fixed before the unknown input is known.

## Implementation notes

The query translation need not be injective. A history of the target rule
is replayed from its oldest entry. At each step the source rule identifies
which question was asked, including when several questions have the same
translation. This also retains the exact cost of repeated questions.
The rule has no access to the input comparison, which occurs only in
the correctness proof.
-/

namespace SHIGURE.Query.Decision

variable {U U' J J' : Type*} {A : J → Type*} {A' : J' → Type*} {Z Z' : Type*}
  {q : ∀ j, U → A j} {q' : ∀ j, U' → A' j}
  {valid : U → Z → Prop} {valid' : U' → Z' → Prop} [DecidableEq J']

variable (i : J → J') (decode : ∀ j, A' (i j) → A j)

/-- Reconstruct the source history using just the target replies.
An entry incompatible with the next instruction is discarded. -/
def replay (r : Rule A Z) : History A' → History A
  | [] => []
  | ⟨j', a⟩ :: h' =>
    let h := replay r h'
    match r h with
    | some (.inl j) => if e : i j = j' then ⟨j, decode j (e.symm ▸ a)⟩ :: h else h
    | _ => h

/-- Before any queries the simulated history is empty. -/
theorem replay_nil (r : Rule A Z) : replay i decode r [] = [] := rfl

/-- A genuine next instruction reconstructs the exact original tag. -/
theorem replay_ask {r : Rule A Z} {h : History A'} {j : J}
    (e : r (replay i decode r h) = some (.inl j)) (a : A' (i j)) :
    replay i decode r (⟨i j, a⟩ :: h) = ⟨j, decode j a⟩ :: replay i decode r h := by
  simp [replay, e]

/-- Translate each instruction, keeping the same order of requests. -/
def translateRule (out : Z → Z') (r : Rule A Z) : Rule A' Z' :=
  fun h => (r (replay i decode r h)).map (Sum.map i out)

/-- Access the translated instruction on a recorded history. -/
theorem translateRule_apply (out : Z → Z') (r : Rule A Z) (h : History A') :
    translateRule i decode out r h = (r (replay i decode r h)).map (Sum.map i out) := rfl

variable (out : Z → Z') {r : Rule A Z}

/-- A terminating run at corresponding inputs translates step by step.
In particular the list contains a separate entry for each repeated question. -/
theorem Runs.translate {x : U} {x' : U'} (answers : ∀ j, decode j (q' (i j) x') = q j x)
    {h : History A} {js : List J} {z : Z} (run : Runs q r x h js z)
    {h' : History A'} (start : Decision.replay i decode r h' = h) :
    Runs q' (translateRule i decode out r) x' h' (js.map i) (out z) := by
  induction run generalizing h' with
  | stop halt =>
    apply Runs.stop
    rw [translateRule_apply, start, halt]
    rfl
  | @ask h j js z step _ ih =>
    apply Runs.ask
    · rw [translateRule_apply, start, step]
      rfl
    · apply ih
      rw [replay_ask _ _ (start.symm ▸ step : r (Decision.replay i decode r h') = some (.inl j)),
        answers, start]

section Translation

variable (u : U' → U) (t : J → J') (reply : ∀ j, A' (t j) → A j) (emit : Z → Z')
  (answers : ∀ j x', reply j (q' (t j) x') = q j (u x'))
  (outputs : ∀ x' z, valid (u x') z → valid' x' (emit z))

include answers outputs in
/-- If the comparison preserves the replies and the specified output,
every correct procedure translates to one with the same per-input length. -/
theorem translate_rule_correct (hc : Correct q valid r) :
    Correct q' valid' (translateRule t reply emit r) := by
  intro x'
  obtain ⟨js, z, run, hz⟩ := hc (u x')
  exact ⟨js.map t, emit z, run.translate t reply emit (fun j => answers j x') rfl,
    outputs x' z hz⟩

include answers outputs in
/-- One direction of comparison bounds the optimal number of queries.
The input map may restrict the domain, so only an inequality is asserted. -/
theorem adaptiveCount_le_of_translation :
    adaptiveCount q' valid' ≤ adaptiveCount q valid := by
  apply le_adaptiveCount
  intro r hc
  apply adaptiveCount_le_of_runs (translateRule t reply emit r)
  intro x'
  obtain ⟨js, z, run, hz⟩ := hc (u x')
  refine ⟨js.map t, emit z, run.translate t reply emit (fun j => answers j x') rfl,
    outputs x' z hz, ?_⟩
  rw [List.length_map]
  exact run.length_le_worstCount

include answers outputs in
/-- Section 21.9, final paragraph. Two independent comparisons suffice,
even if the inverse correspondence is given only up to isomorphism. -/
theorem adaptiveCount_eq_of_translations [DecidableEq J]
    (v : U → U') (s : J' → J) (back : ∀ j', A (s j') → A' j') (result : Z' → Z)
    (obs : ∀ j' x, back j' (q (s j') x) = q' j' (v x))
    (res : ∀ x z', valid' (v x) z' → valid x (result z')) :
    adaptiveCount q valid = adaptiveCount q' valid' :=
  le_antisymm (adaptiveCount_le_of_translation v s back result obs res)
    (adaptiveCount_le_of_translation u t reply emit answers outputs)

end Translation

end SHIGURE.Query.Decision
