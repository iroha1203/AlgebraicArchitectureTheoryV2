import Formal.SHIGURE.Part6.RepairObservation.Linear.Transfer

/-! # Exact execution and optimal procedures under query translation

## Implementation notes

Section 21.9. The translated rule records each request in order.
A run may start at an arbitrary target history.
Its source history is determined by replay, so a backward run can
recover the original tags even when several questions have the same
translation. Restricting the input set can reduce an individual
worst count. Surjectivity suffices for equality, and is not needed
for transferring optimal rules when there is a reverse comparison.
-/

namespace SHIGURE.Query.Decision

variable {U U' J J' : Type*} {A : J → Type*} {A' : J' → Type*} {Z Z' : Type*}
  {q : ∀ j : J, U → A j} {q' : ∀ j : J', U' → A' j}
  {valid : U → Z → Prop} {valid' : U' → Z' → Prop} [DecidableEq J']
  {r : Rule A Z} {i : J → J'} {decode : ∀ j, A' (i j) → A j} {emit : Z → Z'}

/-- Recover a complete execution from its translation, starting the
source rule on the history replayed from the given target history. -/
theorem Runs.of_translate {x : U} {x' : U'} (answers : ∀ j, decode j (q' (i j) x') = q j x)
    {h' : History A'} {ks : List J'} {y : Z'}
    (run : Runs q' (translateRule i decode emit r) x' h' ks y) :
    ∃ js z, Runs q r x (Decision.replay i decode r h') js z ∧ js.map i = ks ∧ emit z = y := by
  induction run with
  | @stop h y halt =>
    rw [translateRule_apply] at halt
    cases hr : r (Decision.replay i decode r h) with
    | none => rw [hr] at halt; cases halt
    | some d =>
      rw [hr] at halt
      cases d with
      | inl => cases halt
      | inr z => exact ⟨[],z,.stop hr,rfl,Sum.inr.inj (Option.some.inj halt)⟩
  | @ask h j' ks y step _ ih =>
    rw [translateRule_apply] at step
    cases hr : r (Decision.replay i decode r h) with
    | none => rw [hr] at step; cases step
    | some d =>
      rw [hr] at step
      cases d with
      | inr => cases step
      | inl j =>
        have eq : i j = j' := Sum.inl.inj (Option.some.inj step)
        subst j'
        obtain ⟨js,z,old,hjs,hz⟩ := ih
        rw [replay_ask _ _ hr, answers] at old
        exact ⟨j :: js,z,.ask hr old,congrArg (List.cons (i j)) hjs,hz⟩

variable (u : U' → U) (t : J → J') (reply : ∀ j, A' (t j) → A j) (out : Z → Z')
  (answers : ∀ j x', reply j (q' (t j) x') = q j (u x'))

include answers in
/-- Pullback to the promised inputs never increases the worst count
of any rule. It may omit some of the original inputs. -/
theorem worstCount_translate_le (r : Rule A Z) :
    worstCount q' (translateRule t reply out r) ≤ worstCount q r := by
  apply worstCount_le_iff.mpr
  intro x' ks y run
  obtain ⟨js,z,old,rfl,_⟩ := run.of_translate (fun j => answers j x')
  rw [List.length_map]
  exact old.length_le_worstCount

include answers in
/-- If all original inputs occur, the worst count agrees for each rule. -/
theorem worstCount_translate_eq (cover : Function.Surjective u) (r : Rule A Z) :
    worstCount q' (translateRule t reply out r) = worstCount q r := by
  refine le_antisymm (worstCount_translate_le u t reply out answers r) (worstCount_le_iff.mpr ?_)
  intro x js z run
  obtain ⟨x',rfl⟩ := cover x
  have newRun := run.translate t reply out (fun j => answers j x') (h' := []) rfl
  simpa only [List.length_map] using newRun.length_le_worstCount

include answers in
/-- With comparisons in both directions, translating an optimal
rule yields a rule attaining the new optimal query count. -/
theorem translate_optimal [DecidableEq J]
    (outputs : ∀ x' z, valid (u x') z → valid' x' (out z))
    (v : U → U') (s : J' → J) (back : ∀ j', A (s j') → A' j') (result : Z' → Z)
    (obs : ∀ j' x, back j' (q (s j') x) = q' j' (v x))
    (res : ∀ x z', valid' (v x) z' → valid x (result z'))
    (hc : Correct q valid r) (best : worstCount q r = adaptiveCount q valid) :
    Correct q' valid' (translateRule t reply out r) ∧
      worstCount q' (translateRule t reply out r) = adaptiveCount q' valid' := by
  have h := translate_rule_correct u t reply out answers outputs hc
  exact ⟨h,le_antisymm (((worstCount_translate_le u t reply out answers r).trans_eq best).trans
    (adaptiveCount_le_of_translation v s back result obs res)) h.adaptiveCount_le⟩

end SHIGURE.Query.Decision
