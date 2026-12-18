import Formal.SHIGURE.Part6.OccurrenceIdentity.FiniteRefinement
import Formal.SHIGURE.Part6.OccurrenceIdentity.UnarySpecialization

/-! # One strict refinement in the example after Proposition 17.8

## Implementation notes

The occurrences `a, b, c` are `0, 1, 2 : Fin 3`, so the bounded search uses the
ordinary finite instances. The unary specialization of §17.2 retains both the
external observation and the constant truth reading of the total domain.
This keeps the observation values outside the occurrence carrier.
-/

namespace SHIGURE.Occurrence.Unary.RefinementExample

open QuotientsSymmetry

/-- The transition and observation tables at the end of §17.2. -/
abbrev states : UnarySystem Unit ℕ where
  State := Fin 3
  operation _ x := if x = 0 then 0 else 2
  observe x := if x = 2 then 1 else 0

/-- Setting 17.5 for the three occurrences with no extra identifications. -/
abbrev records := data states (fun _ _ => False)

/-- The basic observation used to compare output blocks in Proposition 17.8. -/
def observation : Probe records PUnit.unit :=
  Probe.ofTotal states.observe (.extra .observe)

/-- The constant domain reading of §17.2 for the unique total operation. -/
def totalDomain : Probe records PUnit.unit :=
  Probe.ofTruth (fun _ => True) (.extra (.domain ()))

/-- Both kinds of unary readings from §17.2 occur in the initial probe list. -/
private theorem basic_mem {Z : Type} {f : states.State → Part Z} (h : Basic states Z f) :
    ∃ p ∈ [observation, totalDomain], p.view = ⟨Z, f⟩ := by
  cases h with
  | observe => exact ⟨observation, .head _, rfl⟩
  | domain => exact ⟨totalDomain, .tail _ (.head _), rfl⟩

/-- In Proposition 17.8 the single unary section exhausts the possible substitutions. -/
def readings : FiniteReadings records where
  basic _ := [observation, totalDomain]
  steps _ := [⟨.total (), .first .empty⟩]
  mem_steps := by
    intro s e h
    cases e with
    | partialOp p => nomatch p
    | quantity q => nomatch q
    | total t =>
      cases h with
      | first tail =>
        rw [tail.eq_empty]
        exact List.mem_singleton.mpr rfl
      | later _ rest => nomatch rest
  defined := by
    intro e x
    cases e with
    | total _ => exact isTrue trivial
    | partialOp p => nomatch p
    | quantity q => nomatch q
  domain := fun _ p => nomatch p
  relation := fun _ r => nomatch r
  quantity := fun _ q => nomatch q
  fixed := fun _ h => False.elim h
  extra := fun _ _ _ h => basic_mem h

/-- The initial partition in the example of Proposition 17.8 is `{a,b} | {c}`. -/
theorem initial_iff (x y : Fin 3) :
    (readings.partition 0 PUnit.unit).r x y ↔ (x = 2 ↔ y = 2) := by
  have table : ∀ i j : Fin 3, states.observe i = states.observe j ↔ (i = 2 ↔ j = 2) :=
    by decide
  rw [← table, readings.partition_zero_iff]
  constructor
  · intro h
    exact Part.some_injective (h observation (.head _))
  · intro he p hp
    change p ∈ [observation, totalDomain] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact congrArg Part.some he
    · rfl

/-- The path recorded at the first split in Proposition 17.8 substitutes `T` into `o`. -/
def afterStep : Probe records PUnit.unit :=
  .substOp (.total ()) (.first .empty) (readings.defined (.total ())) observation

/-- The search in Proposition 17.8 first separates `a,b` at depth one and
returns precisely the path for `o ∘ T`. -/
theorem separation :
    readings.separate? 0 PUnit.unit 0 1 = none ∧
    readings.separate? 1 PUnit.unit 0 1 = some afterStep ∧
    afterStep.view = ⟨ℕ, fun x => Part.some (states.observe (states.operation () x))⟩ ∧
    afterStep.view.2 0 ≠ afterStep.view.2 1 := by
  have hv : afterStep.view = ⟨ℕ, fun x => Part.some (states.observe (states.operation () x))⟩ := by
    apply congrArg (Sigma.mk ℕ)
    exact funext fun _ => Part.bind_some _ _
  have hne : afterStep.view.2 0 ≠ afterStep.view.2 1 := by
    rw [hv]
    exact fun h => Nat.zero_ne_one (Part.some_injective h)
  refine ⟨rfl, ?_, hv, hne⟩
  unfold FiniteReadings.separate?
  rw [FiniteReadings.round, List.find?_append]
  have test : (!@decide _ (afterStep.same 0 1)) = true := by
    rw [Bool.not_eq_true', decide_eq_false_iff_not]
    exact hne
  exact List.find?_cons_of_pos (p := fun c : Probe records PUnit.unit =>
    !@decide _ (c.same 0 1)) test

/-- The bounded search of Proposition 17.8 keeps the first witness even
when the occurrence count permits further substitutions. -/
theorem separator?_eq_afterStep :
    readings.separator? PUnit.unit 0 1 = some afterStep := by
  have keep : ∀ n : ℕ, readings.separate? (n + 1) PUnit.unit 0 1 = some afterStep := by
    intro n
    induction n with
    | zero => exact separation.2.1
    | succ n ih =>
      unfold FiniteReadings.separate? at *
      rw [FiniteReadings.round, List.find?_append, ih]
      rfl
  unfold FiniteReadings.separator?
  have h : 0 < Fintype.card (Σ i, (model states).carrier i) :=
    Fintype.card_pos_iff.mpr ⟨⟨PUnit.unit, 0⟩⟩
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  rw [hn]
  exact keep n

/-- After one step the partition is discrete and remains so at every later
round, as claimed at the end of §17.2. -/
theorem stable_iff (n : ℕ) (x y : Fin 3) :
    (readings.partition (n + 1) PUnit.unit).r x y ↔ x = y := by
  refine ⟨fun h => ?_, fun e => e ▸ (readings.partition _ _).refl x⟩
  have h₁ := readings.partition_le (Nat.succ_le_succ (Nat.zero_le n)) h
  have h₀ := readings.partition_mono 0 _ x y h₁
  have hout := readings.partition_output h₁ (.total ()) (.first .empty) trivial trivial
  have table : ∀ i j : Fin 3, (i = 2 ↔ j = 2) →
      (states.operation () i = 2 ↔ states.operation () j = 2) → i = j := by decide
  exact table x y ((initial_iff _ _).mp h₀) ((initial_iff _ _).mp hout)

/-- Equation (17.2) for the example of Proposition 17.8 coincides with equality. -/
theorem agreement_iff (x y : Fin 3) :
    (records.vocabulary.agreement PUnit.unit).r x y ↔ x = y := by
  exact ⟨fun h => (stable_iff 0 x y).mp (readings.partition_of_agreement 1 h),
    fun e => e ▸ (records.vocabulary.agreement _).refl x⟩

end SHIGURE.Occurrence.Unary.RefinementExample
