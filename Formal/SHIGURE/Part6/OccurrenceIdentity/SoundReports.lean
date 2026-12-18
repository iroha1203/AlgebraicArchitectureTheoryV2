import Formal.SHIGURE.Part6.OccurrenceIdentity.SoundSearch
import Formal.SHIGURE.Part6.OccurrenceIdentity.TestEnumeration

/-! # Exclusion certificates for Proposition 17.8

## Implementation notes

The structural search already keeps the rows and their indices. A second
search records which input comparison fails for a designated subset or
evaluation. The none case represents acceptance. A list of such results,
including the rejected candidates, can be inspected even when no quotient
survives. With abstract comparison decidability alone we prove existence
of a failed comparison without requiring a finite presentation of contexts.
-/

namespace SHIGURE.Occurrence.Enumeration

universe u
variable {σ : Signature.{u}} {E : σ.SortType → Type u} {P : System (σ := σ) E}
  {V : Vocabulary (σ := σ) E} (I : Enumeration P)

/-- Finite vocabulary instance of the evaluation premise of Proposition 17.8. -/
def inspectLists (L : V.Lists)
    (d : ∀ (c : Candidate (σ := σ) E) (t : Test V), Decidable (Test.Passes c.family t)) :
    Inspection V :=
  Inspection.ofList (I.tests L) (I.mem_tests L) d

variable [DecidableEq σ.SortType] [∀ s, DecidableEq (E s)]

/-- Any rejection has an offending record or a failing evaluation comparison. -/
theorem rejection (d : ∀ c : Candidate (σ := σ) E, Decidable (∀ t : Test V, Test.Passes c.family t))
    (c : Candidate (σ := σ) E) (h : c ∉ I.soundList d) :
    (∃ f, I.structuralFailure c = some f) ∨ ∃ t : Test V, ¬ Test.Passes c.family t := by
  cases e : I.structuralFailure c with
  | some f => exact .inl ⟨f, rfl⟩
  | none =>
    right
    apply Classical.not_forall.mp
    intro k
    exact h ((I.mem_soundList d c).mpr ((Test.sound_iff _ _ _).mpr
      ⟨(I.structuralFailure_none_iff c).mp e, k⟩))

variable (B : Inspection V)

/-- Record the first violation, checking the structural conditions first. -/
def failure (c : Candidate (σ := σ) E) :
    Option (StructuralFailure (σ := σ) E ⊕ Test V) :=
  match I.structuralFailure c with
  | some f => some (.inl f)
  | none => (B.check c).map Sum.inr

/-- Passing the two searches characterizes precisely the accepted candidates. -/
theorem failure_none_iff (c : Candidate (σ := σ) E) :
    I.failure B c = none ↔ V.Sound P c.family := by
  rw [Test.sound_iff, ← I.structuralFailure_none_iff]
  unfold failure
  cases I.structuralFailure c with
  | some => simp
  | none =>
    simp only [Option.map_eq_none_iff, true_and]
    refine ⟨B.complete c, fun h => ?_⟩
    cases e : B.check c with
    | none => rfl
    | some t => exact (B.correct c t e (h t)).elim

/-- Read a structural reason via structuralFailure_some or obtain a failed comparison. -/
theorem failure_some (c : Candidate (σ := σ) E) {r} (hr : I.failure B c = some r) :
    match r with
    | .inl f => I.structuralFailure c = some f
    | .inr t => ¬ Test.Passes c.family t := by
  unfold failure at hr
  cases h : I.structuralFailure c with
  | some f => rw [h] at hr; cases hr; rfl
  | none =>
    rw [h] at hr
    obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp hr
    exact B.correct c t ht

/-- The report retains the result for every candidate, even if all are rejected. -/
def report := I.allCandidates.map fun c => (c, I.failure B c)

/-- Every candidate appears in the report with its precise result. -/
theorem mem_report (c : Candidate (σ := σ) E) (r) :
    (c, r) ∈ I.report B ↔ I.failure B c = r := by
  simp only [report, List.mem_map, I.mem_allCandidates, true_and, Prod.mk.injEq,
    exists_eq_left]

/-- The report certifies nonexistence by giving a reason for every candidate. -/
theorem no_sound_iff :
    (¬ ∃ θ, V.Sound P θ) ↔ ∀ c, ∃ r, (c, some r) ∈ I.report B := by
  rw [← I.soundList_empty_iff B.decideTests, List.isEmpty_iff, List.eq_nil_iff_forall_not_mem]
  simp only [I.mem_soundList, I.mem_report, ← I.failure_none_iff B]
  exact forall_congr' fun c => Option.ne_none_iff_exists'

end SHIGURE.Occurrence.Enumeration
