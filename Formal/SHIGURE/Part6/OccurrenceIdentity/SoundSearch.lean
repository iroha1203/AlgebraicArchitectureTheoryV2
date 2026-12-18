import Formal.SHIGURE.Part6.OccurrenceIdentity.StructuralCheck
import Formal.SHIGURE.Part6.OccurrenceIdentity.EvaluationTests

/-! # Sound families and a coarsest one (Proposition 17.8)

## Implementation notes

For the abstract decision theorem the input is a decision procedure for
preservation and reflection. We test the structural conditions directly.
For recording counterexamples we also give the witness-producing version of
the evaluation test, realized below by searching a list of comparisons.
Keeping the whole report retains evidence even when no family passes.
-/

namespace SHIGURE.Occurrence

universe u

variable {σ : Signature.{u}} {E : σ.SortType → Type u} {P : System (σ := σ) E}
  {V : Vocabulary (σ := σ) E}

/-- A decision procedure which identifies the failed comparison, as in §17.2. -/
structure Inspection (V : Vocabulary (σ := σ) E) where
  /-- A returned comparison names a subset or reading and its inputs. -/
  check : Candidate (σ := σ) E → Option (Test V)
  /-- A successful check covers all designated comparisons. -/
  complete : ∀ c, check c = none → ∀ t : Test V, Test.Passes c.family t
  /-- Every reported comparison actually fails. -/
  correct : ∀ c t, check c = some t → ¬ Test.Passes c.family t

namespace Inspection

/-- Exhaustive finite evaluation, using just the individual comparison decisions. -/
def ofList (tests : List (Test V)) (cover : ∀ t, t ∈ tests)
    (d : ∀ (c : Candidate (σ := σ) E) (t : Test V), Decidable (Test.Passes c.family t)) :
    Inspection V where
  check c := tests.find? fun t => !@decide _ (d c t)
  complete := by
    intro c h t
    have k := List.find?_eq_none.mp h t (cover t)
    simpa only [Bool.not_eq_true', decide_eq_false_iff_not, not_not] using k
  correct := by
    intro c t h
    simpa only [Bool.not_eq_true', decide_eq_false_iff_not] using List.find?_some h

/-- Absence of a failed test decides the abstract premise of Proposition 17.8. -/
def decideTests (B : Inspection V) (c : Candidate (σ := σ) E) :
    Decidable (∀ t : Test V, Test.Passes c.family t) :=
  match h : B.check c with
  | none => isTrue (B.complete c h)
  | some t => isFalse fun k => B.correct c t h (k t)

end Inspection

namespace Enumeration

variable (I : Enumeration P) [DecidableEq σ.SortType] [∀ s, DecidableEq (E s)]

/-- Evaluate conditions 2 and 3 after the structural checks of Definition 17.4. -/
def decideSound (c : Candidate (σ := σ) E)
    (d : Decidable (∀ t : Test V, Test.Passes c.family t)) : Decidable (V.Sound P c.family) :=
  match h : I.structuralFailure c with
  | some _ => isFalse fun k => Option.some_ne_none _ (h.symm.trans
      ((I.structuralFailure_none_iff c).mpr k.1))
  | none => decidable_of_iff _ ((and_iff_right ((I.structuralFailure_none_iff c).mp h)).symm.trans
      (Test.sound_iff c.family P V).symm)

variable (d : ∀ c : Candidate (σ := σ) E, Decidable (∀ t : Test V, Test.Passes c.family t))

/-- Proposition 17.8, the full list used for existence and coarsest-family tests. -/
def soundList : List (Candidate (σ := σ) E) :=
  I.allCandidates.filter fun c => @decide _ (I.decideSound c (d c))

/-- Exactness of the filtered enumeration including candidates built independently. -/
theorem mem_soundList (c : Candidate (σ := σ) E) :
    c ∈ I.soundList d ↔ V.Sound P c.family := by
  simp only [soundList, List.mem_filter, I.mem_allCandidates, true_and, decide_eq_true_eq]

/-- Completeness for families without a preassigned decision algorithm. -/
theorem sound_iff_mem (θ : ∀ s, Setoid (E s)) :
    V.Sound P θ ↔ ∃ c ∈ I.soundList d, c.family = θ := by
  obtain ⟨c, _, rfl⟩ := I.allCandidates_complete θ
  exact ⟨fun h => ⟨c, (I.mem_soundList d c).mpr h, rfl⟩, by
    rintro ⟨b, hb, eq⟩
    rw [← eq]
    exact (I.mem_soundList d b).mp hb⟩

/-- Proposition 17.8, the empty enumeration certifies nonexistence. -/
theorem soundList_empty_iff : (I.soundList d).isEmpty = true ↔ ¬ ∃ θ, V.Sound P θ := by
  rw [List.isEmpty_iff]
  constructor
  · rintro h ⟨θ, hθ⟩
    obtain ⟨c, hc, _⟩ := (I.sound_iff_mem d θ).mp hθ
    rw [h] at hc
    contradiction
  · intro h
    exact List.eq_nil_iff_forall_not_mem.mpr fun c hc =>
      h ⟨c.family, (I.mem_soundList d c).mp hc⟩

/-- A successful greatest-element search gives a coarsest sound family. -/
theorem greatest_sound {c} (hc : I.greatest (I.soundList d) = some c) :
    V.Sound P c.family ∧ ∀ θ, V.Sound P θ → θ ≤ c.family := by
  obtain ⟨h, k⟩ := I.greatest_some _ hc
  refine ⟨(I.mem_soundList d _).mp h, fun θ hθ => ?_⟩
  obtain ⟨b, hb, rfl⟩ := (I.sound_iff_mem d _).mp hθ
  exact k b hb

/-- Failure excludes a coarsest family even when individual sound families exist. -/
theorem greatest_sound_none_iff :
    I.greatest (I.soundList d) = none ↔
      ¬ ∃ θ, V.Sound P θ ∧ ∀ φ, V.Sound P φ → φ ≤ θ := by
  rw [I.greatest_none_iff]
  apply not_congr
  constructor
  · rintro ⟨c, hc, h⟩
    refine ⟨c.family, (I.mem_soundList d _).mp hc, fun φ hφ => ?_⟩
    obtain ⟨b, hb, rfl⟩ := (I.sound_iff_mem d _).mp hφ
    exact h b hb
  · rintro ⟨θ, hθ, h⟩
    obtain ⟨c, hc, rfl⟩ := (I.sound_iff_mem d _).mp hθ
    exact ⟨c, hc, fun b hb => h _ ((I.mem_soundList d _).mp hb)⟩

end Enumeration
end SHIGURE.Occurrence
