import Formal.SHIGURE.Part6.OccurrenceIdentity.SoundSearch
import Formal.SHIGURE.Part6.OccurrenceIdentity.FiniteSections
import Formal.SHIGURE.Part6.OccurrenceIdentity.ContextCongruence

/-! # Checking generated contexts in the candidate search of Proposition 17.8

## Implementation notes

The generated vocabulary in Setting 17.5 can have unbounded substitution
depth. We enumerate pairs identified by the candidate and ask refinement
for a separating probe. A finite list of all contexts would require an
extra input. Domain and relation readings already test the designated
subsets by Theorem 17.6, so the same search covers both evaluation conditions.
-/

namespace SHIGURE.Occurrence

universe u

variable {σ : Signature.{u}} {A : Structure σ} {D : Complete A}

/-- In Setting 17.5 the evaluation tests of Definition 17.4 characterize the
upper inclusion in (17.3), even before the structural checks of Proposition 17.8. -/
theorem Complete.passes_iff_le_agreement (D : Complete A) (θ : ∀ s, Setoid (A.carrier s)) :
    (∀ t : Test D.vocabulary, Test.Passes θ t) ↔ θ ≤ D.vocabulary.agreement := by
  constructor
  · exact fun h s x y hxy c hc => h (.reading s c hc x y) hxy
  · rintro h (⟨Γ, Q, hQ, x, y⟩ | ⟨s, c, hc, x, y⟩ | ⟨s, c, hc, x⟩)
    · intro hxy
      rw [D.designated_pullback (θ := θ) (fun s _ _ he => h s he) hQ]
      change project θ x ∈ project θ '' Q ↔ project θ y ∈ project θ '' Q
      rw [(project_eq_iff θ x y).mpr hxy]
    · exact fun hxy => h s hxy c hc
    · intro f hf
      rw [hc.2] at hf
      contradiction

namespace Enumeration

variable (I : Enumeration D.system) [DecidableEq σ.SortType] [∀ s, DecidableEq (A.carrier s)]
  (R : FiniteReadings D) (c : Candidate (σ := σ) A.carrier)

/-- Proposition 17.8, evaluation stage for a single candidate. The lists from
Proposition 17.3 supply the bound on the number of refinement rounds. -/
def generatedFailure : Option (Test D.vocabulary) :=
  letI : Fintype σ.SortType := Fintype.ofList I.sorts I.mem_sorts
  letI : ∀ t, Fintype (A.carrier t) := fun t => Fintype.ofList (I.values t) (I.mem_values t)
  letI := c.decideRel
  I.sorts.findSome? fun s => (I.values s).findSome? fun x => (I.values s).findSome? fun y =>
    if (c.family s).r x y then
      (R.separator? s x y).map fun p =>
        .reading s ⟨_, p.view.2, fun _ => none⟩ ⟨p.generated, fun _ => rfl⟩ x y
    else none

/-- Exhaustion of the generated search characterizes refinement of (17.2)
by completeness of the bounded separator procedure in Proposition 17.8. -/
theorem generatedFailure_none_iff :
    I.generatedFailure R c = none ↔ c.family ≤ D.vocabulary.agreement := by
  simp only [generatedFailure, List.findSome?_eq_none_iff, I.mem_sorts, I.mem_values,
    true_implies, ite_eq_right_iff, Option.map_eq_none_iff, FiniteReadings.separator?_eq_none_iff]
  exact ⟨fun h s x y => h s x y, fun h s _ _ hxy => h s hxy⟩

/-- The reported test carries a pair identified by the candidate and a
generated reading from Proposition 17.8 separating their partial values. -/
theorem generatedFailure_some {t : Test D.vocabulary} (h : I.generatedFailure R c = some t) :
    ∃ (s : σ.SortType) (x y : A.carrier s) (p : Probe D s),
      (c.family s).r x y ∧ p.view.2 x ≠ p.view.2 y ∧
      t = .reading s ⟨_, p.view.2, fun _ => none⟩ ⟨p.generated, fun _ => rfl⟩ x y := by
  unfold generatedFailure at h
  obtain ⟨s, _, hs⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨x, _, hx⟩ := List.exists_of_findSome?_eq_some hs
  obtain ⟨y, _, hy⟩ := List.exists_of_findSome?_eq_some hx
  split at hy
  · rename_i hxy
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp hy
    exact ⟨s, x, y, p, hxy, (R.separate?_sound hp).2, rfl⟩
  · contradiction

/-- Proposition 17.8, the finite readings of Setting 17.5 implement the
evaluation inspection used by both the sound list and the exclusion report. -/
@[simps] def inspectGenerated : Inspection D.vocabulary where
  check := I.generatedFailure R
  complete c h := (D.passes_iff_le_agreement _).mpr ((I.generatedFailure_none_iff R c).mp h)
  correct := by
    intro c t h
    obtain ⟨_, _, _, _, hxy, hne, rfl⟩ := I.generatedFailure_some R c h
    exact fun k => hne (k hxy)

end Enumeration
end SHIGURE.Occurrence
