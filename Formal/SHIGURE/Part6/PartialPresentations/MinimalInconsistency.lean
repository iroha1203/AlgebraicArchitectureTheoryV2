import Formal.SHIGURE.Part6.PartialPresentations.Deletion

/-! # Minimal inconsistent subpresentations (Theorem 18.3)

The initial failure and the history of a single pass together account
for all tests. The result is minimal under inclusion, with no assumption
that the smallest cardinality is attained by a particular visit order.
-/

namespace SHIGURE.Observation.Family

universe u v w
variable {σ : Signature.{u}} {F : Frame σ} {ι : Type v} [DecidableEq ι]
  {D : Family F ι} {E : Finset ι → Type w}

/-- Extract the negative branch from a test known to concern inconsistent data. -/
def failureOf (test : D.Test E) (s : Finset ι) (h : ¬ (D.select s).Comp.Nonempty) :
    D.Failure E s :=
  match test s with
  | .found x => (h ⟨_, x.property⟩).elim
  | .failed e hn => ⟨e, hn⟩

/-- Start from an inconsistent presentation and retain all diagnostics including the first. -/
def minimize (test : D.Test E) (xs : List ι) (h : ¬ (D.select xs.toFinset).Comp.Nonempty) :
    D.Failure E xs.toFinset × D.Pass E xs.toFinset xs :=
  let first := failureOf test xs.toFinset h
  (first, prune test xs xs.toFinset first)

/-- Every proper subset omits some essential label, so it has a completion. -/
theorem Pass.minimal {xs : List ι} (p : D.Pass E xs.toFinset xs) :
    ¬ (D.select p.core).Comp.Nonempty ∧
    ∀ t ⊂ p.core, (D.select t).Comp.Nonempty := by
  refine ⟨p.failed.impossible, fun t ht => ?_⟩
  obtain ⟨i, hi, h⟩ := Finset.ssubset_iff_exists_subset_erase.mp ht
  obtain ⟨x, hx⟩ := p.essential i hi (List.mem_toFinset.mp (p.subset hi))
  exact ⟨x, D.antitone h hx⟩

/-- Theorem 18.3, including the case of an inconsistent background. -/
theorem minimize_spec (test : D.Test E) (xs : List ι)
    (h : ¬ (D.select xs.toFinset).Comp.Nonempty) :
    let s := (minimize test xs h).2.core
    s ⊆ xs.toFinset ∧ ¬ (D.select s).Comp.Nonempty ∧
      (∀ t ⊂ s, (D.select t).Comp.Nonempty) ∧ (s = ∅ ↔ ¬ D.background.Nonempty) := by
  let p := (minimize test xs h).2
  have hp := p.minimal
  refine ⟨p.subset, hp.1, hp.2, ?_⟩
  change p.core = ∅ ↔ _
  rw [← D.select_empty]
  constructor
  · intro he
    rw [← he]
    exact hp.1
  · intro hn
    by_contra he
    exact hn (hp.2 ∅ (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.empty_subset _, Ne.symm he⟩))

end SHIGURE.Observation.Family
