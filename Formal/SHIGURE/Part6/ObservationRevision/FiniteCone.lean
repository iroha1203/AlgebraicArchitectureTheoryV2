import Formal.SHIGURE.Part6.ObservationRevision.InvalidationCone
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Find
import Mathlib.Logic.Function.Iterate

/-! # Computing the invalidation cone of Setting 19.3

## Implementation notes

The two endpoints supply a finite family of supports and a seed. Each
round joins all supports meeting the current region. This gives a
deterministic operation independent of the order of the constraints.
The intersection definition of `cone` would require testing all supersets.
Instead, structural recursion in `Nat.iterate` uses the number of coordinates
as a uniform bound. Rounds after the first fixed point leave it unchanged.
Decidable equality on coordinates implements the finite set operations.
No equality test on constraints or their values is needed.
-/

namespace SHIGURE.Observation.Revision

universe u
variable {ι : Type u}

/-- Interpret the finite support family of Setting 19.3 in the language of (19.2). -/
def finiteEdges (E : Finset (Finset ι)) : Set (Set ι) :=
  (fun S : Finset ι => (S : Set ι)) '' (E : Set (Finset ι))

/-- Recover the finite support witnessing membership in `finiteEdges`. -/
theorem mem_finiteEdges {E : Finset (Finset ι)} {U : Set ι} :
    U ∈ finiteEdges E ↔ ∃ S ∈ E, (S : Set ι) = U := Iff.rfl

variable [DecidableEq ι] (E : Finset (Finset ι)) (Δ : Finset ι)

/-- One simultaneous round of support propagation in (19.2). -/
def coneStep (E : Finset (Finset ι)) (C : Finset ι) : Finset ι :=
  C ∪ (E.filter fun S => (S ∩ C).Nonempty).biUnion id

/-- A coordinate added by `coneStep` has a support witnessing contact with the region. -/
theorem mem_coneStep {E : Finset (Finset ι)} {C : Finset ι} {i : ι} :
    i ∈ coneStep E C ↔ i ∈ C ∨ ∃ S ∈ E, (S ∩ C).Nonempty ∧ i ∈ S := by
  simp only [coneStep, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter,
    id_eq, and_assoc]

/-- Every round of `coneStep` retains the current region. -/
theorem subset_coneStep : Δ ⊆ coneStep E Δ :=
  fun _ hi => mem_coneStep.mpr (Or.inl hi)

/-- A closed superset in (19.2) bounds each subsequent `coneStep`. -/
theorem coneStep_subset_of_closed {U : Set ι} (h : (Δ : Set ι) ⊆ U)
    (hc : Closed (finiteEdges E) U) : (coneStep E Δ : Set ι) ⊆ U := by
  intro i hi
  rcases mem_coneStep.mp hi with hi | ⟨S, hs, ⟨j, hj⟩, hi⟩
  · exact h hi
  · obtain ⟨hjs, hjd⟩ := Finset.mem_inter.mp hj
    exact hc S (mem_finiteEdges.mpr ⟨S, hs, rfl⟩) ⟨j, hjs, h hjd⟩ hi

/-- The stopping test for `coneStep` is precisely support closure (19.2). -/
theorem coneStep_eq_iff : coneStep E Δ = Δ ↔ Closed (finiteEdges E) (Δ : Set ι) := by
  constructor
  · rintro he U hu ⟨j, hj, hjd⟩ i hi
    obtain ⟨S, hs, rfl⟩ := mem_finiteEdges.mp hu
    have h : i ∈ coneStep E Δ :=
      mem_coneStep.mpr (.inr ⟨S, hs, ⟨j, Finset.mem_inter.mpr ⟨hj, hjd⟩⟩, hi⟩)
    exact he ▸ h
  · intro hc
    exact Finset.Subset.antisymm (coneStep_subset_of_closed E Δ Set.Subset.rfl hc)
      (subset_coneStep E Δ)

/-- Two invariants of `coneStep` iteration for the minimality argument of Setting 19.3. -/
theorem iterate_coneStep_bounds (n : ℕ) :
    Δ ⊆ (coneStep E)^[n] Δ ∧
    ((coneStep E)^[n] Δ : Set ι) ⊆ cone (finiteEdges E) Δ := by
  induction n with
  | zero => exact ⟨Finset.Subset.refl _, subset_cone⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨ih.1.trans (subset_coneStep E _), coneStep_subset_of_closed E _ ih.2 cone_closed⟩

variable [Fintype ι]

/-- Bounded iteration for the finite case of Setting 19.3, including the empty universe. -/
def finiteCone (E : Finset (Finset ι)) (Δ : Finset ι) : Finset ι :=
  (coneStep E)^[Fintype.card ι] Δ

/-- Each strict `coneStep` consumes at least one previously absent coordinate. -/
theorem coneStep_iterate_eq_of_card_le (n : ℕ) (h : Fintype.card ι ≤ Δ.card + n) :
    coneStep E ((coneStep E)^[n] Δ) = (coneStep E)^[n] Δ := by
  induction n generalizing Δ with
  | zero =>
    have he := Δ.eq_univ_of_card (le_antisymm Δ.card_le_univ h)
    rw [Function.iterate_zero_apply, he]
    exact Finset.Subset.antisymm (Finset.subset_univ _) (subset_coneStep E _)
  | succ n ih =>
    by_cases he : coneStep E Δ = Δ
    · rw [Function.iterate_fixed he]
      exact he
    · have hs := Finset.card_lt_card
        (Finset.ssubset_iff_subset_ne.mpr ⟨subset_coneStep E Δ, Ne.symm he⟩)
      rw [Function.iterate_succ_apply]
      apply ih
      rw [Nat.add_succ, ← Nat.succ_add] at h
      exact h.trans (Nat.add_le_add_right hs n)

/-- The uniform budget of Setting 19.3 suffices to reach a fixed point. -/
theorem coneStep_finiteCone : coneStep E (finiteCone E Δ) = finiteCone E Δ :=
  coneStep_iterate_eq_of_card_le E Δ _ (Nat.le_add_left _ _)

/-- The first stationary round in Setting 19.3 follows at most `Fintype.card ι`
strict increases. This also counts zero increases for an initially closed seed. -/
theorem exists_coneStep_stabilization :
    ∃ k ≤ Fintype.card ι,
      (∀ j < k, (coneStep E)^[j] Δ ⊂ (coneStep E)^[j + 1] Δ) ∧
      coneStep E ((coneStep E)^[k] Δ) = (coneStep E)^[k] Δ := by
  have h : ∃ n : ℕ, coneStep E ((coneStep E)^[n] Δ) = (coneStep E)^[n] Δ :=
    ⟨Fintype.card ι, coneStep_finiteCone E Δ⟩
  refine ⟨Nat.find h, Nat.find_min' h (m := Fintype.card ι) (coneStep_finiteCone E Δ),
    ?_, Nat.find_spec h⟩
  intro j hj
  rw [Function.iterate_succ_apply']
  exact Finset.ssubset_iff_subset_ne.mpr ⟨subset_coneStep E _, Ne.symm (Nat.find_min h hj)⟩

/-- The finite computation of Setting 19.3 returns the least closed superset of the seed. -/
theorem coe_finiteCone : (finiteCone E Δ : Set ι) = cone (finiteEdges E) Δ := by
  obtain ⟨hd, hu⟩ := iterate_coneStep_bounds E Δ (Fintype.card ι)
  exact Set.Subset.antisymm hu (cone_least hd ((coneStep_eq_iff E _).mp (coneStep_finiteCone E Δ)))

end SHIGURE.Observation.Revision
