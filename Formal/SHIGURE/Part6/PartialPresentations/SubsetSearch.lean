import Formal.SHIGURE.Part6.PartialPresentations.FiniteWorld
import Mathlib.Data.List.MinMax
import Mathlib.Data.List.Sublists
import Mathlib.Data.Finset.Card

/-! # Exhaustive subset search for Theorem 18.12

## Implementation notes

Enumerate subsets in the order induced by the input list, which need
not be duplicate-free. Test only finite candidates. Coverage and
minimality refer to all sets, including ones given by arbitrary
predicates. No decidability of the latter predicates is used by the code.
-/

namespace SHIGURE.Observation.Enumeration

universe u v
variable {ι : Type u} [DecidableEq ι] (e : Enumeration ι)

include e in
/-- One finite representative for every subset, used only in coverage proofs. -/
theorem represents (J : Set ι) : ∃ s : Finset ι, (s : Set ι) = J := by
  classical
  refine ⟨e.values.toFinset.filter (· ∈ J), ?_⟩
  ext i
  simp [e.complete]

/-- Exhaust all sublists and keep exactly the finite sets passing the test. -/
def passing {P : Set ι → Prop} (test : ∀ s : Finset ι, Decidable (P s)) : List (Finset ι) :=
  (e.values.sublists.map List.toFinset).filter fun s => @decide _ (test s)

variable {P : Set ι → Prop} (test : ∀ s : Finset ι, Decidable (P s))

/-- Exhaustion and correctness of the filter, including the empty subset. -/
theorem mem_passing (s : Finset ι) : s ∈ e.passing test ↔ P s := by
  have hs : (e.values.filter (· ∈ s)).toFinset = s := by
    ext i
    simp [e.complete]
  have h : s ∈ e.values.sublists.map List.toFinset :=
    List.mem_map.mpr ⟨_, List.mem_sublists.mpr List.filter_sublist, hs⟩
  simp only [passing, List.mem_filter, h, true_and, decide_eq_true_eq]

/-- Minimum size solution of the finite test, if there is a solution. -/
def smallest : Option (Finset ι) := (e.passing test).argmin Finset.card

/-- An empty result excludes even noncomputably presented solutions. -/
theorem smallest_none_iff : e.smallest test = none ↔ ∀ J, ¬ P J := by
  rw [smallest, List.argmin_eq_none]
  constructor
  · intro h J
    obtain ⟨s, rfl⟩ := e.represents J
    rw [← e.mem_passing test, h]
    exact List.not_mem_nil
  · intro h
    exact List.eq_nil_iff_forall_not_mem.mpr fun s => mt (e.mem_passing test s).mp (h s)

/-- Size optimality also implies inclusion minimality among all sets. -/
theorem smallest_some {s : Finset ι} (h : e.smallest test = some s) :
    Minimal P (s : Set ι) ∧ ∀ t : Finset ι, P t → s.card ≤ t.card := by
  have hm : s ∈ (e.passing test).argmin Finset.card := h
  have le (t : Finset ι) (ht : P t) : s.card ≤ t.card :=
    List.le_of_mem_argmin ((e.mem_passing test t).mpr ht) hm
  refine ⟨⟨(e.mem_passing test _).mp (List.argmin_mem hm), ?_⟩, le⟩
  intro J hj hjs
  obtain ⟨t, rfl⟩ := e.represents J
  have ht : t ⊆ s := hjs
  exact le_of_eq (congrArg (fun r : Finset ι => (r : Set ι))
    (Finset.eq_of_subset_of_card_le ht (le t hj)).symm)

end SHIGURE.Observation.Enumeration
