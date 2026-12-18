import Formal.SHIGURE.Part6.PartialPresentations.SubsetSearch
import Mathlib.Data.Fintype.Powerset
import Mathlib.Order.Preorder.Finite

/-! # Minimal supports and minimum cost in Proposition 19.12

## Implementation notes

The finite test combines nonemptiness of completions with the requested
definite value. We compare every passing subset with every other passing
subset. Checking only single deletions would require a closure property
of the test. Deduplication accounts for repetitions in the input enumeration.

We apply `List.argmin` after filtering for minimality. Applying it directly
to the passing subsets could retain redundant items of zero cost. For the
global cost bound, monotonicity is the consequence of nonnegative item
costs needed when shrinking a passing subset.
-/

namespace SHIGURE.Observation.Enumeration

universe u v

variable {ι : Type u} [DecidableEq ι] (e : Enumeration ι)
  {P : Set ι → Prop} (test : ∀ s : Finset ι, Decidable (P s))

/-- Proposition 19.12, exhaustive search using the finite candidate test. -/
def minimals : List (Finset ι) :=
  let candidates := (e.passing test).dedup
  candidates.filter fun s => candidates.all fun t => decide (t ⊆ s → s ⊆ t)

/-- Proposition 19.12, correctness and completeness of the finite filter
for inclusion minimality among arbitrary sets of indices. -/
theorem mem_minimals (s : Finset ι) : s ∈ e.minimals test ↔ Minimal P (s : Set ι) := by
  simp only [minimals, List.mem_filter, List.all_eq_true, List.mem_dedup,
    mem_passing, decide_eq_true_eq]
  constructor
  · rintro ⟨hs, h⟩
    refine ⟨hs, ?_⟩
    intro J hJ hJs
    obtain ⟨t, rfl⟩ := e.represents J
    exact h t hJ hJs
  · exact fun h => ⟨h.1, fun t ht hts => h.2 ht hts⟩

/-- Repeated indices in the enumeration of Proposition 19.12 produce
only one copy of each minimal support. -/
theorem nodup_minimals : (e.minimals test).Nodup :=
  (List.nodup_dedup _).filter _

/-- Every passing set contains a result of `minimals` by finiteness of
the index enumeration in Proposition 19.12. -/
theorem exists_mem_minimals_subset {J : Set ι} (hJ : P J) :
    ∃ s ∈ e.minimals test, (s : Set ι) ⊆ J := by
  letI := e.fintype
  obtain ⟨K, hKJ, hK⟩ := Finite.exists_le_minimal hJ
  obtain ⟨s, rfl⟩ := e.represents K
  exact ⟨s, (e.mem_minimals test s).mpr hK, hKJ⟩

variable {W : Type v} [LinearOrder W] (cost : Finset ι → W)

/-- Proposition 19.12, select the first minimal support attaining the
least cost using the supplied cost comparison. -/
def cheapest : Option (Finset ι) :=
  (e.minimals test).argmin cost

/-- Proposition 19.12, monotonicity from nonnegative costs gives an
optimum among all passing sets, including those with redundant items. -/
theorem cheapest_some (hcost : Monotone cost) {s : Finset ι}
    (h : e.cheapest test cost = some s) :
    Minimal P (s : Set ι) ∧ ∀ t : Finset ι, P t → cost s ≤ cost t := by
  have hm : s ∈ (e.minimals test).argmin cost := h
  refine ⟨(e.mem_minimals test s).mp (List.argmin_mem hm), ?_⟩
  intro t ht
  obtain ⟨r, hr, hrt⟩ := e.exists_mem_minimals_subset test ht
  exact (List.le_of_mem_argmin hr hm).trans (hcost hrt)

/-- Proposition 19.12, failure of the finite search excludes every
support, independently of the costs assigned to the candidates. -/
theorem cheapest_none_iff : e.cheapest test cost = none ↔ ∀ J, ¬ P J := by
  rw [cheapest, List.argmin_eq_none, List.eq_nil_iff_forall_not_mem]
  constructor
  · intro h J hJ
    obtain ⟨s, hs, _⟩ := e.exists_mem_minimals_subset test hJ
    exact h s hs
  · exact fun h s hs => h s ((e.mem_minimals test s).mp hs).1

end SHIGURE.Observation.Enumeration
