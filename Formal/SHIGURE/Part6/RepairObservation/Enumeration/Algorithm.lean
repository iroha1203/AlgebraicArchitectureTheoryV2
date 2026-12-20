import Formal.SHIGURE.Part6.RepairObservation.Enumeration.Select
import Formal.SHIGURE.Part6.RepairObservation.Enumeration.Obstruction
import Formal.SHIGURE.Part6.ObservationSufficiency.Decision.Search
import Mathlib.Data.List.Sort

/-! # Searching finite query sets by increasing size

## Implementation notes

For Proposition 21.9(5), sorting sublists of the duplicate-free query
table by length gives the required order on subsets. The first successful
test yields an immediately executable rule. Exhaustion forces the test
on all questions to return an actual row. Coverage proofs allow extraction
of this row without requiring a default input when the input type is empty.
-/

namespace SHIGURE.Query.Enumeration

open Decision

universe u v w z
variable {U : Type u} {J : Type v} {A : J → Type w} {Z : Type z}

/-- API for stopping at the first success in a list sorted by length. -/
theorem first_le {ls : List (List J)} {p : List J → Bool} {js ks : List J}
    (sorted : ls.Pairwise (fun a b => a.length ≤ b.length))
    (e : ls.find? p = some js) (mem : ks ∈ ls) (ok : p ks = true) :
    js.length ≤ ks.length := by
  induction ls with
  | nil => cases mem
  | cons l ls ih =>
    obtain ⟨head, tail⟩ := List.pairwise_cons.mp sorted
    rw [List.find?_cons] at e
    split at e
    · cases e
      rcases List.mem_cons.mp mem with eq | mem
      · exact eq ▸ le_rfl
      · exact head ks mem
    · rename_i h
      rcases List.mem_cons.mp mem with rfl | mem
      · simp [ok] at h
      · exact ih tail e mem

variable [DecidableEq J]

/-- Proposition 21.9(5). All query subsets in order of cardinality. -/
def orders (cols : List J) : List (List J) :=
  cols.dedup.sublists.mergeSort (fun a b => decide (a.length ≤ b.length))

/-- Schedules are precisely sublists of the table after removing repetitions. -/
theorem mem_orders_iff {cols js : List J} :
    js ∈ orders cols ↔ js.Sublist cols.dedup :=
  (List.mergeSort_perm _ _).mem_iff.trans List.mem_sublists

/-- No query in any candidate schedule is ever repeated. -/
theorem nodup_of_mem_orders {cols js : List J} (h : js ∈ orders cols) : js.Nodup :=
  (mem_orders_iff.mp h).nodup (List.nodup_dedup _)

/-- Every query set is tried when the table covers the query type. -/
theorem exists_order {cols : List J} (columns : ∀ j, j ∈ cols) (t : Finset J) :
    ∃ js ∈ orders cols, js.toFinset = t := by
  obtain ⟨js, h, eq⟩ := exists_schedule (test := fun _ => true) (s := t) columns rfl
  exact ⟨js, mem_orders_iff.mpr (mem_schedules_iff.mp h).1, eq⟩

/-- Proposition 21.9(5). The search never tries a larger set before a smaller one. -/
theorem ordered (cols : List J) :
    (orders cols).Pairwise (fun a b => a.length ≤ b.length) := by
  unfold orders
  simpa only [decide_eq_true_eq] using
    List.pairwise_mergeSort (le := fun a b : List J => decide (a.length ≤ b.length))
      (fun a b c => by simp only [decide_eq_true_eq]; exact le_trans)
      (fun a b => by simpa using le_total a.length b.length)
      cols.dedup.sublists

variable [∀ j, DecidableEq (A j)]

/-- Proposition 21.9(5). Return the first schedule whose fibers all pass. -/
def first (q : ∀ j, U → A j) (valid : U → Z → Prop) [∀ x, DecidablePred (valid x)]
    (cols : List J) (us : List U) (zs : List Z) : Option (List J) :=
  (orders cols).find? fun js => (failure q valid us zs js.toFinset).isNone

variable {q : ∀ j, U → A j} {valid : U → Z → Prop} [∀ x, DecidablePred (valid x)]
variable {cols : List J} {us : List U} {zs : List Z} {js : List J}

/-- Exhaustion is equivalent to absence of any sufficient query set. -/
theorem first_none_iff (columns : ∀ j, j ∈ cols) (rows : ∀ x, x ∈ us)
    (all : ∀ z, z ∈ zs) :
    first q valid cols us zs = none ↔
      ¬ ∃ t : Finset J, Selects (observe q (t : Set J)) valid := by
  rw [first, List.find?_eq_none]
  simp only [Option.isNone_iff_eq_none, failure_none_iff rows all]
  constructor
  · rintro h ⟨t, sel⟩
    obtain ⟨ks, mem, rfl⟩ := exists_order columns t
    exact h ks mem sel
  · exact fun h ks _ sel => h ⟨_, sel⟩

/-- Proposition 21.9(5). The returned schedule is a smallest sufficient set. -/
theorem first_some (columns : ∀ j, j ∈ cols) (rows : ∀ x, x ∈ us)
    (all : ∀ z, z ∈ zs) (e : first q valid cols us zs = some js) :
    js.Nodup ∧ Selects (observe q (js.toFinset : Set J)) valid ∧
      ∀ t : Finset J, Selects (observe q (t : Set J)) valid → js.length ≤ t.card := by
  rw [first] at e
  refine ⟨nodup_of_mem_orders (List.mem_of_find?_eq_some e), ?_, ?_⟩
  · have hj := List.find?_some e
    exact (failure_none_iff rows all).mp (Option.isNone_iff_eq_none.mp hj)
  · intro t sel
    obtain ⟨ks, mem, rfl⟩ := exists_order columns t
    rw [List.toFinset_card_of_nodup (nodup_of_mem_orders mem)]
    exact first_le (ordered cols) e mem
      (Option.isNone_iff_eq_none.mpr ((failure_none_iff rows all).mpr sel))

/-- The full test necessarily provides data when the ordered search fails. -/
theorem full_failure (columns : ∀ j, j ∈ cols) (rows : ∀ x, x ∈ us)
    (all : ∀ z, z ∈ zs) (e : first q valid cols us zs = none) :
    (failure q valid us zs cols.toFinset).isSome := by
  rw [Option.isSome_iff_ne_none]
  exact fun h => (first_none_iff columns rows all).mp e
    ⟨_, (failure_none_iff rows all).mp h⟩

/-- Proposition 21.9(5). Compute a smallest schedule and its procedure,
or a base row with a counterexample generator for the full question set. -/
def solve (q : ∀ j, U → A j) (valid : U → Z → Prop) [∀ x, DecidablePred (valid x)]
    (columns : ∀ j, j ∈ cols) (rows : ∀ x, x ∈ us) (all : ∀ z, z ∈ zs) :
    (U × (Z → Option U)) ⊕ (List J × Rule A Z) :=
  match e : first q valid cols us zs with
  | some js => .inr (js, procedure q valid us zs js)
  | none =>
    let x := (failure q valid us zs cols.toFinset).get (full_failure columns rows all e)
    .inl (x, refute q valid us cols.toFinset x)

end SHIGURE.Query.Enumeration
