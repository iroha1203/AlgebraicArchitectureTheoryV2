import Formal.SHIGURE.Part6.OverwritePareto.Pareto.Minimum
import Formal.SHIGURE.Part6.ObservationSufficiency.Decision.Search

/-! # Constructing a cheapest procedure for each scope

## Implementation notes

Theorem 21.34 assumes a construction for each fixed scope and observation.
We enumerate the sublists of the deduplicated column table, recording
the decoder for every successful test. The first minimum in this finite
list supplies the witness for (21.22). The exposed price uses exact
rationals with infinity, while its specification uses the genuine
static cost of Setting 21.19.
-/

namespace SHIGURE.Overwrite.Pareto

open Query Query.Decision Query.DecisionTree
open scoped NNRat ENNReal

universe u i w e z
variable {U : Type u} {J : Type i} {A : J → Type w} {S : Type e} {Z : S → Type z}
variable [DecidableEq J]

/-- Theorem 21.34. Produce every successful observation schedule in
one scope, retaining the associated history decoder. -/
def atScope (oracle : Solver A Z) (cols : List J) (s : S) : List (Plan A Z) :=
  cols.dedup.sublists.filterMap fun js =>
    (oracle s js).map (fun d => ⟨s, js, d⟩)

/-- Theorem 21.34. Construct the cheapest feasible observation plan of a scope. -/
def bestAt (oracle : Solver A Z) (c : J → ℚ≥0) (cols : List J) (s : S) : Option (Plan A Z) :=
  (atScope oracle cols s).argmin (fun p => rationalCost c p.questions.toFinset)

/-- Compute (21.22) exactly, with infinity for infeasibility. -/
def scopeCost (oracle : Solver A Z) (c : J → ℚ≥0) (cols : List J) (s : S) : WithTop ℚ≥0 :=
  match bestAt oracle c cols s with
  | none => ⊤
  | some p => (rationalCost c p.questions.toFinset : WithTop ℚ≥0)

/-- Theorem 21.34. One computed witness per feasible listed scope. -/
def minima (oracle : Solver A Z) (c : J → ℚ≥0) (scopes : List S) (cols : List J) :
    List (Plan A Z) :=
  scopes.filterMap (bestAt oracle c cols)

variable {q : ∀ j, U → A j} {valid : ∀ s, U → Z s → Prop} {oracle : Solver A Z}
variable {cols : List J} {c : J → ℚ≥0} {s : S} {p : Plan A Z} {scopes : List S}

/-- API for recovering the actual supplied decoder, with no equality test
on functions or output values. -/
theorem mem_atScope :
    p ∈ atScope oracle cols s ↔ p.scope = s ∧ p.questions.Sublist cols.dedup ∧
      oracle p.scope p.questions = some p.finish := by
  rw [atScope, List.mem_filterMap]
  constructor
  · rintro ⟨js, hj, h⟩
    obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨rfl, List.mem_sublists.mp hj, hd⟩
  · rintro ⟨rfl, hj, hd⟩
    exact ⟨p.questions, List.mem_sublists.mpr hj, Option.map_eq_some_iff.mpr ⟨_, hd, rfl⟩⟩

/-- Theorem 21.34. Every sufficient query set occurs in the enumeration
with its own constructed valid decoder. -/
theorem Solves.exists_plan (h : Solves q valid oracle) (columns : ∀ j, j ∈ cols)
    {t : Finset J} (ht : Selects (observe q (t : Set J)) (valid s)) :
    ∃ p ∈ atScope oracle cols s, p.questions.toFinset = t := by
  obtain ⟨js, hjs, e⟩ :=
    exists_schedule (test := fun _ => true) (s := t) columns rfl
  have hs : Selects (observe q (js.toFinset : Set J)) (valid s) := e.symm ▸ ht
  obtain ⟨d, hd⟩ := (h.some_iff s js).mpr hs
  exact ⟨⟨s, js, d⟩, mem_atScope.mpr ⟨rfl, (mem_schedules_iff.mp hjs).1, hd⟩, e⟩

/-- Theorem 21.34. Empty per-scope search means infinite observation cost. -/
theorem Solves.bestAt_none_iff (h : Solves q valid oracle) (columns : ∀ j, j ∈ cols) :
    bestAt oracle c cols s = none ↔ minimum q valid c s = ∞ := by
  rw [bestAt, List.argmin_eq_none, minimum_eq_top_iff]
  constructor
  · rintro e ⟨t, ht⟩
    obtain ⟨p, hp, _⟩ := h.exists_plan columns ht
    exact List.not_mem_nil (e ▸ hp)
  · intro hn
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro p hp
    obtain ⟨rfl, _, e⟩ := mem_atScope.mp hp
    exact hn ⟨_, (h.some_iff _ _).mp ⟨_, e⟩⟩

/-- Theorem 21.34. Any selected minimizer has no repetitions, contains
the solver's decoder and realizes the exact minimum over all query sets. -/
theorem Solves.bestAt_some (h : Solves q valid oracle) (columns : ∀ j, j ∈ cols)
    (e : bestAt oracle c cols s = some p) :
    p.scope = s ∧ p.questions.Nodup ∧ oracle p.scope p.questions = some p.finish ∧
      minimum q valid c s = extend (rationalCost c p.questions.toFinset) := by
  have mem : p ∈ atScope oracle cols s := List.argmin_mem e
  obtain ⟨hs, hj, hd⟩ := mem_atScope.mp mem
  refine ⟨hs, hj.nodup (List.nodup_dedup _), hd, ?_⟩
  have sel := (h.some_iff _ _).mp ⟨_, hd⟩
  rw [hs] at sel
  apply minimum_of_le sel
  intro t ht
  obtain ⟨r, hr, rfl⟩ := h.exists_plan columns ht
  exact List.le_of_mem_argmin (f := fun x : Plan A Z => rationalCost c x.questions.toFinset) hr e

/-- Theorem 21.34. The exact finite computation of (21.22), including infinity. -/
theorem Solves.scopeCost_eq (h : Solves q valid oracle) (columns : ∀ j, j ∈ cols)
    (c : J → ℚ≥0) (s : S) :
    interpret realWeight (scopeCost oracle c cols s) = minimum q valid c s := by
  rw [scopeCost]
  cases e : bestAt oracle c cols s with
  | none => exact (h.bestAt_none_iff columns |>.mp e).symm
  | some p => exact (h.bestAt_some columns e).2.2.2.symm

/-- API recording a listed price together with the plan that attains it. -/
theorem Solves.mem_minima (h : Solves q valid oracle) (columns : ∀ j, j ∈ cols)
    (hp : p ∈ minima oracle c scopes cols) :
    p.scope ∈ scopes ∧ p.questions.Nodup ∧ oracle p.scope p.questions = some p.finish ∧
      minimum q valid c p.scope = extend (rationalCost c p.questions.toFinset) := by
  obtain ⟨s, hs, e⟩ := List.mem_filterMap.mp hp
  obtain ⟨rfl, h'⟩ := h.bestAt_some columns e
  exact ⟨hs, h'⟩

/-- Theorem 21.34. The list of best plans represents precisely the pairs
of scope cost and finite minimum observation price. -/
theorem Solves.minima_iff (h : Solves q valid oracle) (rows : ∀ s, s ∈ scopes)
    (columns : ∀ j, j ∈ cols) (w : S → ℚ≥0) (c : J → ℚ≥0) (x : Price) :
    (∃ p ∈ minima oracle c scopes cols, p.price w c = x) ↔ x ∈ reduced q valid w c := by
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p.scope, rfl, (h.mem_minima columns hp).2.2.2⟩
  · rintro ⟨s, hw, hm⟩
    cases e : bestAt oracle c cols s with
    | none => exact (ENNReal.coe_ne_top (hm.symm.trans ((h.bestAt_none_iff columns).mp e))).elim
    | some p =>
      obtain ⟨hs, _, _, eq⟩ := h.bestAt_some columns e
      exact ⟨p, List.mem_filterMap.mpr ⟨s, rows s, e⟩,
        Prod.ext ((congrArg w hs).trans hw) (extend_injective (eq.symm.trans hm))⟩

end SHIGURE.Overwrite.Pareto
