import Formal.SHIGURE.Part6.OverwritePareto.Pareto.Search
import Formal.SHIGURE.Part6.OverwritePareto.Pareto.Weights
import Mathlib.Data.Fintype.OfMap

/-! # Simultaneous Pareto enumeration and scalar minimization

## Implementation notes

Theorem 21.34 computes one least-cost observation plan for each feasible
scope. The two subsequent comparisons use this shorter list. They
return actual plans so tied prices can retain distinct witnesses.
A deduplicated price list is also available. On failure the procedure
lists each scope with the full schedule, certifying that even all the
observations are insufficient in every case.
-/

namespace SHIGURE.Overwrite.Pareto

open Query Query.Decision Query.DecisionTree
open scoped NNRat NNReal ENNReal

universe u i w e z
variable {U : Type u} {J : Type i} {A : J → Type w} {S : Type e} {Z : S → Type z}
variable [DecidableEq J]

/-- Theorem 21.34. Return obstruction tests or plans covering every Pareto
minimal price, with a designated weighted minimizer. The search keeps one
least-cost schedule per feasible scope occurrence. -/
def solve (oracle : Solver A Z) (w : S → ℚ≥0) (c : J → ℚ≥0)
    (scopes : List S) (cols : List J) (α β : ℚ≥0) :
    List (S × List J) ⊕ (List (Plan A Z) × Plan A Z) :=
  let ps := minima oracle c scopes cols
  let price := Plan.price (A := A) (Z := Z) w c
  match weighted α β price ps with
  | none => .inl (scopes.map (fun s => (s, cols)))
  | some p => .inr (frontier price ps, p)

/-- Discard duplicate cost pairs, while the original result retains
the procedures which realize each one. -/
def prices (w : S → ℚ≥0) (c : J → ℚ≥0) (ps : List (Plan A Z)) : List Price :=
  (ps.map (Plan.price w c)).dedup

variable {q : ∀ j, U → A j} {valid : ∀ s, U → Z s → Prop} {oracle : Solver A Z}
variable {scopes : List S} {cols : List J} {w : S → ℚ≥0} {c : J → ℚ≥0}
variable {α β : ℚ≥0} {p : Plan A Z} {ps : List (Plan A Z)}

/-- API for recovering a witness of a listed price. -/
theorem mem_prices {x : Price} :
    x ∈ prices w c ps ↔ ∃ p ∈ ps, p.price w c = x := by
  rw [prices, List.mem_dedup, List.mem_map]

/-- Theorem 21.34. Testing all scopes is complete for existence of a
sufficient pair. This also treats an empty family of available scopes. -/
theorem Solves.minima_empty_iff (h : Solves q valid oracle) (rows : ∀ s, s ∈ scopes)
    (columns : ∀ j, j ∈ cols) :
    minima oracle c scopes cols = [] ↔
      ¬ ∃ s, ∃ t : Finset J, Selects (observe q t) (valid s) := by
  constructor
  · rintro nil ⟨s, t, ht⟩
    cases e : bestAt oracle c cols s with
    | none => exact minimum_eq_top_iff.mp ((h.bestAt_none_iff columns).mp e) ⟨t, ht⟩
    | some p =>
      have hp : p ∈ minima oracle c scopes cols := List.mem_filterMap.mpr ⟨s, rows s, e⟩
      exact List.not_mem_nil (nil ▸ hp)
  · intro hn
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro p hp
    have e := (h.mem_minima columns hp).2.2.1
    exact hn ⟨p.scope, _, (h.some_iff _ _).mp ⟨_, e⟩⟩

/-- Theorem 21.34. Failure is equivalent to nonexistence of any
sufficient scope and query set. -/
theorem Solves.solve_failure_iff (h : Solves q valid oracle) (rows : ∀ s, s ∈ scopes)
    (columns : ∀ j, j ∈ cols) :
    (∃ tests, solve oracle w c scopes cols α β = .inl tests) ↔
      ¬ ∃ s, ∃ t : Finset J, Selects (observe q t) (valid s) := by
  rw [← h.minima_empty_iff (c := c) rows columns,
    ← weighted_none_iff (α := α) (β := β) (price := Plan.price w c), solve]
  cases weighted α β (Plan.price w c) (minima oracle c scopes cols) <;> simp

/-- Theorem 21.34. The reported negative tests cover every scope, and
each procedure search actually fails even on the full query table. -/
theorem Solves.solve_negative (h : Solves q valid oracle) (rows : ∀ s, s ∈ scopes)
    (columns : ∀ j, j ∈ cols) {tests : List (S × List J)}
    (e : solve oracle w c scopes cols α β = .inl tests) :
    tests = scopes.map (fun s => (s, cols)) ∧
      ∀ s, (s, cols) ∈ tests ∧ oracle s cols = none := by
  have bad := (h.solve_failure_iff rows columns).mp ⟨tests, e⟩
  rw [solve] at e
  split at e
  · cases e
    exact ⟨rfl, fun s => ⟨List.mem_map.mpr ⟨s, rows s, rfl⟩,
      (h.none_iff s cols).mpr (fun sel => bad ⟨s, _, sel⟩)⟩⟩
  · cases e

/-- Theorem 21.34. Filtering the reduced family gives all and only the
minimal prices among all sufficient pairs. -/
theorem Solves.frontier_prices (h : Solves q valid oracle) (rows : ∀ s, s ∈ scopes)
    (columns : ∀ j, j ∈ cols) (w : S → ℚ≥0) (c : J → ℚ≥0) (x : Price) :
    x ∈ prices w c (frontier (Plan.price w c) (minima oracle c scopes cols)) ↔
      Minimal (· ∈ Pareto.attainable q valid w c) x := by
  letI := Fintype.ofList cols columns
  have enum := h.minima_iff rows columns w c
  rw [mem_prices, minimal_iff_reduced]
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ((mem_frontier_iff enum).mp hp).2
  · intro hx
    obtain ⟨p, hp, eq⟩ := (enum x).mpr hx.1
    exact ⟨p, (mem_frontier_iff enum).mpr ⟨hp, eq.symm ▸ hx⟩, eq⟩

/-- Theorem 21.34. Every enumerated scope minimum is a concrete correct
history rule with the quoted price, exact per-input charge and budget. -/
theorem Solves.minima_plan (h : Solves q valid oracle) (columns : ∀ j, j ∈ cols)
    (w : S → ℚ≥0) (hp : p ∈ minima oracle c scopes cols) :
    p.questions.Nodup ∧ Correct q (valid p.scope) p.rule ∧
      minimum q valid c p.scope = extend (p.price w c).2 ∧
      ∀ x, ∃ z, Runs q p.rule x [] p.questions z ∧
        Decision.execute p.rule (fun j => q j x) [] p.questions.length = some z ∧
        valid p.scope x z ∧ runCost (realWeight ∘ c) p.questions = extend (p.price w c).2 := by
  obtain ⟨_, hn, e, hm⟩ := h.mem_minima columns hp
  exact ⟨hn, h.correct e, hm, h.realize e hn w c⟩

/-- Theorem 21.34. The positive result contains all minimal cost pairs
with their actual procedures. Its designated member minimizes the given
positive weighted sum over the original family of sufficient pairs. -/
theorem Solves.solve_positive (h : Solves q valid oracle) (rows : ∀ s, s ∈ scopes)
    (columns : ∀ j, j ∈ cols) (ha : 0 < α) (hb : 0 < β)
    (e : solve oracle w c scopes cols α β = .inr (ps, p)) :
    (∀ x, x ∈ prices w c ps ↔ Minimal (· ∈ Pareto.attainable q valid w c) x) ∧
      (∀ d ∈ ps, d ∈ minima oracle c scopes cols ∧ Correct q (valid d.scope) d.rule) ∧
      p ∈ ps ∧ ∀ y ∈ Pareto.attainable q valid w c, total α β (p.price w c) ≤ total α β y := by
  letI := Fintype.ofList cols columns
  rw [solve] at e
  split at e
  · cases e
  · rename_i ok
    cases e
    have enum := h.minima_iff rows columns w c
    obtain ⟨hp, hm, least⟩ := weighted_minimal enum ha hb ok
    refine ⟨h.frontier_prices rows columns w c, ?_,
      (mem_frontier_iff enum).mpr ⟨hp, hm⟩, ?_⟩
    · intro d hd
      have mem := (mem_frontier.mp hd).1
      exact ⟨mem, (h.minima_plan columns w mem).2.1⟩
    · intro y hy
      obtain ⟨x, le, hx⟩ := exists_reduced_le hy
      exact (least x hx).trans ((total_strictMono ha hb).monotone le)

end SHIGURE.Overwrite.Pareto
