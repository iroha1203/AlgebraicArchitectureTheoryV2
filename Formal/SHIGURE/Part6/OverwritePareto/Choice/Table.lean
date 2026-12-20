import Formal.SHIGURE.Part6.OverwritePareto.Choice.Selection
import Formal.SHIGURE.Part6.OverwritePareto.Pareto.Feasible

/-! # Realized observation fibers and their representatives

## Implementation notes

Theorem 21.34(2) uses a finite table with decidable typed replies and
a supplied ordering of its rows. The decoder retains the first matching
row as an explicit representative, but solves for the answer on the
entire fiber. The observed history is the only information it receives
about the actual unknown input.
-/

namespace SHIGURE.Overwrite.Choice

open Query Query.Decision

universe u e v i w
variable {U : Type u} {E : Type e} {V : E → Type v}
variable {J : Type i} {A : J → Type w} [DecidableEq J]
variable {q : ∀ j, U → A j} {us : List U} {js : List J} {x y : U}

/-- §21.14. Equality of table histories is equality of the selected
observations, even when a query occurs more than once. -/
theorem history_eq_iff :
    record q x js = record q y js ↔
      observe q (js.toFinset : Set J) x = observe q js.toFinset y := by
  simp only [record_eq_iff, observe_eq_iff, Finset.mem_coe, List.mem_toFinset]

variable [∀ j, DecidableEq (A j)]

/-- Theorem 21.34(2). Extract all rows consistent with the actual replies. -/
def fiberRows (q : ∀ j, U → A j) (us : List U) (js : List J) (h : History A) : List U :=
  us.filter (fun x => decide (h = record q x js))

/-- The selected table retains all and only matching rows. -/
theorem mem_fiberRows (rows : ∀ x, x ∈ us) :
    y ∈ fiberRows q us js (record q x js) ↔
      observe q (js.toFinset : Set J) x = observe q js.toFinset y := by
  rw [fiberRows, List.mem_filter, and_iff_right (rows y), decide_eq_true_eq, history_eq_iff]

variable {law : ∀ k, U → V k → Prop} {ks : List E}

/-- Theorem 21.34(2). Compute an input representative and a common
answer from a recorded history alone. -/
def respond (d : SystemSolver U V) (q : ∀ j, U → A j)
    (us : List U) (ks : List E) (js : List J) (h : History A) :
    Option U × Option (Output V) :=
  let xs := fiberRows q us js h
  (xs.head?, choose d ks xs)

/-- Theorem 21.34(2). Every actual history has a computed representative
with the same observations, independently of the feasibility of repair. -/
theorem representative (d : SystemSolver U V) (rows : ∀ x, x ∈ us)
    (ks : List E) (js : List J) (x : U) :
    ∃ y, (respond d q us ks js (record q x js)).1 = some y ∧
      observe q (js.toFinset : Set J) x = observe q js.toFinset y := by
  have mem : x ∈ fiberRows q us js (record q x js) := (mem_fiberRows rows).mpr rfl
  rw [respond]
  cases eq : fiberRows q us js (record q x js) with
  | nil => rw [eq] at mem; exact (List.not_mem_nil mem).elim
  | cons y ys =>
    refine ⟨y, rfl, (mem_fiberRows rows).mp ?_⟩
    rw [eq]
    exact List.mem_cons_self

variable [Preorder E] {s : E} {d : SystemSolver U V}

/-- Theorem 21.34(2). A returned answer works on the entire observation
fiber, including the representative and the actual input. -/
theorem respond_some (ok : SolvesSystems law d) (rows : ∀ x, x ∈ us) (allowed : ∀ k, k ∈ ks ↔ k ≤ s)
    {z : Output V} (e : (respond d q us ks js (record q x js)).2 = some z) :
    ∀ y, observe q (js.toFinset : Set J) x = observe q js.toFinset y → valid law s y z :=
  fun y h => choose_some ok allowed e y ((mem_fiberRows rows).mpr h)

/-- Theorem 21.34(2). A failing fiber has no valid common answer of
either kind. A witness is an observation, with no need for a single
pair of incompatible rows to explain the whole obstruction. -/
theorem respond_none_iff (ok : SolvesSystems law d) (rows : ∀ x, x ∈ us)
    (allowed : ∀ k, k ∈ ks ↔ k ≤ s) :
    (respond d q us ks js (record q x js)).2 = none ↔
      ¬ ∃ z, ∀ y, observe q (js.toFinset : Set J) x = observe q js.toFinset y →
        valid law s y z := by
  change choose d ks (fiberRows q us js (record q x js)) = none ↔ _
  simp only [choose_none_iff ok allowed, mem_fiberRows rows]

end SHIGURE.Overwrite.Choice
