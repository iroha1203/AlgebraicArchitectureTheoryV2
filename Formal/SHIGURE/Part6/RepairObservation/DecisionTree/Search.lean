import Formal.SHIGURE.Part6.RepairObservation.DecisionTree.Branch
import Formal.SHIGURE.Part6.RepairObservation.DecisionTree.Tree
import Mathlib.Data.List.MinMax

/-! # Finite construction of a weighted decision tree

## Implementation notes

Theorem 21.20 calls for exact minimization and a tree, with an infinite
value for failure. We keep the price in `WithTop K` throughout the search,
so specialization to nonnegative rationals does not compare real numbers.
A list of candidate rows lets a terminal state read an actual output.
All recursive calls go to children of genuine splits. A budget of the
state cardinality suffices since each child is strictly smaller. The
zero-budget failure case is unreachable with that initial budget.
-/

namespace SHIGURE.Query.DecisionTree

universe u v w z k
variable {U : Type u} {J : Type v} {A : J → Type w} {Z : Type z} {K : Type k}

/-- §21.10. Read the output of the first listed candidate still in the state. -/
def terminal [DecidableEq U] (us : List U) (p : U → Z) (s : Finset U) : Tree A Z :=
  .leaf ((us.find? (fun x => decide (x ∈ s))).map p)

/-- API for the stopping case. The row table need only cover the current
state and can therefore be reused unchanged at every child. -/
theorem terminal_eq [DecidableEq U] {us : List U} {p : U → Z} {s : Finset U}
    (rows : ∀ x ∈ s, x ∈ us) (uniform : Uniform p s) {x : U} (hx : x ∈ s) :
    terminal (A := A) us p s = .leaf (some (p x)) := by
  rw [terminal]
  cases h : us.find? (fun a => decide (a ∈ s)) with
  | none => exact ((List.find?_eq_none.mp h x (rows x hx)) (decide_eq_true hx)).elim
  | some y =>
    have yes := List.find?_some h
    rw [Option.map_some, uniform y (of_decide_eq_true yes) x hx]

variable [∀ j, DecidableEq (A j)]
variable [LinearOrder K] [OrderBot K] [Add K]

/-- Theorem 21.20. Score one possible split by the immediate price and
the largest computed price over the realized replies. -/
def price (q : ∀ j : J, U → A j) (c : J → K) (s : Finset U)
    (next : Finset U → WithTop K × Tree A Z) (j : J) : WithTop K :=
  (c j : WithTop K) + (replies q s j).sup (fun y => (next (fiber q s j y)).1)

/-- Theorem 21.20. Minimize over exactly the questions splitting the state. -/
def chooseSplit (q : ∀ j : J, U → A j) (c : J → K) (js : List J) (s : Finset U)
    (next : Finset U → WithTop K × Tree A Z) : Option J :=
  (js.filter fun j => decide (1 < (replies q s j).card)).argmin (price q c s next)

/-- §21.10. Join the selected child trees on the finite set of realized answers. -/
def join (q : ∀ j : J, U → A j) (s : Finset U) (next : Finset U → WithTop K × Tree A Z)
    (j : J) : Tree A Z :=
  .node j (replies q s j) (fun y => (next (fiber q s j y.val)).2)

variable {q : ∀ j : J, U → A j} {p : U → Z} {s : Finset U} {js : List J}
variable {c : J → K} {next : Finset U → WithTop K × Tree A Z} {j : J}

/-- API for the chosen split, without an enumeration completeness premise. -/
theorem chooseSplit_valid (h : chooseSplit q c js s next = some j) :
    1 < (replies q s j).card := by
  rw [chooseSplit] at h
  exact of_decide_eq_true (List.mem_filter.mp (List.argmin_mem h)).2

/-- Theorem 21.20. No split can improve the selected score when every
question occurs in the given table. -/
theorem chooseSplit_min (cols : ∀ j, j ∈ js) (h : chooseSplit q c js s next = some j)
    {i : J} (hi : 1 < (replies q s i).card) :
    price q c s next j ≤ price q c s next i := by
  rw [chooseSplit] at h
  exact List.le_of_mem_argmin (List.mem_filter.mpr ⟨cols i, decide_eq_true hi⟩) h

/-- Theorem 21.20. Failure of the split search certifies an empty minimum. -/
theorem chooseSplit_none (cols : ∀ j, j ∈ js) (h : chooseSplit q c js s next = none) :
    ∀ j, ¬ 1 < (replies q s j).card := by
  rw [chooseSplit, List.argmin_eq_none] at h
  intro j hj
  have mem : j ∈ js.filter (fun i => decide (1 < (replies q s i).card)) :=
    List.mem_filter.mpr ⟨cols j, decide_eq_true hj⟩
  exact List.not_mem_nil (h ▸ mem)

variable [Zero K] [DecidableEq U] [DecidableEq Z]

/-- Theorem 21.20. Recursive value and tree calculation with an explicit
depth budget. At a split, only selected child trees enter the result. -/
def search (q : ∀ j : J, U → A j) (p : U → Z) (c : J → K) (us : List U) (js : List J) :
    ℕ → Finset U → WithTop K × Tree A Z
  | 0, s => if Uniform p s then (0, terminal us p s) else (⊤, .leaf none)
  | n + 1, s =>
    if Uniform p s then (0, terminal us p s)
    else
      let sub := search q p c us js n
      match chooseSplit q c js s sub with
      | none => (⊤, .leaf none)
      | some j => (price q c s sub j, join q s sub j)

variable {us : List U} {n : ℕ}

/-- API for reading the computed pair at a terminal state. -/
theorem search_uniform (h : Uniform p s) :
    search q p c us js n s = (0, terminal us p s) := by
  cases n <;> rw [search, if_pos h]

/-- API for reading the calculation with no available split. -/
theorem search_none (non : ¬ Uniform p s)
    (h : chooseSplit q c js s (search q p c us js n) = none) :
    search q p c us js (n + 1) s = (⊤, .leaf none) := by
  rw [search, if_neg non]
  simp only [h]

/-- API for reading the price and tree returned at a splitting state. -/
theorem search_some (non : ¬ Uniform p s)
    (h : chooseSplit q c js s (search q p c us js n) = some j) :
    search q p c us js (n + 1) s =
      (price q c s (search q p c us js n) j, join q s (search q p c us js n) j) := by
  rw [search, if_neg non]
  simp only [h]

end SHIGURE.Query.DecisionTree
