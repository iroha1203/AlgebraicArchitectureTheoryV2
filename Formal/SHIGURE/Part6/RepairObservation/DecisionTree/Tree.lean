import Formal.SHIGURE.Part6.ObservationSufficiency.Decision.Execution
import Mathlib.Data.Finset.Defs

/-! # Finite decision trees as history rules

## Implementation notes

Theorem 21.20 uses a finite child set at each node, even when the ambient
reply type is infinite. A leaf can have no label for an empty problem
or a failed search. The generated history function consumes the oldest
answer at the root because the history stores the newest one first.
The suffix construction works for every rule, including those that
were never constructed as trees.
-/

namespace SHIGURE.Query.DecisionTree

open Decision

universe u v w z
variable {U : Type u} {J : Type v} {A : J → Type w} {Z : Type z}

/-- §21.10. Inductively finite decision trees, with one child per realized reply. -/
inductive Tree (A : J → Type w) (Z : Type z) where
  /-- A terminal state, with a label when a real input can reach it. -/
  | leaf (out : Option Z)
  /-- The finite set of branches is indexed by answers to the chosen question. -/
  | node (j : J) (ys : Finset (A j)) (child : ys → Tree A Z)

/-- §21.10. Continue an arbitrary rule after fixing its first question and reply. -/
def after (r : Rule A Z) (j : J) (a : A j) : Rule A Z :=
  fun h => r (h ++ [⟨j, a⟩])

/-- API relating suffix executions to runs with the initial answer still recorded. -/
theorem runs_after_iff {q : ∀ j : J, U → A j} {r : Rule A Z} {j : J} {a : A j}
    {x : U} {h : History A} {js : List J} {z : Z} :
    Runs q (after r j a) x h js z ↔ Runs q r x (h ++ [⟨j, a⟩]) js z := by
  induction js generalizing h with
  | nil => rw [runs_nil_iff, runs_nil_iff]; rfl
  | cons k ks ih => rw [runs_cons_iff, runs_cons_iff, ih]; rfl

/-- API for appending or removing a known first step. -/
theorem runs_step_iff {q : ∀ j : J, U → A j} {r : Rule A Z} {j : J} {x : U}
    {js : List J} {z : Z} (d : r [] = some (.inl j)) :
    Runs q r x [] (j :: js) z ↔ Runs q (after r j (q j x)) x [] js z := by
  rw [runs_cons_iff, and_iff_right d, runs_after_iff]
  rfl

variable [DecidableEq J] [∀ j, DecidableEq (A j)]

/-- Theorem 21.20. Graft a finite family of rules under a common question.
An unlisted reply is unreachable at this node. -/
def graft (j : J) (ys : Finset (A j)) (children : ys → Rule A Z) : Rule A Z := fun h =>
  match h.reverse with
  | [] => some (.inl j)
  | ⟨k, a⟩ :: hs =>
    if e : k = j then
      let y : A j := e ▸ a
      if hy : y ∈ ys then children ⟨y, hy⟩ hs.reverse else none
    else none

/-- API for executing the child selected by a realized reply. -/
theorem after_graft {j : J} {ys : Finset (A j)} (children : ys → Rule A Z) (y : ys) :
    after (graft j ys children) j y.val = children y := by
  funext h
  simp [after, graft, y.property]

/-- §21.10. Compile a finite decision tree to the common history interface. -/
def Tree.compile : Tree A Z → Rule A Z
  | .leaf z => fun _ => z.map Sum.inr
  | .node j ys child => graft j ys (fun a => (child a).compile)

/-- API for a labeled leaf of the constructed tree. -/
theorem runs_leaf (q : ∀ j : J, U → A j) (x : U) (z : Z) :
    Runs q (Tree.leaf (A := A) (some z)).compile x [] [] z :=
  .stop rfl

/-- Theorem 21.20. Grafting adds exactly one question to the selected
child's run, preserving its output. -/
theorem runs_node_iff {q : ∀ j : J, U → A j} {j : J} {ys : Finset (A j)}
    {child : ys → Tree A Z} {x : U} {js : List J} {z : Z} (hy : q j x ∈ ys) :
    Runs q (Tree.node j ys child).compile x [] (j :: js) z ↔
      Runs q (child ⟨q j x, hy⟩).compile x [] js z := by
  have d : (Tree.node j ys child).compile [] = some (.inl j) := rfl
  rw [runs_step_iff d, Tree.compile, after_graft (fun a => (child a).compile) ⟨q j x, hy⟩]

end SHIGURE.Query.DecisionTree
