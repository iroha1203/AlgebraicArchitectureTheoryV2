import Formal.SHIGURE.Part6.OverwritePareto.Choice.Search
import Formal.SHIGURE.Part6.OverwritePareto.Choice.Affine
import Mathlib.Data.List.Sublists

/-! # Testing all replacement sets within a chosen scope

## Implementation notes

In Theorem 21.34(2) each scope has a finite list of edges. Enumerating
sublists covers its powerset, with no need to choose an order or to
list edges forbidden in that scope. A single algorithm constructs
decoders of the dependent output type from raw matrices, their
right-hand sides, the input rows and the observation table.
-/

namespace SHIGURE.Overwrite.Choice

universe u e v i w r z
variable {U : Type u} {Edge : Type e} {S : Type r} [DecidableEq Edge]
variable {J : Type i} {A : J → Type w} {R : Type z}

/-- Theorem 21.34(2). Enumerate all possible actual replacement sets
within one scope, including the empty set and the full set. -/
def subsets (es : List Edge) : List (Finset Edge) :=
  es.dedup.sublists.map List.toFinset

/-- Every subset is tried, with no assumption on the ambient edge type. -/
theorem mem_subsets_iff (es : List Edge) (k : Finset Edge) :
    k ∈ subsets es ↔ k ≤ es.toFinset := by
  rw [subsets, List.mem_map]
  constructor
  · rintro ⟨ks, h, rfl⟩
    intro e he
    exact List.mem_toFinset.mpr
      (List.mem_dedup.mp ((List.mem_sublists.mp h).subset (List.mem_toFinset.mp he)))
  · intro h
    refine ⟨es.dedup.filter (fun e => decide (e ∈ k)),
      List.mem_sublists.mpr List.filter_sublist, ?_⟩
    ext e
    rw [List.mem_toFinset, List.mem_filter, List.mem_dedup, decide_eq_true_eq]
    exact and_iff_right_of_imp (fun he => List.mem_toFinset.mp (h he))

variable [DecidableEq J] [∀ j, DecidableEq (A j)] {us : List U}
variable {V : Finset Edge → Type v} {law : ∀ k, U → V k → Prop}

/-- Theorem 21.34(2). A finite search producing a decoder from each
list of available replacements and each list of selected readouts. -/
def tableSolver (d : SystemSolver U V) (q : ∀ j, U → A j)
    (us : List U) (edges : S → List Edge) : Pareto.Solver A (fun _ : S => Output V) :=
  solver d q us (fun s => subsets (edges s))

variable {d : SystemSolver U V}

/-- Theorem 21.34(2). The table solver tests precisely the concrete
output semantics of Definition 21.31, allowing different edge sets
to be selected at different observations. -/
theorem tableSolver_spec (ok : SolvesSystems law d) (q : ∀ j, U → A j)
    (rows : ∀ x, x ∈ us) (edges : S → List Edge) :
    Pareto.Solves q (fun s => valid law (edges s).toFinset) (tableSolver d q us edges) :=
  solves ok q rows (fun s => mem_subsets_iff (edges s))

open Query Query.Decision in
/-- Theorem 21.34(2). Rejection is certified by a computed input row.
Its realized reading refutes every possible common output, including
the claim that no replacement exists. -/
theorem tableSolver_reject_iff (ok : SolvesSystems law d) (q : ∀ j, U → A j)
    (rows : ∀ x, x ∈ us) (edges : S → List Edge) (s : S) (js : List J) :
    tableSolver d q us edges s js = none ↔
      ∃ x, obstruction d q us (subsets (edges s)) js = some x ∧
        ∀ z, ∃ y, observe q (js.toFinset : Set J) x = observe q js.toFinset y ∧
          ¬ valid law (edges s).toFinset y z := by
  rw [tableSolver, solver_none_iff]
  exact exists_congr fun _ =>
    ⟨fun h => ⟨h, obstruction_some ok rows (mem_subsets_iff (edges s)) h⟩, And.left⟩

/-- Theorem 21.34(2). Over the integers the construction uses the
effective diagonal reduction, with no matrix decomposition as input. -/
theorem integer_table (T : Equations U (Finset Edge) ℤ) (q : ∀ j, U → A j)
    (rows : ∀ x, x ∈ us) (edges : S → List Edge) :
    Pareto.Solves q (fun s => valid T.law (edges s).toFinset)
      (tableSolver (integerSolver T) q us edges) :=
  tableSolver_spec (integerSolver_spec T) q rows edges

/-- Theorem 21.34(2). Field operations and a decidable equality suffice
to construct the solver over an arbitrary effective field. -/
theorem field_table [Field R] [DecidableEq R] (T : Equations U (Finset Edge) R)
    (q : ∀ j, U → A j) (rows : ∀ x, x ∈ us) (edges : S → List Edge) :
    Pareto.Solves q (fun s => valid T.law (edges s).toFinset)
      (tableSolver (fieldSolver T) q us edges) :=
  tableSolver_spec (fieldSolver_spec T) q rows edges

end SHIGURE.Overwrite.Choice
