import Formal.SHIGURE.Part6.OverwritePareto.Network.Compile
import Formal.SHIGURE.Part6.OverwritePareto.Choice.Algorithm

/-! # Whole fibers of physical replacements in Theorem 21.34(2)

## Implementation notes

A fixed edge set has a single ordered vector of unknowns, shared by
every table row. The simultaneous solver decodes that vector in the
original edge names. The same decoder works for the integer and field
reductions, and the subset search uses these actual values as answers.
-/

namespace SHIGURE.Ariadne.Network.Primitives
open SHIGURE.Ariadne.Overwrite SHIGURE.Overwrite.Choice
universe u w t r s
variable {R : Type u} [CommRing R] {U B : Type*} [LinearOrder B] {l d m : ℕ}
  {V : Type w} [Quiver.{t} V] {W : Cells.{w,t,r,s} V} [DecidableEq (Edge V)]
  (D : Primitives R (Fin l → R) (Fin d → R) W)
  (key : Edge V ↪ B) (rows : Fin m ≃ W.F × Fin d) (input : U → Fin l → R)
  (align : ∀ f, linearPart D.M (W.left f) = linearPart D.M (W.right f))

/-- The stacked system on a list of inputs tests exactly one concrete
assignment on the same set of edges throughout the list. -/
theorem compiled_stack (align : ∀ f, linearPart D.M (W.left f) = linearPart D.M (W.right f))
    (K : Finset (Edge V)) (xs : List U) (a : ↥K → Fin d → R) :
    let T := D.compiled key rows input
    (T.stack K xs).mulVec (blockOrder R (scalarOrder key K d) a) = T.target K xs ↔
      ∀ x ∈ xs, D.Laws K a (input x) :=
  ((D.compiled key rows input).stack_iff K xs _).trans
    (forall_congr' fun x => forall_congr' fun _ => D.compiled_encoded key rows input align K x a)

/-- The simultaneous numerical and physical solution sets are bijective,
including on the empty list of observations. -/
def commonValues (align : ∀ f, linearPart D.M (W.left f) = linearPart D.M (W.right f))
    (K : Finset (Edge V)) (xs : List U) :
    {a : ↥K → Fin d → R // ∀ x ∈ xs, D.Laws K a (input x)} ≃
      {v : Fin (K.card * d) → R // ∀ x ∈ xs, (D.compiled key rows input).law K x v} :=
  (blockOrder R (scalarOrder key K d)).toEquiv.subtypeEquiv fun a =>
    forall_congr' fun x => forall_congr' fun _ =>
      (D.compiled_encoded key rows input align K x a).symm

/-- Each scalar entry keeps its original name and component. -/
theorem commonValues_apply (K : Finset (Edge V)) (xs : List U)
    (a : {a : ↥K → Fin d → R // ∀ x ∈ xs, D.Laws K a (input x)})
    (i : Fin K.card) (j : Fin d) :
    (D.commonValues key rows input align K xs a).val (finProdFinEquiv (i,j)) =
      a.val (names key K i) j := by
  change blockOrder R (scalarOrder key K d) a.val (finProdFinEquiv (i,j)) = _
  rw [blockOrder_apply, scalarOrder_apply]

variable [DecidableEq R] (σ : Smith.Strategy R)

/-- Decode the simultaneous solver of Theorem 21.34(2) into the original
edge coefficients. Use `Smith.integerStrategy` or `Smith.fieldStrategy`. -/
def physicalSolver : SystemSolver U (fun K : Finset (Edge V) => ↥K → Fin d → R) :=
  fun K xs => ((D.compiled key rows input).simultaneous σ K xs).map
    (blockOrder R (scalarOrder key K d)).symm

/-- The solver returns the decoded vector computed by stacked elimination. -/
theorem physicalSolver_apply (K : Finset (Edge V)) (xs : List U) :
    D.physicalSolver key rows input σ K xs =
      ((D.compiled key rows input).simultaneous σ K xs).map
        (blockOrder R (scalarOrder key K d)).symm := rfl

variable [IsDomain R]

include align in
/-- Theorem 21.34(2). Agreement of slopes gives the exact test on
the physical laws, using the previously constructed bijection. -/
theorem physicalSolver_spec :
    SolvesSystems (V := fun K : Finset (Edge V) => ↥K → Fin d → R)
      (fun K x a => D.Laws K a (input x)) (D.physicalSolver key rows input σ) where
  none_iff K xs := by
    rw [physicalSolver_apply, Option.map_eq_none_iff,
      ((D.compiled key rows input).simultaneous_spec σ).none_iff,
      ← nonempty_subtype, ← nonempty_subtype]
    exact not_congr (D.commonValues key rows input align K xs).nonempty_congr.symm
  sound K xs a h := by
    rw [physicalSolver_apply] at h
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp h
    exact fun x hx => (D.compiled_law key rows input align K x v).mp
      (((D.compiled key rows input).simultaneous_spec σ).sound K xs v hv x hx)

variable {J S : Type*} {A : J → Type*} [DecidableEq J] [∀ j, DecidableEq (A j)]

include align in
/-- Every finite scope is searched over its actual subsets. The resulting
Pareto solver decides sufficiency and returns concrete coefficients for
the original laws on every realized reading. -/
theorem physical_table (q : ∀ j, U → A j) {us : List U}
    (allRows : ∀ x, x ∈ us) (edges : S → List (Edge V)) :
    SHIGURE.Overwrite.Pareto.Solves q
      (fun s => valid (V := fun K : Finset (Edge V) => ↥K → Fin d → R)
        (fun K x a => D.Laws K a (input x)) (edges s).toFinset)
      (tableSolver (D.physicalSolver key rows input σ) q us edges) :=
  tableSolver_spec (D.physicalSolver_spec key rows input align σ) q allRows edges

end SHIGURE.Ariadne.Network.Primitives
