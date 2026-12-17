import Formal.SHIGURE.Part4.Ariadne.EliminateBasis
import Formal.SHIGURE.Part4.Ariadne.BlocksExample

/-! # Applying the computed section to the two-loop presentation -/

noncomputable section
namespace SHIGURE.Ariadne.ReferenceExample
open CellExample Eliminate Module
universe u
variable (k : Type u) [Field k] [DecidableEq k]

/-- Theorem 11.7, step 5. For any supplied finite bases on the actual
two-loop model, the algorithm lifts a nonzero right hand side.
The zero transformation fails on exactly this input. -/
theorem loop_elimination {n m : ℕ}
    (b : Basis (Fin n) k (Partition.Private k mixed ∅ boundary (selection (Multiplicative k))))
    (c : Basis (Fin m) k (Space.C2 k mixed.P boundary (selection (Multiplicative k)))) :
    let D := (loopSystem k).D
    let T := solve (k := k) D (List.ofFn b) (List.ofFn c.coord)
    ∃ y, D (T y) = y ∧ D 0 ≠ y := by
  intro D T
  let x := (Partition.split k mixed ∅ boundary _ (twoValues (1 : k) 0)).1
  refine ⟨D x, generalized (k := k) D _ _ (spans b) (separates c) x, ?_⟩
  rw [map_zero]
  exact Ne.symm (loop_private k)

end SHIGURE.Ariadne.ReferenceExample
