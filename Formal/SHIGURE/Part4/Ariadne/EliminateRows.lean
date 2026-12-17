import Formal.SHIGURE.Part4.Ariadne.EliminatePivot
import Formal.SHIGURE.Part4.Ariadne.EliminateSearch

/-! # All rows of a consistent system in Theorem 11.7, step 5 -/

namespace SHIGURE.Ariadne.Eliminate
universe o u v
variable {k : Type o} [Field k] {X : Type u} {Y : Type v}
  [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
  (D : X →ₗ[k] Y) (T : Y →ₗ[k] X)
variable [DecidableEq k] (cols : List X) (a : Y →ₗ[k] k)

/-- Theorem 11.7, step 5. A spanning list, such as the supplied basis,
makes the pivot search exhaustive. Dependent rows only need to be solved
for right hand sides in the image. -/
theorem advance_solves (span : Submodule.span k {x | x ∈ cols} = ⊤) (z : X) :
    a (D (advance D T cols a (D z))) = a (D z) := by
  unfold advance
  cases h : pick D T cols a with
  | none => exact pick_none D T cols a span h z
  | some x => exact pivot_solves D T a x (pick_some D T cols a h) (D z)

/-- Step 5 invariant. Every row already solved on the image remains so
whether or not the current row has a pivot. -/
theorem advance_preserves (b : Y →ₗ[k] k) (h : ∀ z, b (D (T (D z))) = b (D z)) (z : X) :
    b (D (advance D T cols a (D z))) = b (D z) := by
  unfold advance
  cases pick D T cols a with
  | none => exact h z
  | some x => exact (pivot_preserves D T a x b h (D z)).trans (h z)

/-- Theorem 11.7, step 5. During any suffix of the finite computation,
an earlier row b retains its correct value for consistent systems. -/
theorem preserve_suffix (rows : List (Y →ₗ[k] k))
    (h : ∀ z, a (D (T (D z))) = a (D z)) (z : X) :
    a (D (rows.foldl (fun t b => advance D t cols b) T (D z))) = a (D z) := by
  induction rows generalizing T with
  | nil => exact h z
  | cons b rows ih => exact ih _ (advance_preserves D T cols b a h)

/-- All rows in the finite list become correct on the image of D, even
if the initial right hand side transformation is arbitrary. -/
theorem solve_rows (span : Submodule.span k {x | x ∈ cols} = ⊤)
    (rows : List (Y →ₗ[k] k)) (ha : a ∈ rows) (z : X) :
    a (D (rows.foldl (fun t b => advance D t cols b) T (D z))) = a (D z) := by
  induction rows generalizing T with
  | nil => exact False.elim (List.not_mem_nil ha)
  | cons b rows ih =>
    rcases List.mem_cons.mp ha with rfl | ha
    · exact preserve_suffix D _ cols _ rows (advance_solves D T cols a span) z
    · exact ih _ ha

end SHIGURE.Ariadne.Eliminate
