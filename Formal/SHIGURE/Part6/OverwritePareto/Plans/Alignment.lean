import Formal.SHIGURE.Part6.OverwritePareto.Network.Matrix
import Formal.SHIGURE.Part6.OverwritePareto.Network.Translation
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! # Checking face slopes before searching for overwrites

## Implementation notes

The linear parts on each face are usually given to agree as part
of Construction 21.27. They can also be checked on the supplied
coordinate table. Even a zero-dimensional state space needs no
separate list of faces, as there is then no output entry to test.
Any failure excludes every possible replacement by translations.
-/

namespace SHIGURE.Ariadne.Network.Primitives

open SHIGURE.Ariadne.Overwrite Matrix
universe u w t r s
variable {R : Type u} [CommRing R] {n d m : ℕ}
  {V : Type w} [Quiver.{t} V] {W : Cells.{w,t,r,s} V}
  (D : Primitives R (Fin n → R) (Fin d → R) W)
  (rows : Fin m ≃ W.F × Fin d)

/-- Compute a linear part on each basis column and compare each output
coordinate in the order used for the replacement matrices. -/
def checkSlopes [DecidableEq R] : Bool :=
  decide (∀ (i : Fin m) (j : Fin d),
    linearPart D.M (W.left (rows i).1) (Pi.single j 1) (rows i).2 =
      linearPart D.M (W.right (rows i).1) (Pi.single j 1) (rows i).2)

/-- The test checks an equality of linear equivalences on every face. -/
theorem checkSlopes_iff [DecidableEq R] :
    D.checkSlopes rows = true ↔
      ∀ f, linearPart D.M (W.left f) = linearPart D.M (W.right f) := by
  rw [checkSlopes, decide_eq_true_eq]
  constructor
  · intro h f
    let l := (linearPart D.M (W.left f)).toLinearMap
    let r := (linearPart D.M (W.right f)).toLinearMap
    have hm : LinearMap.toMatrix' l = LinearMap.toMatrix' r := by
      ext i j
      have e := h (rows.symm (f,i)) j
      rw [Equiv.apply_symm_apply] at e
      exact e
    exact LinearEquiv.toLinearMap_injective (LinearMap.toMatrix'.injective hm)
  · intro h i j
    rw [h]

/-- A failed slope test rules out even a replacement tailored to the
entire input, before considering any observations. -/
theorem checkSlopes_failure [DecidableEq (Edge V)] [DecidableEq R] (h : D.checkSlopes rows ≠ true)
    (K : Finset (Edge V)) (v : Fin n → R) :
    ¬ ∃ a, D.Laws K a v := by
  rintro ⟨a, ha⟩
  exact h ((D.checkSlopes_iff rows).mpr (D.alignment_of_laws K a v ha))

end SHIGURE.Ariadne.Network.Primitives
