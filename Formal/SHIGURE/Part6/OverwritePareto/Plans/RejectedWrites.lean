import Formal.SHIGURE.Part6.OverwritePareto.Plans.PhysicalFailure
import Formal.SHIGURE.Part6.OverwritePareto.Plans.PhysicalField
import Formal.SHIGURE.Part6.OverwritePareto.Plans.PhysicalInteger
import Formal.SHIGURE.Part6.OverwritePareto.Plans.Rejection

/-! # Failed observations on the actual overwrite network

## Implementation notes

Give the column table used in the search even when inspecting a
shorter schedule. The procedure reconstructs two concrete inputs
without receiving a solution of the known equations. The conclusion
uses the original operations and the actual values read by the queries.
-/

namespace SHIGURE.Ariadne.Network.Primitives

open SHIGURE.Ariadne.Overwrite SHIGURE.Overwrite.Pareto Matrix Correction.Effective LocalVisibility.Affine
universe u w t r s
variable {n d m : ℕ} {V : Type w} [Quiver.{t} V] {W : Cells.{w,t,r,s} V}
  [DecidableEq (Edge V)] {S B : Type*} [LinearOrder B] (K : S → Finset (Edge V))
  (key : Edge V ↪ B) (rows : Fin m ≃ W.F × Fin d)
  {J : Type*} [DecidableEq J] {l k : ℕ}

section Field

variable {R : Type u} [Field R] (D : Primitives R (Fin n → R) (Fin d → R) W)
  (L : Smith.System R l n k) (A : Matrix J (Fin n) R)
  (cols : List J) (cover : ∀ j, j ∈ cols) (zero : ∀ x : R, Decidable (x = 0))

/-- Theorem 21.34. The exact linear observations at the two returned
inputs agree, yet no common overwritten operation is possible. -/
theorem fieldWrites_rejected (s : S) (js : List J)
    (h : D.fieldWrites K key rows L A cols cover zero s js = none) :
    letI := eqOfZeroTest zero
    letI := tableOrder cols cover
    ∃ x y, D.failedWrites K key rows L (Smith.fieldStrategy R) (linearRows A) s js =
        some (x, y) ∧
      x ∈ domain L ∧ y ∈ domain L ∧ (∀ j ∈ js, (A *ᵥ x) j = (A *ᵥ y) j) ∧
      ¬ ∃ z, D.Writes (K s) x z ∧ D.Writes (K s) y z := by
  letI := eqOfZeroTest zero
  letI := tableOrder cols cover
  obtain ⟨align, bad⟩ := (D.fieldWrites_reject_iff K key rows L A cols cover zero s js).mp h
  obtain ⟨x, y, pair, hx, hy, same, no⟩ :=
    (fieldSolver_reject_iff L _ _ _ A s js).mp bad
  exact ⟨x, y, pair, hx, hy, same, D.no_common_written K key rows s align no⟩

end Field

variable (D : Primitives ℤ (Fin n → ℤ) (Fin d → ℤ) W)
  (L : Smith.System ℤ l n k) (O : Rows ℤ J n) (cols : List J) (cover : ∀ j, j ∈ cols)

/-- Theorem 21.34. The failure pair on the original integer lattice
agrees at every selected exact and residue question. -/
theorem integerWrites_rejected (s : S) (js : List J)
    (h : D.integerWrites K key rows L O cols cover s js = none) :
    letI := tableOrder cols cover
    ∃ x y, D.failedWrites K key rows L Smith.integerStrategy O s js = some (x, y) ∧
      x ∈ domain L ∧ y ∈ domain L ∧ (∀ j ∈ js, O.ask j x = O.ask j y) ∧
      ¬ ∃ z, D.Writes (K s) x z ∧ D.Writes (K s) y z := by
  letI := tableOrder cols cover
  obtain ⟨align, bad⟩ := (D.integerWrites_reject_iff K key rows L O cols cover s js).mp h
  obtain ⟨x, y, pair, hx, hy, same, no⟩ :=
    (integerSolver_reject_iff L _ _ _ O s js).mp bad
  exact ⟨x, y, pair, hx, hy, same, D.no_common_written K key rows s align no⟩

end SHIGURE.Ariadne.Network.Primitives
