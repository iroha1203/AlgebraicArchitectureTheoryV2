import Formal.SHIGURE.Part6.RepairObservation.Effective.Output

/-! # Evaluation on exactly the chosen entries

Proposition 21.9 and Theorem 21.25, use of a returned vector.

## Implementation notes

Ring-valued representatives can be supplied just on the selected
subtype. Padding zeroes elsewhere simplifies the description of the
matrix system. Two different paddings give the very same computation,
including the same representative when one exists.
-/

namespace SHIGURE.Correction.Effective

open Matrix Smith
universe r j
variable {R : Type r} [CommRing R] {n p q k : ℕ} {J : Type j} [LinearOrder J]

namespace Rows

variable (S : Finset J)

/-- Pad an answer vector outside the selected coordinates. -/
def pad (y : S → R) (j : J) : R := if h : j ∈ S then y ⟨j, h⟩ else 0

/-- Padding preserves every actual entry. -/
theorem pad_mem (y : S → R) (j : J) (hj : j ∈ S) : pad S y j = y ⟨j, hj⟩ := by
  rw [pad, dif_pos hj]

end Rows

namespace Data

variable [DecidableEq R]
variable (P : Data R n p q k) (σ : Strategy R) (O : Rows R J n) (S : Finset J)

/-- Changing unused answers preserves the computed representative itself. -/
theorem representative_eq_of {y z : J → R} (he : ∀ j ∈ S, y j = z j) :
    P.representative σ O S y = P.representative σ O S z := by
  have h : Rows.restrict S y = Rows.restrict S z :=
    funext fun i => he _ (S.orderEmbOfFin_mem rfl i)
  have hv : P.values O S y = P.values O S z :=
    congrArg (fun w => w - O.matrix S *ᵥ P.v₀) h
  rw [representative, representative, hv]

/-- The whole numerical output depends only on the selected replies. -/
theorem output_eq_of {y z : J → R} (he : ∀ j ∈ S, y j = z j) :
    P.output σ O S y = P.output σ O S z := by
  rw [output_eq_bind, output_eq_bind, P.representative_eq_of σ O S he]

/-- An explicitly restricted execution uses exactly the selected reply vector. -/
def onSelected (y : S → R) : Option (Fin p → R) :=
  P.output σ O S (Rows.pad S y)

/-- Restricting any vector of representatives preserves the exact output. -/
theorem onSelected_eq (y : J → R) :
    P.onSelected σ O S (fun j => y j.val) = P.output σ O S y :=
  P.output_eq_of σ O S (fun j hj => Rows.pad_mem _ _ j hj)

end Data
end SHIGURE.Correction.Effective
