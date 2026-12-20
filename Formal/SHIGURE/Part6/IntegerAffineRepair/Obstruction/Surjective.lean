import Formal.SHIGURE.Part6.IntegerAffineRepair.Obstruction.Hom

/-! # Explicit representatives of the obstruction group

Theorem 21.25, surjectivity in (21.17).

## Implementation notes

Lift every residue to an integer, keep the full trailing block and
apply the inverse row operation. The section need not be additive on
the nose. Its coset is the inverse to the induced linear equivalence.
-/

namespace SHIGURE.IntegerAffineRepair.Obstruction

open Matrix Smith
variable {p q : ℕ} (D : Mat ℤ q p)

/-- A representative in the original integer coordinates of (21.14). -/
def representative (g : Gamma D) : Fin q → ℤ :=
  (integerForm D).change.left.inv *ᵥ
    assemble (rank_le_rows D) (fun i => ZMod.cast (g.1 i)) g.2

/-- Applying the computed change of rows recovers the prescribed integral
lifts and all the free coordinates. -/
theorem U_representative (g : Gamma D) :
    U D *ᵥ representative D g =
      assemble (rank_le_rows D) (fun i => ZMod.cast (g.1 i)) g.2 := by
  rw [U, representative, Matrix.mulVec_mulVec, Units.val_inv, Matrix.one_mulVec]

/-- A section of the obstruction map, valid for arbitrary rank. -/
theorem omega_representative (g : Gamma D) : omega D (representative D g) = g := by
  apply Prod.ext
  · funext i
    change torsion D _ i = _
    rw [torsion_apply, U_representative, pivot, assemble_head, ZMod.intCast_zmod_cast]
  · change suffix (rank_le_rows D) (U D *ᵥ representative D g) = g.2
    rw [U_representative, suffix_assemble]

/-- Every combination of residues and free entries is attained in (21.17). -/
theorem omega_surjective : Function.Surjective (omega D) :=
  fun g => ⟨representative D g, omega_representative D g⟩

end SHIGURE.IntegerAffineRepair.Obstruction
