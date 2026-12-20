import Formal.SHIGURE.Part6.IntegerAffineRepair.Obstruction.Parity
import Formal.SHIGURE.Part6.IntegerAffineRepair.Obstruction.Torsion

/-! # Finite residue feasibility with a nontrivial free cokernel

Example 21.26, the input family in the second case.

## Implementation notes

The input matrix makes the first row vary freely and fixes the second
row at zero. We evaluate the cokernel isomorphism on this actual affine
family to distinguish vanishing along the family from vanishing on the
whole group.
-/

namespace SHIGURE.IntegerAffineRepair.Obstruction.Torsion

open Matrix Smith

/-- The specified input matrix with one parameter. -/
def B : Mat ℤ 2 1 := Matrix.of fun i _ => if i = 0 then 1 else 0

/-- The right-hand side of (21.14) with zero offset. -/
def rhs (v : ℤ) : Fin 2 → ℤ := 0 + B *ᵥ (fun _ => v)

/-- Its coordinates are precisely `(v, 0)`. -/
theorem rhs_apply (v : ℤ) (i : Fin 2) : rhs v i = if i = 0 then v else 0 := by
  by_cases hi : i = 0 <;> simp [rhs, B, Matrix.mulVec, dotProduct, hi]

/-- The observed parity and the zero free entry are the two coordinates
of the actual cokernel class at every input. -/
theorem split_rhs (v : ℤ) :
    split (Submodule.Quotient.mk (rhs v)) = (Parity.read v, 0) := by
  rw [split_mk, rhs_apply, rhs_apply]
  rfl

/-- The free factor is nonzero on the cokernel but the input family
never moves in that factor. -/
theorem free_vanishes :
    (∃ c, (split c).2 ≠ 0) ∧ ∀ v, (split (Submodule.Quotient.mk (rhs v))).2 = 0 :=
  ⟨free_nonzero, fun v => congrArg Prod.snd (split_rhs v)⟩

/-- Evenness of the input is the only test left on this family. -/
theorem feasible_rhs_iff (v : ℤ) :
    (∃ h, D *ᵥ h = rhs v) ↔ Parity.read v = 0 := by
  rw [feasible_iff, rhs_apply, rhs_apply]
  exact and_iff_left rfl

/-- Example 21.26. A single residue observation determines feasibility
even though the correction cokernel has a free summand. -/
theorem residue_sufficient :
    Query.Sufficient Parity.read (fun v => ∃ h, D *ᵥ h = rhs v) := by
  intro v w he
  apply propext
  dsimp only
  rw [feasible_rhs_iff, feasible_rhs_iff, he]

/-- Both decisions occur among the inputs in this family. -/
theorem positive_negative :
    (∃ h, D *ᵥ h = rhs 2) ∧ ¬ ∃ h, D *ᵥ h = rhs 1 := by
  rw [feasible_rhs_iff, feasible_rhs_iff, Parity.read_zero_iff, Parity.read_zero_iff]
  refine ⟨⟨1, by decide⟩, ?_⟩
  rintro ⟨h, hh⟩
  omega

end SHIGURE.IntegerAffineRepair.Obstruction.Torsion
