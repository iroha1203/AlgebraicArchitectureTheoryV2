import Formal.SHIGURE.Part5.Arithmetic.RepairEmpty
import Formal.SHIGURE.Part6.IntegerAffineRepair.Obstruction.Modular
import Formal.SHIGURE.Part6.IntegerAffineRepair.Obstruction.Period
import Formal.SHIGURE.Part6.IntegerAffineRepair.Obstruction.PrimePowers

/-! # The empty prime test and the last case of Example 21.26

## Implementation notes

The zero matrix has modulus one. Its finite obstruction vanishes for
every right hand side, and its free obstruction alone recovers the
exact equation. This also checks empty row and column types. For the
scalar zero matrix use the same positive common period as in Example
21.26 to test the free obstruction against every fixed residue menu.
-/

namespace SHIGURE.IntegerAffineRepair.Obstruction

open Matrix Smith
variable {p q : ℕ} (D : Mat ℤ q p) (b : Fin q → ℤ)

/-- If Part V gives the empty prime test then every finite obstruction
is zero, even for right hand sides outside the rational image. -/
theorem torsion_zero_of_modulus_one (h : IntegerRegulator.modulus D = 1) :
    torsion D b = 0 := by
  have eq := modulus_smul_residues D (torsion D b)
  rwa [h, Nat.cast_one, one_smul] at eq

/-- For the zero differential, including zero rows or zero columns,
the free test forces exactly the zero right hand side. -/
theorem zero_parts (p : ℕ) :
    torsion (0 : Mat ℤ q p) b = 0 ∧ (free (0 : Mat ℤ q p) b = 0 ↔ b = 0) :=
  ⟨torsion_zero_of_modulus_one _ _ IntegerRegulator.modulus_zero,
    (feasible_iff_free_of_modulus_one _ _ IntegerRegulator.modulus_zero).symm.trans
      (IntegerRegulator.zero_has_solution_iff b)⟩

namespace Period

variable {I : Type*} [Fintype I] (d : I → ℕ) (O : ∀ i, ℤ →+ ZMod (d i))

/-- Example 21.26. Both indistinguishable inputs have zero finite
obstruction. The second has nonzero free obstruction and therefore
has no rational solution either. -/
theorem free_pair (hd : ∀ i, 0 < d i) :
    let Z : Mat ℤ 1 1 := 0
    let v : Fin 1 → ℤ := fun _ => period d
    (fun i => O i 0) = (fun i => O i (period d)) ∧
      torsion Z 0 = torsion Z v ∧ free Z 0 = 0 ∧ free Z v ≠ 0 ∧
      ¬ ∃ x, Z.map (Int.castRingHom ℚ) *ᵥ x = fun i => (v i : ℚ) := by
  intro Z v
  have hn : free Z v ≠ 0 := by
    intro e
    have hz := congrFun ((zero_parts v 1).2.mp e) 0
    exact (Int.natCast_ne_zero.mpr (period_pos d hd).ne') hz
  exact ⟨equal_readings d O, (map_zero _).trans (zero_parts v 1).1.symm,
    map_zero _, hn, (free_eq_zero_iff_rational Z v).not.mp hn⟩

end Period

end SHIGURE.IntegerAffineRepair.Obstruction
