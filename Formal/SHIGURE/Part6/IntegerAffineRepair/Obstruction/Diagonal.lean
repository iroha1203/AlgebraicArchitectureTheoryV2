import Formal.SHIGURE.Part6.IntegerSmithNormalForm.IntegerForm
import Formal.SHIGURE.Part6.IntegerSmithNormalForm.Solve
import Mathlib.Data.ZMod.Basic

/-! # Diagonal coordinates of integer repair obstructions

Theorem 21.25, the moduli and coordinate spaces of (21.17).

## Implementation notes

All sizes, entries and changes of basis are the results of the algorithm
of Lemma 21.24 on the original integer matrix. Its positive pivots give
the natural moduli required by `ZMod`. We retain rank-zero and full-rank
matrices by allowing empty factors on either side of the product.
-/

namespace SHIGURE.IntegerAffineRepair.Obstruction

open Matrix Smith
variable {p q : ℕ} (D : Mat ℤ q p)

/-- The computed number of nonzero diagonal entries in (21.16). -/
def rank : ℕ := (integerForm D).diag.rank

/-- The rank bounds the number of congruence tests by the number of rows. -/
theorem rank_le_rows : rank D ≤ q := (integerForm D).diag.rows

/-- The unimodular change of the right-hand side of (21.16). -/
def U : Mat ℤ q q := (integerForm D).change.left.val

/-- Position of the given nonzero diagonal entry on the row axis. -/
def pivot (i : Fin (rank D)) : Fin q := i.castLE (rank_le_rows D)

/-- The modulus for the specified torsion coordinate of (21.17). -/
def modulus (i : Fin (rank D)) : ℕ := ((integerForm D).diag.entries i).toNat

/-- The natural modulus is a positive integer, including when it is one. -/
theorem modulus_pos (i : Fin (rank D)) : 0 < modulus D i := by
  unfold modulus
  have hp := integer_positive D i
  omega

/-- The `ZMod` modulus recovers exactly the original integer pivot. -/
theorem modulus_cast (i : Fin (rank D)) :
    (modulus D i : ℤ) = (integerForm D).diag.entries i :=
  Int.toNat_of_nonneg (integer_positive D i).le

/-- The finite residue block of the obstruction group in (21.17). -/
abbrev Residues := ∀ i : Fin (rank D), ZMod (modulus D i)

/-- The obstruction group of (21.17) in finite product coordinates. -/
abbrev Gamma := Residues D × (Fin (q - rank D) → ℤ)

/-- Vanishing in an individual cyclic group is divisibility by the
positive diagonal entry in the integer reduction. -/
theorem residue_zero_iff (i : Fin (rank D)) (z : ℤ) :
    (z : ZMod (modulus D i)) = 0 ↔ (integerForm D).diag.entries i ∣ z := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd, modulus_cast]

end SHIGURE.IntegerAffineRepair.Obstruction
