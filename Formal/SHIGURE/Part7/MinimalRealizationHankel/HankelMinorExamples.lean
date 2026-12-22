import Formal.SHIGURE.Part7.MinimalRealizationHankel.HankelMinors
import Mathlib.Algebra.Field.ZMod

/-!
# The two-port diagonal table in Theorem 23.10

The two matrices used in the independence example are rank-one
projectors over any nonzero ring. Each has a unit minor of order one,
while the test at order zero fails. A second example retains a nonzero
square-zero entry over the integers modulo four.

## Implementation notes

Each projector factors through a single coordinate. The upper
determinantal equations follow from the multiplication inequality
for ideals of minors. No reduction of the coefficient ring is used.
-/

namespace SHIGURE.MinimalScheme.HankelChart

open SHIGURE.Fitting

noncomputable section

variable (R : Type*) [CommRing R]

/-- The inclusion of the selected coordinate into the two output coordinates. -/
def outputAxis (i : Fin 2) : Matrix (Fin 2) (Fin 1) R :=
  Matrix.of fun j _ => if j = i then 1 else 0

/-- The projection to the selected input coordinate. -/
def inputAxis (i : Fin 2) : Matrix (Fin 1) (Fin 2) R :=
  Matrix.of fun _ j => if j = i then 1 else 0

/-- The unshifted projector has index zero, the shifted projector has index one. -/
def diagonalTable (i : Fin 2) : Matrix (Fin 2) (Fin 2) R :=
  outputAxis R i * inputAxis R i

/-- Both matrices have one diagonal entry equal to one and all other entries zero. -/
theorem diagonalTable_apply (i j k : Fin 2) :
    diagonalTable R i j k = if j = i ∧ k = i then 1 else 0 := by
  simp only [diagonalTable, Matrix.mul_apply, Fintype.sum_unique,
    outputAxis, inputAxis, Matrix.of_apply]
  split_ifs <;> simp_all

/-- Condition 1 passes at the prescribed rank one, for either projector. -/
theorem diagonal_minorRank (i : Fin 2) : MinorRank (diagonalTable R i) 1 := by
  constructor
  · apply eq_bot_iff.mpr
    refine (minors_mul_le_left (outputAxis R i) (inputAxis R i) 2).trans ?_
    exact le_of_eq (minors_eq_bot _ (by right; simp))
  · apply (Ideal.eq_top_iff_one _).mpr
    have h := minor_mem (diagonalTable R i) (fun _ : Fin 1 => i) (fun _ => i)
    simpa only [Matrix.det_fin_one, Matrix.submatrix_apply, diagonalTable_apply,
      and_self, if_true] using h

/-- The same nonzero candidate fails Condition 1 if assigned rank zero. -/
theorem diagonal_not_minorRank_zero [Nontrivial R] (i : Fin 2) :
    ¬ MinorRank (diagonalTable R i) 0 := by
  intro h
  exact top_ne_bot ((diagonal_minorRank R i).2.symm.trans h.1)

/-- Even though all of its larger minors vanish, the zero matrix cannot
supply a rank-one pivot over a nonzero ring. -/
theorem zero_not_minorRank_one [Nontrivial R] :
    ¬ MinorRank (0 : Matrix (Fin 2) (Fin 2) R) 1 := by
  intro h
  have eq : minors (0 : Matrix (Fin 2) (Fin 2) R) 1 = ⊥ := by
    apply eq_bot_iff.mpr
    apply minors_le
    intro i j
    rw [Matrix.det_fin_one]
    exact Ideal.zero_mem _
  exact top_ne_bot (h.2.symm.trans eq)

/-- Keep the first diagonal entry equal to one and add a second entry
whose nilpotence will be invisible on residue fields. -/
def thickenedDiagonal (z : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j => if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then z else 0

/-- The determinant itself obstructs the prescribed rank one. -/
theorem thickenedDiagonal_not_rank_one (z : R) (hn : z ≠ 0) :
    ¬ MinorRank (thickenedDiagonal R z) 1 := by
  intro h
  have hz : (thickenedDiagonal R z).det = 0 := h.higher id id
  apply hn
  simpa [Matrix.det_fin_two, thickenedDiagonal] using hz

/-- Every homomorphism into a reduced ring kills the square-zero correction
and the resulting matrix passes the rank test. -/
theorem thickenedDiagonal_reduced (z : R) (hz : z ^ 2 = 0)
    {K : Type*} [CommRing K] [IsReduced K] (φ : R →+* K) :
    MinorRank ((thickenedDiagonal R z).map φ) 1 := by
  have hφ : φ z = 0 := eq_zero_of_pow_eq_zero (n := 2) (by rw [← map_pow, hz, map_zero])
  have he : (thickenedDiagonal R z).map φ = diagonalTable K 0 := by
    ext i j
    rw [Matrix.map_apply, diagonalTable_apply, thickenedDiagonal, Matrix.of_apply]
    split_ifs <;> simp only [map_one, map_zero, hφ]
  rw [he]
  exact diagonal_minorRank K 0

/-- Over the nonreduced base modulo four the rank-one test fails, while
the same test over the residue field modulo two succeeds. -/
theorem modFour_rank_drop :
    let A := thickenedDiagonal (ZMod 4) 2
    let φ : ZMod 4 →+* ZMod 2 := ZMod.castHom (by decide : 2 ∣ 4) _
    ¬ MinorRank A 1 ∧ MinorRank (A.map φ) 1 :=
  ⟨thickenedDiagonal_not_rank_one (ZMod 4) 2 (by decide),
    thickenedDiagonal_reduced (ZMod 4) 2 (by decide) _⟩

end

end SHIGURE.MinimalScheme.HankelChart
