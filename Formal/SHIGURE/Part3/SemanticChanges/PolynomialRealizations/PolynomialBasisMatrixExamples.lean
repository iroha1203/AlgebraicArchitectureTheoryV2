import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.PolynomialBasisFamilies
import Mathlib.LinearAlgebra.Matrix.Notation

/-! # Noncommuting rank-two basis changes and the inverse-target convention -/

namespace SHIGURE.PolynomialRealizations.PolynomialBasisMatrixExamples

/-- A nontrivial upper triangular basis and its explicit inverse. -/
def upper : Matrix.GeneralLinearGroup (Fin 2) ℤ where
  val := !![1, 1; 0, 1]
  inv := !![1, -1; 0, 1]
  val_inv := by decide
  inv_val := by decide

/-- A lower triangular basis independent of the upper triangular one. -/
def lower : Matrix.GeneralLinearGroup (Fin 2) ℤ where
  val := !![1, 0; 1, 1]
  inv := !![1, 0; -1, 1]
  val_inv := by decide
  inv_val := by decide

/-- Successive right source actions multiply in their original order. -/
theorem upper_lower_product :
    ((upper * lower : Matrix.GeneralLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) =
      !![2, 1; 1, 1] := by decide

/-- Reversing the two original bases gives a different full matrix. -/
theorem lower_upper_product :
    ((lower * upper : Matrix.GeneralLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) =
      !![1, 1; 1, 2] := by decide

/-- Hence a left-action convention cannot replace the required right action. -/
theorem bases_do_not_commute : upper * lower ≠ lower * upper := by
  intro h
  have hx := congrArg (fun g : Matrix.GeneralLinearGroup (Fin 2) ℤ => g 0 0) h
  exact (by decide : (2 : ℤ) ≠ 1) hx

/-- Transforming the identity state map uses the inverse target basis. -/
def correctChange : Matrix (Fin 2) (Fin 2) ℤ :=
  (lower⁻¹ : Matrix.GeneralLinearGroup (Fin 2) ℤ) *
    (1 : Matrix (Fin 2) (Fin 2) ℤ) * upper

/-- This deliberately incorrect formula multiplies by the target basis itself. -/
def wrongChange : Matrix (Fin 2) (Fin 2) ℤ :=
  (lower : Matrix (Fin 2) (Fin 2) ℤ) *
    (1 : Matrix (Fin 2) (Fin 2) ℤ) * upper

/-- The correct transformed map satisfies the original endpoint comparison square. -/
theorem correct_square :
    correctChange * (upper⁻¹ : Matrix.GeneralLinearGroup (Fin 2) ℤ) =
      (lower⁻¹ : Matrix.GeneralLinearGroup (Fin 2) ℤ) *
        (1 : Matrix (Fin 2) (Fin 2) ℤ) := by decide

/-- The alternative formula fails the same square at a concrete native entry. -/
theorem wrong_square :
    ¬ wrongChange * (upper⁻¹ : Matrix.GeneralLinearGroup (Fin 2) ℤ) =
      (lower⁻¹ : Matrix.GeneralLinearGroup (Fin 2) ℤ) *
        (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
  intro h
  have hx := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 1 0) h
  exact (by decide : (1 : ℤ) ≠ -1) hx

end SHIGURE.PolynomialRealizations.PolynomialBasisMatrixExamples
