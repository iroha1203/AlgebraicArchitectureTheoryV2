import Formal.SHIGURE.Part4.DeformationsObstructions.PatchGenerators
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! # Columns of the relation matrix in Theorem 12.21(3) -/

noncomputable section
namespace SHIGURE.SmoothPatch
universe u v w t r z
open MvPolynomial Matrix Algebra Extension
open scoped Ideal.Quotient
variable {B : Type u} [CommRing B] {V : Type v} {n : ℕ} (F : Fin n → MvPolynomial V B)

variable [Fintype V]

/-- The cotangent space of the ambient polynomial ring in its coordinate basis. -/
def frame : (generators F).toExtension.CotangentSpace ≃ₗ[Base F] (V → Base F) :=
  (generators F).cotangentSpaceBasis.equivFun

/-- The ambient coordinate basis goes to single-coordinate vectors. -/
theorem frame_basis [DecidableEq V] (i : V) :
    frame F ((generators F).cotangentSpaceBasis i) = Pi.single i 1 := by
  funext j
  rw [frame,Module.Basis.equivFun_self,Pi.single_apply]
  split_ifs <;> first | rfl | grind

/-- The column of the differential for a specified relation. -/
theorem column (i : Fin n) (j : V) :
    frame F ((generators F).toExtension.cotangentComplex (relation F i)) j =
      full F (coords F) i j := by
  rw [frame,Module.Basis.equivFun_apply,relation_eq,Extension.cotangentComplex_mk,
    Generators.cotangentSpaceBasis_repr_one_tmul,full_apply]
  rfl

/-- The matrix has one column per relation and one row per variable. -/
theorem matrix (a : Fin n → Base F) :
    frame F ((generators F).toExtension.cotangentComplex
      (Fintype.linearCombination (Base F) (relation F) a)) =
      (full F (coords F)).transpose.mulVecLin a := by
  funext j
  rw [Fintype.linearCombination_apply,map_sum,map_sum,Finset.sum_apply,
    Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,map_smul,Pi.smul_apply,column,smul_eq_mul,mul_comm]
  rfl

end SHIGURE.SmoothPatch
