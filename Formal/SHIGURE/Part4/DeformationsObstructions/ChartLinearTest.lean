import Formal.SHIGURE.Part4.DeformationsObstructions.ChartLinearFace
import Formal.SHIGURE.Part4.DeformationsObstructions.ChartInverse
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickCellTest
import Mathlib.Data.ZMod.Basic

/-! # A linear face that appears only after a change of scalars (Section 12.4) -/

noncomputable section
namespace SHIGURE.AffineReduction
open TensorProduct
universe u v w t
open Ariadne Quiver
namespace Test

/-- The vertex module is the free module of rank one. -/
local instance chartFree : ∀ x, Module.Free ℤ (signs.A x) :=
  fun _ => inferInstanceAs (Module.Free ℤ ℤ)

/-- In particular this module is finite. -/
local instance chartFinite : ∀ x, Module.Finite ℤ (signs.A x) :=
  fun _ => inferInstanceAs (Module.Finite ℤ ℤ)

/-- The discrepancy of the negation loop is killed by reduction modulo two. -/
theorem binary_aligned : (signs.extend (ZMod 2)).Aligned (compareWith .nil) := by
  rw [Core.aligned_iff]
  intro i a
  change (LinearEquiv.neg ℤ (M := ℤ)).baseChange ℤ (ZMod 2) ℤ ℤ
    ((LinearEquiv.refl ℤ ℤ).baseChange ℤ (ZMod 2) ℤ ℤ
      ((1 : ZMod 2) ⊗ₜ[ℤ] (a : ℤ))) = (1 : ZMod 2) ⊗ₜ[ℤ] (a : ℤ)
  rw [LinearEquiv.baseChange_tmul,LinearEquiv.baseChange_tmul]
  change (1 : ZMod 2) ⊗ₜ[ℤ] (-(a : ℤ)) = _
  rw [tmul_neg,← neg_tmul,show -(1 : ZMod 2) = 1 by decide]

/-- The coordinate test is positive here although the original
face over the integers fails. -/
theorem after_reduction :
    (∀ i a j, signs.linearEntry (compareWith .nil) (ZMod 2) i a j = 0) ∧
      ¬ signs.Aligned (compareWith .nil) :=
  ⟨(signs.linear_iff _ _).mp binary_aligned,linear_fails⟩

/-- In contrast, the inverse determinant survives even this change of scalars. -/
theorem inverse_survives :
    let ρ := signs.ρ ⟨(),(),true⟩
    algebraMap ℤ (ZMod 2) (Chart.determinant ρ) *
      algebraMap ℤ (ZMod 2) (Chart.inverse ρ) = 1 :=
  Chart.mapped_inverse _ _

end Test

end SHIGURE.AffineReduction
