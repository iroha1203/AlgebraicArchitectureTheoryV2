import Formal.SHIGURE.Part4.DeformationsObstructions.ChartIdealCycle
import Formal.SHIGURE.Part4.DeformationsObstructions.ChartRepresentTest

/-! # An ideal cochain detected by the actual two-loop operations -/

noncomputable section
namespace SHIGURE.AffineReduction
open TensorProduct
universe u v w t
open Ariadne Quiver
namespace Test
namespace MovingChart

attribute [local instance] loopsFinite free finite

/-- If all the universal equations vanished, the concrete incompatible
loop family would be a point. -/
theorem nonzero_polynomial : fixed.polynomialDefect ≠ 0 := by
  intro h
  apply fails
  rw [Core.Constants.relations,Ideal.span_le]
  rintro _ ⟨i,rfl⟩
  rw [Core.Constants.formula,h,Pi.zero_apply,map_zero,Pi.zero_apply]
  exact zero_mem _

/-- The identity on the ideal detects a nonzero relative cocycle. -/
theorem detected :
    fixed.toCycles (valid fixed) (LinearMap.id : fixed.relations →ₗ[ℤ] fixed.relations) ≠ 0 := by
  intro h
  have z : fixed.idealFaces (valid fixed) = 0 := by
    funext i
    have e := congrArg (fun y => y.val.val i) h
    dsimp only at e
    rw [Core.Constants.toCycles_apply,LinearMap.lTensor_id] at e
    exact e
  apply nonzero_polynomial
  rw [← fixed.recover_faces (valid fixed),z]
  funext i
  rw [Core.Change.faces_apply,Pi.zero_apply,map_zero,Pi.zero_apply]

/-- On the same equations the zero functional gives zero. -/
theorem erased :
    fixed.toCycles (valid fixed) (0 : fixed.relations →ₗ[ℤ] fixed.relations) = 0 :=
  map_zero _

end MovingChart
end Test

end SHIGURE.AffineReduction
