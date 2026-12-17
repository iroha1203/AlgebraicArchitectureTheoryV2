import Formal.SHIGURE.Part4.DeformationsObstructions.ThickTensorDiff
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickRelativeTest
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickTest

/-! # Reduction modulo two can kill the endpoint difference (Section 12.4) -/

noncomputable section
namespace SHIGURE.AffineReduction
open TensorProduct
universe u v w t
open Ariadne Quiver

namespace Test
open SquareZero

/-- The affine presentation has exactly two named loops. -/
local instance finiteLoops : Finite (Edge Unit) := by
  change Finite (Σ _ : Unit, Σ _ : Unit, Bool)
  infer_instance

/-- The original integral change is permitted at full scope. -/
def integral : signs.vertices (compareWith backward) loopLayout Set.univ :=
  ⟨unitVertex,unitVertex_allowed⟩

/-- The relative differential takes a nonzero value on the negation loop. -/
theorem nontrivial_edge :
    (signs.r0 (compareWith backward) loopLayout Set.univ integral).val negativeLoop ≠ 0 :=
  unitVertex_d0.trans_ne (by decide : (2 : ℤ) ≠ 0)

/-- The same component becomes zero after coefficient extension. -/
theorem killed_edge :
    ((signs.tensor (ZMod 2)).r0 (compareWith backward) loopLayout Set.univ
      (signs.tensorVertices (compareWith backward) loopLayout (ZMod 2)
        (integral ⊗ₜ[ℤ] (1 : ZMod 2)))).val negativeLoop = 0 := by
  rw [signs.extend_r0,LinearMap.rTensor_tmul,signs.tensorEdges_pure]
  change signs.d0 unitVertex negativeLoop ⊗ₜ[ℤ] (1 : ZMod 2) = 0
  rw [unitVertex_d0]
  apply (TensorProduct.lid ℤ (ZMod 2)).injective
  rw [lid_tmul,map_zero]
  decide

end Test

end SHIGURE.AffineReduction
