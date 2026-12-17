import Formal.SHIGURE.Part4.DeformationsObstructions.ThickTensorVertices
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickTensorFaces
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickTensorPath
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickTensorScript
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickRelativeMaps

/-! # Coefficient comparison in all three relative differentials (Section 12.4) -/

noncomputable section
namespace SHIGURE.AffineReduction
open TensorProduct
universe u v w t
open Ariadne Quiver
variable {k : Type u} [CommRing k] {V : Type w} [Quiver.{t} V]
namespace Core
variable (P : Core.{u,v,w,t} k V) {x y z : V}
universe r s
variable (K : Cells.{w,t,r,s} V)
variable (L : Layout K)
variable (N : Type*) [AddCommGroup N] [Module k N]

/-- Tensor extension commutes with the relative differential in degree 0. -/
theorem extend_r0 [Finite V] [Finite (Edge V)]
    (x : (P.vertices K L Set.univ) ⊗[k] N) :
    (P.tensor N).r0 K L Set.univ (P.tensorVertices K L N x) =
      P.tensorEdges K L N ((P.r0 K L Set.univ).rTensor N x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add a b ha hb => rw [map_add,map_add,ha,hb,map_add,map_add]
  | tmul a m =>
    have h := funext (P.tensorVertices_pure K L N a m)
    apply Subtype.ext
    funext j
    rw [r0_val,h,LinearMap.rTensor_tmul,P.tensorEdges_pure,r0_val]
    exact P.d0_pure N a.val m j

/-- Tensor extension commutes with the relative differential in degree 1. -/
theorem extend_r1 [Finite (Edge V)] [Finite K.F]
    (x : (P.allowed K L Set.univ) ⊗[k] N) :
    (P.tensor N).r1 K L Set.univ (P.tensorEdges K L N x) =
      P.tensorFaces K L N ((P.r1 K L Set.univ).rTensor N x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add a b ha hb => rw [map_add,map_add,ha,hb,map_add,map_add]
  | tmul a m =>
    have h := funext (P.tensorEdges_pure K L N a m)
    apply Subtype.ext
    funext j
    rw [r1_val,h,LinearMap.rTensor_tmul,P.tensorFaces_pure,r1_val]
    exact P.d1_pure K N a.val m j

/-- Tensor extension commutes with the relative differential in degree 2. -/
theorem extend_r2 [Finite K.F] [Finite K.G]
    (x : (P.faces K L) ⊗[k] N) :
    (P.tensor N).r2 K L (P.tensorFaces K L N x) =
      P.tensorTriples K L N ((P.r2 K L).rTensor N x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add a b ha hb => rw [map_add,map_add,ha,hb,map_add,map_add]
  | tmul a m =>
    have h := funext (P.tensorFaces_pure K L N a m)
    apply Subtype.ext
    funext j
    rw [r2_val,h,LinearMap.rTensor_tmul,P.tensorTriples_pure,r2_val]
    exact P.d2_pure K N a.val m j

end Core

end SHIGURE.AffineReduction
