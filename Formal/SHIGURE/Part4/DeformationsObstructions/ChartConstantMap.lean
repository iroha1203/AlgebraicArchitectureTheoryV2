import Formal.SHIGURE.Part4.DeformationsObstructions.ChartConstants

/-! # Specialization of the fixed data of Section 12.4 -/

noncomputable section
namespace SHIGURE.AffineReduction
open TensorProduct
universe u v w t
open Ariadne Quiver
variable {k : Type u} [CommRing k] {V : Type w} [Quiver.{t} V]
namespace Core
variable (P : Core.{u,v,w,t} k V) {x y z : V}
variable {B R : Type u} [CommRing B] [CommRing R] [Algebra k B] [Algebra k R]
  (π : B →ₐ[k] R)
universe r s
variable (K : Cells.{w,t,r,s} V)
variable (L : Layout K)

namespace Constants
variable {P K L} (c : P.Constants K L B)

/-- Substitute into both the fixed edge and comparison coefficients. -/
def map : P.Constants K L R where
  edge i := (Change.ofLinear P π.toLinearMap).atVertex _ (c.edge i)
  face := (Change.ofLinear P π.toLinearMap).faces K c.face

/-- Specialization commutes with completing the fixed values by zero. -/
theorem map_pad :
    (c.map π).pad = (Change.ofLinear P π.toLinearMap).edges c.pad := by
  classical
  funext i
  by_cases h : i ∈ L.P.edges
  · rw [pad_apply _ i h,Change.edges,c.pad_apply i h]
    rfl
  · rw [pad,Change.edges,pad,dif_neg h,dif_neg h,map_zero]

/-- The affine discrepancy of a fixed face specializes componentwise. -/
theorem map_defect :
    (c.map π).defect = (Change.ofLinear P π.toLinearMap).faces K c.defect := by
  funext i
  rw [defect,map_pad,Change.faces,defect,Pi.add_apply,Pi.add_apply,map_add,Change.d1]
  rfl

/-- The comparisons on the upper and lower scripts specialize together. -/
theorem map_coherent (i : K.G) :
    (P.extend R).d2 K (c.map π).face i =
      (Change.ofLinear P π.toLinearMap).atVertex _ ((P.extend B).d2 K c.face i) :=
  ((Change.ofLinear P π.toLinearMap).d2 K c.face i).symm

end Constants
end Core

end SHIGURE.AffineReduction
