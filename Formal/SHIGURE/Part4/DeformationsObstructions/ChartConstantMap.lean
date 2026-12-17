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

universe a b
namespace Change
variable {P} {D : Type a} [CommRing D] {Q : Core.{a,b,w,t} D V} (F : Change P Q)

/-- Read the image of one edge without expanding the comparison. -/
theorem edges_apply (h : P.Values) (e : Edge V) :
    F.edges h e = F.atVertex e.2.1 (h e) := rfl

/-- Read the image of one face in the target vertex. -/
theorem faces_apply (z : P.C2 K) (i : K.F) :
    F.faces K z i = F.atVertex (K.tgt i) (z i) := rfl

end Change

namespace Constants
variable {P K L} (c : P.Constants K L B)

/-- The completion vanishes away from the prescribed edges. -/
theorem pad_apply_of_notMem (e : Edge V) (h : e ∉ L.P.edges) : c.pad e = 0 := by
  classical
  exact dif_neg h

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
  · rw [pad_apply _ i h,Change.edges_apply,c.pad_apply i h]
    rfl
  · rw [pad_apply_of_notMem _ i h,Change.edges_apply,c.pad_apply_of_notMem i h,map_zero]

/-- The affine discrepancy of a fixed face specializes componentwise. -/
theorem map_defect :
    (c.map π).defect = (Change.ofLinear P π.toLinearMap).faces K c.defect := by
  funext i
  rw [defect,map_pad,Change.faces_apply,defect,Pi.add_apply,Pi.add_apply,map_add,Change.d1]
  rfl

/-- The comparisons on the upper and lower scripts specialize together. -/
theorem map_coherent (i : K.G) :
    (P.extend R).d2 K (c.map π).face i =
      (Change.ofLinear P π.toLinearMap).atVertex _ ((P.extend B).d2 K c.face i) :=
  ((Change.ofLinear P π.toLinearMap).d2 K c.face i).symm

end Constants
end Core

end SHIGURE.AffineReduction
