import Formal.SHIGURE.Part4.DeformationsObstructions.ThickRelativeMaps
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickShift

/-! # The four-term affine complex and its deformation grading (Section 12.4) -/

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
variable (L : Layout K) (S : Set L.Candidate)

variable (e : P.Aligned K)

/-- The relative cell complex with the permission set in degrees zero and one. -/
def cellular := Four.bundle (P.r0 K L S).toAddMonoidHom (P.r1 K L S).toAddMonoidHom
    (P.r2 K L).toAddMonoidHom (P.r1_r0 K L S e) (P.r2_r1 K L S e)

/-- The same differential, now with the edge variables in degree zero. -/
def deformation := lowerDegrees (P.cellular K L S e)

/-- The automorphism coefficients in degree zero of the cellular complex. -/
abbrev stabilizer := (P.r0 K L S).toAddMonoidHom.ker

/-- The classes of closed changes modulo vertex identifications. -/
abbrev changes := Cohomology.GroupAt (P.r0 K L S).toAddMonoidHom
  (P.r1 K L S).toAddMonoidHom (P.r1_r0 K L S e)

/-- The obstruction group of the permitted affine problem. -/
abbrev obstructions := Cohomology.GroupAt (P.r1 K L S).toAddMonoidHom
  (P.r2 K L).toAddMonoidHom (P.r2_r1 K L S e)

end Core

end SHIGURE.AffineReduction
