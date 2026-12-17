import Formal.SHIGURE.Part4.DeformationsObstructions.ThickComplex

/-! # The three lower cohomology groups of the deformation complex (Section 12.4) -/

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

/-- Degree minus one consists of vertex stabilizers. -/
def minusOne : (P.deformation K L S e).homology (-1) ≃+ P.stabilizer K L S :=
  (shiftedH (P.cellular K L S e) 0 (-1) rfl).trans
    (Four.zeroCohomologyEquiv (P.r0 K L S).toAddMonoidHom (P.r1 K L S).toAddMonoidHom
    (P.r2 K L).toAddMonoidHom (P.r1_r0 K L S e) (P.r2_r1 K L S e))

/-- Degree zero measures closed edge changes modulo vertex changes. -/
def degreeZero : (P.deformation K L S e).homology 0 ≃+ P.changes K L S e :=
  (shiftedH (P.cellular K L S e) 1 0 rfl).trans
    (Four.firstCohomologyEquiv (P.r0 K L S).toAddMonoidHom (P.r1 K L S).toAddMonoidHom
    (P.r2 K L).toAddMonoidHom (P.r1_r0 K L S e) (P.r2_r1 K L S e))

/-- Degree one measures closed face discrepancies modulo edge changes. -/
def degreeOne : (P.deformation K L S e).homology 1 ≃+ P.obstructions K L S e :=
  (shiftedH (P.cellular K L S e) 2 1 rfl).trans
    (Four.secondCohomologyEquiv (P.r0 K L S).toAddMonoidHom (P.r1 K L S).toAddMonoidHom
    (P.r2 K L).toAddMonoidHom (P.r1_r0 K L S e) (P.r2_r1 K L S e))

end Core

end SHIGURE.AffineReduction
