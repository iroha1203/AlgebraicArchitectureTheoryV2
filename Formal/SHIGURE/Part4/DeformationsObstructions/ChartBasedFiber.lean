import Formal.SHIGURE.Part4.DeformationsObstructions.ChartBased
import Formal.SHIGURE.Part4.DeformationsObstructions.ChartPointZero
import Formal.SHIGURE.Part4.DeformationsObstructions.ChartFixedPoint

/-! # The actual point fiber over the fixed coefficient ring -/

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
open Constants
namespace Source
variable {P π K} {a : (P.extend B).C2 K} (src : P.Source π K a)
  [Finite (Edge V)] [Finite K.F] [∀ x, Module.Free k (P.A x)] [∀ x, Module.Finite k (P.A x)]

/-- Specializing the universal constants at the chosen point gives
the original fixed edge and comparison coefficients. -/
theorem fixed_value (v : (src.constants L).Valid) :
    letI := ((src.constants L).point v).toRingHom.toAlgebra
    (universal P K L).over B = src.constants L :=
  (src.constants L).recover v

/-- The strict fiber of the relative chart, equipped with the actual
algebra structures of the two rings. -/
def fixedPoints (v : (src.constants L).Valid) :
    let x := (src.constants L).point v
    letI := x.toRingHom.toAlgebra
    letI := (π.comp x).toRingHom.toAlgebra
    let f := Chart.based π x
    FamilyLift.Points f ((universal P K L).represent R (universal_valid P K L))
      (Comparison.original f src (src.fixed_value L v)) ≃ src.Actual L Set.univ := by
  let x := (src.constants L).point v
  letI := x.toRingHom.toAlgebra
  letI := (π.comp x).toRingHom.toAlgebra
  exact Comparison.points (Chart.based π x) src (src.fixed_value L v) (universal_valid P K L)

end Source
end Core

end SHIGURE.AffineReduction
