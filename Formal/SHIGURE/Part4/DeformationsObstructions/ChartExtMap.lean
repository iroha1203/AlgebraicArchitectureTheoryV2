import Formal.SHIGURE.Part4.DeformationsObstructions.ChartDescend
import Formal.SHIGURE.Part4.DeformationsObstructions.ChartExtRead

/-! # The comparison from the full cotangent complex of the relative chart -/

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
namespace Constants
variable {P K L} {S : Type u} [CommRing S] [Algebra k S]
  (c : P.Constants K L S)
  (T : Type u) [CommRing T] [Algebra k T] [Algebra S T] [IsScalarTower k S T]

variable {T} {D : Type u} [CommRing D] [Algebra k D] [Algebra S D]
  [IsScalarTower k S D] (f : T →ₐ[S] D)
namespace Comparison
variable {c} {a : (P.extend T).C2 K}
  (src : P.Source (f.restrictScalars k) K a)
  (idn : c.over T = src.constants L)
variable [∀ x, Module.Free k (P.A x)] [∀ x, Module.Finite k (P.A x)]
  [Finite (Edge V)] (v : c.Valid)
open Algebra SquareZero
variable (hp : Function.Surjective f) (sq : RingHom.ker f ^ 2 = ⊥)
  (e : (P.extend T).Aligned K)


/-- The map from Ext¹ in Theorem 12.2 to the second cohomology of the
relative cell complex with all nonfixed edge corrections allowed. -/
def extMap (idn : c.over T = src.constants L) (v : c.Valid)
    (sq : RingHom.ker f ^ 2 = ⊥) (e : (P.extend T).Aligned K) :
    Cotangent.extGroup (CommAlgCat.of S c.Ring)
        (Cotangent.coefficients (CommAlgCat.of S c.Ring) (point f src idn v) f hp) 1 →+
      (P.tensor (Kernel (f.restrictScalars k))).obstructions K L Set.univ
        (P.aligned_kernel (f.restrictScalars k) K e) := by
  let y := point f src idn v
  letI := y.toAlgebra
  letI : IsScalarTower S c.Ring D := IsScalarTower.of_algebraMap_eq' y.comp_algebraMap.symm
  exact (descend f src idn v hp sq rfl e).comp
    (Cotangent.extOne (CommAlgCat.of S c.Ring)
      (Cotangent.coefficients (CommAlgCat.of S c.Ring) y f hp)
      (quotientGenerators c.relations)).toAddMonoidHom

end Comparison
end Constants
end Core

end SHIGURE.AffineReduction
