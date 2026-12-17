import Formal.SHIGURE.Part4.DeformationsObstructions.ChartDerivation
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickComplex

/-! # Descent to the quotient by ambient derivations in Section 12.4 -/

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
variable [Algebra c.Ring D] [IsScalarTower S c.Ring D]
  (hp : Function.Surjective f) (sq : RingHom.ker f ^ 2 = ⊥)
  (p : IsScalarTower.toAlgHom S c.Ring D = point f src idn v)
variable (e : (P.extend T).Aligned K)


/-- The conormal comparison on obstruction classes. Its values in relative
cell cohomology are independent of all representatives. -/
def descend (sq : RingHom.ker f ^ 2 = ⊥)
    (p : IsScalarTower.toAlgHom S c.Ring D = point f src idn v)
    (e : (P.extend T).Aligned K) :
    Conormal.Obstruction (quotientGenerators c.relations).toExtension
        (Extension.ofSurjective f hp).Cotangent →+
      (P.tensor (Kernel (f.restrictScalars k))).obstructions K L Set.univ
        (P.aligned_kernel (f.restrictScalars k) K e) := by
  let Q := P.tensor (Kernel (f.restrictScalars k))
  let d := Q.r1 K L Set.univ
  let b := Q.r2 K L
  let z := Q.r2_r1 K L Set.univ (P.aligned_kernel (f.restrictScalars k) K e)
  refine QuotientAddGroup.lift (LinearMap.range (Conormal.dual
    (quotientGenerators c.relations).toExtension
    (Extension.ofSurjective f hp).Cotangent)).toAddSubgroup
    ((Cohomology.cls d.toAddMonoidHom b.toAddMonoidHom z).comp (c.conormal f hp v sq)) ?_
  rintro _ ⟨t,rfl⟩
  obtain ⟨u,hu⟩ := coboundary f src idn v hp sq p t
  exact (Cohomology.zero_iff _ _ _ _).mpr ⟨u,hu.symm⟩

/-- On a representative the comparison takes precisely the class of the
relative cycle of its values. -/
theorem descend_apply (g : (quotientGenerators c.relations).toExtension.Cotangent →ₗ[c.Ring]
    (Extension.ofSurjective f hp).Cotangent) :
    descend f src idn v hp sq p e (Conormal.obstruction
      (quotientGenerators c.relations).toExtension (Extension.ofSurjective f hp).Cotangent g) =
      Cohomology.cls _ _ ((P.tensor (Kernel (f.restrictScalars k))).r2_r1 K L Set.univ
        (P.aligned_kernel (f.restrictScalars k) K e)) (c.conormal f hp v sq g) := rfl

end Comparison
end Constants
end Core

end SHIGURE.AffineReduction
