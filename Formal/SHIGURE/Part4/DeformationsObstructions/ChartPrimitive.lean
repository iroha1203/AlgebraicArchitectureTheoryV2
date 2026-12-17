import Formal.SHIGURE.Part4.DeformationsObstructions.ChartConormalCycle
import Formal.SHIGURE.Part4.DeformationsObstructions.ChartPresentationLift
import Formal.SHIGURE.Part4.DeformationsObstructions.ChartDisplacement
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickEquation

/-! # The primitive residual equals the specified affine defect -/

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


/-- Section 12.4 for an arbitrary ambient lift F. The condition p identifies
the algebra structure with the specified point of Theorem 12.2. Its
square-zero hypothesis sq identifies conormal values with kernel elements.
The result is the original defect plus the differential of the displacement. -/
theorem translated
    (F : (quotientGenerators c.relations).toExtension.Hom (Extension.ofSurjective f hp)) :
    (c.conormal f hp v sq (Extension.Cotangent.map F)).val.val =
    src.defect + (P.tensor (Kernel (f.restrictScalars k))).d1 K
      (displacement f src idn v F.toAlgHom (lift_over f src idn v hp p F)).val := by
  funext i
  apply faithful (f.restrictScalars k) (P.A (K.tgt i))
  rw [conormal_value,← src.change_residual,displaced,congrArg Constants.face idn]
  rfl

/-- Section 12.4 for the reference lift in the square-zero extension sq.
At the specified point p of Theorem 12.2 this representative gives the
original defect with its positive sign. -/
theorem primitive :
    (c.conormal f hp v sq (Extension.Cotangent.map
      (presentationLift f src idn v hp p))).val.val = src.defect := by
  funext i
  apply faithful (f.restrictScalars k) (P.A (K.tgt i))
  rw [conormal_value,src.defect_apply,congrArg Constants.face idn]
  change P.residual K T a (c.ambientEquiv T (c.atFamily T (reference f src idn))).val i = _
  rw [ambientEquiv_atFamily]
  rfl

end Comparison
end Constants
end Core

end SHIGURE.AffineReduction
