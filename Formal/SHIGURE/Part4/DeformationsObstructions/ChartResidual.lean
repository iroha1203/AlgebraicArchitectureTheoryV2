import Formal.SHIGURE.Part4.DeformationsObstructions.ChartFillMap
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickFace
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickTelescope

/-! # The actual residual on the ambient relative chart -/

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
variable [∀ x, Module.Free k (P.A x)] [∀ x, Module.Finite k (P.A x)]
variable [Finite (Edge V)]

/-- All equations, including on the fixed part, computed from actual composites. -/
def polynomialDefect : (P.extend (Ambient P K L S)).C2 K :=
  P.residual K _ (c.over (Ambient P K L S)).face c.universalFamily.val

/-- A point of the ambient polynomial ring evaluates the actual universal
translations to those of the corresponding affine operations. -/
theorem eval_edges (f : Ambient P K L S →ₐ[S] T) :
    (Change.ofLinear P (f.restrictScalars k).toLinearMap).edges
        (P.values _ c.universalFamily.val) =
      P.values T (c.ambientEquiv T f).val :=
  c.ambient_map f (AlgHom.id S _)

/-- Evaluation of a face polynomial gives the actual affine discrepancy. -/
theorem eval_defect (f : Ambient P K L S →ₐ[S] T) (i : K.F) :
    (f.restrictScalars k).toLinearMap.rTensor (P.A (K.tgt i)) (c.polynomialDefect i) =
      P.residual K T (c.over T).face (c.ambientEquiv T f).val i := by
  let F := Change.ofLinear P (f.restrictScalars k).toLinearMap
  change F.atVertex _ (c.polynomialDefect i) = _
  rw [polynomialDefect,residual_eq,residual_eq,Pi.add_apply,Pi.add_apply,map_add,F.d1]
  exact congrArg₂ (· + ·) (congrFun (c.over_face f) i)
    (congrArg (fun a => (P.extend T).d1 K a i) (c.eval_edges T f))

end Constants
end Core

end SHIGURE.AffineReduction
