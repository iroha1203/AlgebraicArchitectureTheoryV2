import Formal.SHIGURE.Part4.DeformationsObstructions.ChartFill

/-! # The ambient relative affine space of Section 12.4 -/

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

/-- Over the base of fixed data, polynomial points are exactly actual
edge families with the prescribed fixed part. -/
def ambientEquiv : (Ambient P K L S →ₐ[S] T) ≃ c.Extensions T where
  toFun f := c.operations T (fun i => f (Chart.variableAt S (Moving P K L) i))
  invFun g := Chart.substitute S (c.record T g)
  left_inv f := by
    apply Chart.determined
    intro i
    rw [Chart.substitute_apply,c.record_operations]
  right_inv g := by
    have e : (fun i => Chart.substitute S (c.record T g)
        (Chart.variableAt S (Moving P K L) i)) = c.record T g :=
      funext (Chart.substitute_apply S _)
    exact (congrArg (c.operations T) e).trans ((c.edgeEquiv T).apply_symm_apply g)

/-- The family with one variable per unfixed translation coordinate. -/
def universalFamily : c.Extensions (Ambient P K L S) :=
  c.operations _ (Chart.variableAt S (Moving P K L))

/-- The ambient map corresponding to a specified edge family. -/
def atFamily (g : c.Extensions T) : Ambient P K L S →ₐ[S] T :=
  (c.ambientEquiv T).symm g

/-- Each coordinate of the chosen operations is recovered exactly. -/
theorem atFamily_apply (g : c.Extensions T) (i : Moving P K L) :
    c.atFamily T g (Chart.variableAt S (Moving P K L) i) = c.record T g i :=
  Chart.substitute_apply S (c.record T g) i

end Constants
end Core

end SHIGURE.AffineReduction
