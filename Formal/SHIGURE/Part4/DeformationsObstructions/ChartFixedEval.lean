import Formal.SHIGURE.Part4.DeformationsObstructions.ChartFixedRead

/-! # Evaluation of the fixed variables of Section 12.4 -/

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
variable [Finite (Edge V)] [Finite K.F] [∀ x, Module.Free k (P.A x)]
  [∀ x, Module.Finite k (P.A x)]
  (T : Type u) [CommRing T] [Algebra k T]

/-- Before imposing relations the independent variables represent
all fixed translations, whether consistent or not. -/
def rawEquiv : (FreeRing P K L →ₐ[k] T) ≃ P.Constants K L T where
  toFun f := (generic P K L).map f
  invFun c := Chart.substitute k (coordinates P K L T c)
  left_inv f := by
    apply Chart.determined
    intro i
    rw [Chart.substitute_apply,coordinate_generic]
  right_inv c := by
    apply (coordinates P K L T).injective
    funext i
    rw [coordinate_generic,Chart.substitute_apply]

end Constants
end Core

end SHIGURE.AffineReduction
