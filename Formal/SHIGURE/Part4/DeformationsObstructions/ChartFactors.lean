import Formal.SHIGURE.Part4.DeformationsObstructions.ChartChange

/-! # Changing the tensor order for the relations in Section 12.4 -/

noncomputable section
namespace SHIGURE.AffineReduction
open TensorProduct
universe u v w t
open Ariadne Quiver
universe a b r s
variable {k : Type u} [CommRing k] {T : Type a} [CommRing T]
  {V : Type w} [Quiver.{t} V]
namespace Core

variable (P : Core.{u,v,w,t} k V) {B : Type u} [CommRing B] [Algebra k B]
  {N : Type a} [AddCommGroup N] [Module k N]
  {D : Type b} [AddCommGroup D] [Module k D]

namespace Change

/-- A map out of a coefficient module acts with coefficients on the right. -/
def onModule (f : N →ₗ[k] D) : Change (P.tensor N) (P.tensor D) where
  atVertex x := (f.lTensor (P.A x)).toAddMonoidHom
  natural e z := by
    change f.lTensor _ (((P.ρ e).rTensor N) z) = ((P.ρ e).rTensor D) (f.lTensor _ z)
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add,hx,hy]
    | tmul x y => rfl

/-- Read a scalar-first vector by a module map, in the order used by
the coefficient complex. This also applies to derivations. -/
def evaluate (f : B →ₗ[k] N) : Change (P.extend B) (P.tensor N) where
  atVertex x := ((TensorProduct.comm k N (P.A x)).toLinearMap.comp
    (f.rTensor (P.A x))).toAddMonoidHom
  natural e z := by
    let g (x : V) := (TensorProduct.comm k N (P.A x)).toLinearMap.comp (f.rTensor (P.A x))
    change g _ (((P.ρ e).baseChange k B _ _) z) = ((P.ρ e).rTensor N) (g _ z)
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add,hx,hy]
    | tmul x y => rfl

/-- Include e.g. an ideal or an infinitesimal module in the original ring. -/
def realize (f : N →ₗ[k] B) : Change (P.tensor N) (P.extend B) where
  atVertex x := ((f.rTensor (P.A x)).comp
    (TensorProduct.comm k (P.A x) N).toLinearMap).toAddMonoidHom
  natural e z := by
    let g (x : V) := (f.rTensor (P.A x)).comp (TensorProduct.comm k (P.A x) N).toLinearMap
    change g _ (((P.ρ e).rTensor N) z) = ((P.ρ e).baseChange k B _ _) (g _ z)
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add,hx,hy]
    | tmul x y => rfl

end Change
end Core

end SHIGURE.AffineReduction
