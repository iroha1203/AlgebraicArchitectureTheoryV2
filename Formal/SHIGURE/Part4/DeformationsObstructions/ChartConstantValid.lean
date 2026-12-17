import Formal.SHIGURE.Part4.DeformationsObstructions.ChartConstantMap

/-! # Preservation of the fixed equations in Section 12.4 -/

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

namespace Constants
variable {P K L} (c : P.Constants K L B)

/-- An equality in each fixed coefficient is an equality of data. -/
@[ext] theorem ext {a b : P.Constants K L B}
    (e : ∀ i, a.edge i = b.edge i) (f : ∀ i, a.face i = b.face i) : a = b := by
  cases a
  cases b
  exact congrArg₂ Constants.mk (funext e) (funext f)

/-- The same data are obtained over the original ring. -/
theorem map_id : c.map (AlgHom.id k B) = c := by
  have h (x : V) (z : B ⊗[k] P.A x) : (AlgHom.id k B).toLinearMap.rTensor (P.A x) z = z := by
    induction z with
    | zero => exact map_zero _
    | tmul => rfl
    | add x y hx hy => rw [map_add,hx,hy]
  exact ext (fun i => h _ _) (fun i => h _ _)

/-- Successive substitutions specialize both families by the composite. -/
theorem map_map {D : Type u} [CommRing D] [Algebra k D] (g : R →ₐ[k] D) :
    (c.map π).map g = c.map (g.comp π) := by
  have h (x : V) (z : B ⊗[k] P.A x) :
      g.toLinearMap.rTensor (P.A x) (π.toLinearMap.rTensor (P.A x) z) =
        (g.comp π).toLinearMap.rTensor (P.A x) z := by
    induction z with
    | zero => simp only [map_zero]
    | tmul => rfl
    | add x y hx hy => rw [map_add,map_add,map_add,hx,hy]
  exact ext (fun i => h _ _) (fun i => h _ _)

variable [∀ x, Module.Free k (P.A x)] [∀ x, Module.Finite k (P.A x)]

/-- Passing from the fixed ring to any algebra preserves all the constraints. -/
theorem valid_map (h : c.Valid) : (c.map π).Valid where
  aligned := P.aligned_map π K h.aligned
  law i hi := by rw [map_defect,Change.faces_apply,h.law i hi,map_zero]
  coherent := by
    funext i
    rw [map_coherent,h.coherent,Pi.zero_apply,map_zero,Pi.zero_apply]

end Constants
end Core

end SHIGURE.AffineReduction
