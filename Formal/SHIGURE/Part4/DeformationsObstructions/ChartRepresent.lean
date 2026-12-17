import Formal.SHIGURE.Part4.DeformationsObstructions.ChartModels

/-! # The relative chart represents actual operations before passing to isomorphism -/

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

/-- This representation retains each operation with the given frame. In
particular no vertex reidentifications have been divided out. -/
def represent (v : c.Valid) : (c.Ring →ₐ[S] T) ≃ c.Models T where
  toFun := c.model T v
  invFun := c.realizeModel T v
  left_inv f := by
    have e : (c.realizeModel T v (c.model T v f)).comp c.project = f.comp c.project := by
      rw [realizeModel_comp]
      exact (c.ambientEquiv T).symm_apply_apply (f.comp c.project)
    apply AlgHom.ext
    intro x
    obtain ⟨z,rfl⟩ := Ideal.Quotient.mkₐ_surjective S c.relations x
    exact DFunLike.congr_fun e z
  right_inv g := by
    apply Subtype.ext
    change c.ambientEquiv T ((c.realizeModel T v g).comp c.project) = g.val
    rw [realizeModel_comp,atFamily,Equiv.apply_symm_apply]

variable {T} {D : Type u} [CommRing D] [Algebra k D] [Algebra S D]
  [IsScalarTower k S D] (f : T →ₐ[S] D)

/-- On every edge the represented maps have the correct translation
after any change of test algebra. -/
theorem represent_map (v : c.Valid) (g : c.Ring →ₐ[S] T) :
    (Change.ofLinear P (f.restrictScalars k).toLinearMap).edges
      (P.values T (c.represent T v g).val.val) =
    P.values D (c.represent D v (f.comp g)).val.val :=
  c.ambient_map f (g.comp c.project)

end Constants
end Core

end SHIGURE.AffineReduction
