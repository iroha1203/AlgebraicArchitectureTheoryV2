import Formal.SHIGURE.Part4.DeformationsObstructions.ChartFixedRing

/-! # The specified evaluation on the fixed coefficient ring -/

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

variable {P K L} {B : Type u} [CommRing B] [Algebra k B] (c : P.Constants K L B)

/-- Relations vanish at the actual data, even when these data have
no preimage under the ground ring map. -/
theorem kills (h : c.Valid) : ideal P K L ≤ RingHom.ker ((rawEquiv P K L B).symm c) := by
  apply Ideal.span_le.mpr
  apply (vanish_iff ((rawEquiv P K L B).symm c) (generic P K L)).mpr
  change ((rawEquiv P K L B) ((rawEquiv P K L B).symm c)).Valid
  rw [Equiv.apply_symm_apply]
  exact h

/-- The ground ring map of the relative chart for the specified data. -/
def point (h : c.Valid) : FixedRing P K L →ₐ[k] B :=
  Ideal.Quotient.liftₐ (ideal P K L) ((rawEquiv P K L B).symm c) (fun _ hz => c.kills h hz)

/-- Every fixed coefficient specializes back to the given one. -/
theorem recover (h : c.Valid) : (universal P K L).map (c.point h) = c := by
  rw [universal,map_map,point,quotient,Ideal.Quotient.liftₐ_comp]
  exact (rawEquiv P K L B).apply_symm_apply c

/-- A map of the fixed ring is determined by those translations. -/
theorem unique (f g : FixedRing P K L →ₐ[k] B)
    (h : (universal P K L).map f = (universal P K L).map g) : f = g := by
  rw [universal,map_map,map_map] at h
  have e : f.comp (quotient P K L) = g.comp (quotient P K L) :=
    (rawEquiv P K L B).injective h
  apply AlgHom.ext
  intro x
  obtain ⟨z,rfl⟩ := Ideal.Quotient.mkₐ_surjective k (ideal P K L) x
  exact DFunLike.congr_fun e z

end Constants
end Core

end SHIGURE.AffineReduction
