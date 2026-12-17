import Formal.SHIGURE.Part4.DeformationsObstructions.ChartLinearFace

/-! # Specializing the linear face equations of Section 12.4 -/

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

variable [∀ x, Module.Free k (P.A x)] [∀ x, Module.Finite k (P.A x)]

/-- Substitution into a linear face equation uses the same paths. -/
theorem linearEntry_map (i : K.F) (a : P.A (K.src i))
    (j : Fin (Module.finrank k (P.A (K.tgt i)))) :
    π (P.linearEntry K B i a j) = P.linearEntry K R i a j := by
  let F := Change.ofLinear P π.toLinearMap
  have e (p : Path (K.src i) (K.tgt i)) :
      π.toLinearMap.rTensor (P.A (K.tgt i))
        ((P.extend B).carry p (1 ⊗ₜ[k] a)) =
      (P.extend R).carry p (1 ⊗ₜ[k] a) := by
    have h : F.atVertex (K.src i) (1 ⊗ₜ[k] a) = (1 : R) ⊗ₜ[k] a := by
      change π 1 ⊗ₜ[k] a = _
      rw [map_one]
    exact (F.carry p _).trans (congrArg ((P.extend R).carry p) h)
  change π.toLinearMap (P.linearEntry K B i a j) = _
  rw [linearEntry,linearEntry,← Chart.read_map,map_sub,e,e]

include π in
/-- Transport linear agreement along any algebra map, including the
map from the fixed ring to a polynomial ring. -/
theorem aligned_map (h : (P.extend B).Aligned K) : (P.extend R).Aligned K := by
  rw [linear_iff] at h ⊢
  intro i a j
  rw [← P.linearEntry_map π,h,map_zero]

end Core

end SHIGURE.AffineReduction
