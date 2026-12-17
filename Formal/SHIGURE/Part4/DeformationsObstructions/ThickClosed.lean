import Formal.SHIGURE.Part4.DeformationsObstructions.ThickInsertScript
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickTelescope
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickCoherence
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickSource

/-! # Closedness of the actual affine defect in Section 12.4 -/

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

namespace Source
variable {P π K} {c : (P.extend B).C2 K} (S : P.Source π K c)
variable [∀ x, Module.Free k (P.A x)]

/-- The coherence of the specified translations and agreement of linear cores
make the actual defect a cocycle, without any law on the reference family. -/
theorem closed (e : (P.extend B).Aligned K) (hc : P.Coherent K B S.family c) :
    (P.tensor (Kernel π)).d2 K S.defect = 0 := by
  have h : P.insertFaces π K S.defect = P.residual K B c S.family :=
    funext S.defect_apply
  funext i
  apply faithful π (P.A (K.finish i))
  rw [P.insert_d2,h,P.residual_eq,map_add,(P.extend B).d2_d1 K e,
    (P.coherent_iff K B S.family c).mp hc,add_zero]
  exact (map_zero (insert π (P.A (K.finish i)))).symm

end Source
end Core

end SHIGURE.AffineReduction
