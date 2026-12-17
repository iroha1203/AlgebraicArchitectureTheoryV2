import Formal.SHIGURE.Part4.DeformationsObstructions.ThickSolutions
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickGrading
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickAlignment

/-! # Obstruction represented by the original relative discrepancy (Section 12.4) -/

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
variable (L : Layout K) (E : Set L.Candidate)
variable [∀ x, Module.Free k (P.A x)]
variable (a : S.Respects L) (e : (P.extend B).Aligned K)
  (hc : P.Coherent K B S.family c)

/-- The actual discrepancy gives a relative cycle in degree two. -/
def cycle : (P.tensor (Kernel π) |>.r2 K L).toAddMonoidHom.ker :=
  ⟨S.marked L a,S.marked_closed L a e hc⟩

/-- Use the positive discrepancy as representative, before the degree change. -/
def obstruction :
    (P.tensor (Kernel π)).obstructions K L E (P.aligned_kernel π K e) :=
  Cohomology.cls ((P.tensor (Kernel π)).r1 K L E).toAddMonoidHom
    ((P.tensor (Kernel π)).r2 K L).toAddMonoidHom
    ((P.tensor (Kernel π)).r2_r1 K L E (P.aligned_kernel π K e)) (S.cycle L a e hc)

/-- A primitive for the discrepancy changes sign when used as a correction. -/
theorem obstruction_zero :
    S.obstruction L E a e hc = 0 ↔ Nonempty (S.Actual L E) := by
  rw [obstruction,Cohomology.zero_iff,← (S.objects L E a e).nonempty_congr]
  constructor
  · rintro ⟨h,p⟩
    change (P.tensor (Kernel π)).r1 K L E h = S.marked L a at p
    exact ⟨⟨-h,by rw [map_neg,p]⟩⟩
  · rintro ⟨h⟩
    refine ⟨-h.val,?_⟩
    change (P.tensor (Kernel π)).r1 K L E (-h.val) = S.marked L a
    rw [map_neg,h.property,neg_neg]

/-- The specified class in degree one of the actual deformation complex. -/
def classD :
    ((P.tensor (Kernel π)).deformation K L E (P.aligned_kernel π K e)).homology 1 :=
  ((P.tensor (Kernel π)).degreeOne K L E (P.aligned_kernel π K e)).symm
    (S.obstruction L E a e hc)

/-- The shifted class detects existence of an actual lift with the prescribed permissions. -/
theorem classD_zero : S.classD L E a e hc = 0 ↔ Nonempty (S.Actual L E) := by
  rw [classD,AddEquiv.map_eq_zero_iff,S.obstruction_zero]

end Source
end Core

end SHIGURE.AffineReduction
