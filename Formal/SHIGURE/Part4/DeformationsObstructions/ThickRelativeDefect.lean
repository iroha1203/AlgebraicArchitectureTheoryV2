import Formal.SHIGURE.Part4.DeformationsObstructions.ThickConstraints
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickClosed
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickReference

/-! # The relative obstruction representative with fixed comparison translations (Section 12.4) -/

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

/-- A reference family extending the prescribed lifts satisfies the
full fixed laws on actual paths. -/
theorem respects_of_fixed (f : P.Family R) (a : P.Prescribed π K L.P f)
    (ha : P.FixedLaw π K L.P f c a) (e : ∀ i : L.P.edges, S.family i.val = (a i).val) :
    S.Respects L := by
  intro i hi x
  rw [P.word_inside π K L.P f a _ e _ (L.P.face i hi).2.2.1,
    P.word_inside π K L.P f a _ e _ (L.P.face i hi).2.2.2]
  exact ha i hi x

variable [∀ x, Module.Free k (P.A x)]

/-- Keep exactly the original defect, now as a relative cochain. -/
def marked (a : S.Respects L) : (P.tensor (Kernel π)).faces K L :=
  ⟨S.defect,fun i hi => by
    apply faithful π (P.A (K.tgt i))
    rw [defect_apply,map_zero]
    exact sub_eq_zero.mpr (a i hi 0)⟩

/-- The closedness identity in the relative module has no permission hypothesis. -/
theorem marked_closed (a : S.Respects L) (e : (P.extend B).Aligned K)
    (hc : P.Coherent K B S.family c) :
    (P.tensor (Kernel π)).r2 K L (S.marked L a) = 0 :=
  Subtype.ext (S.closed e hc)

end Source
end Core

end SHIGURE.AffineReduction
