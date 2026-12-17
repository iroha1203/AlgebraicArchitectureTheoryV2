import Formal.SHIGURE.Part4.DeformationsObstructions.ThickRestrict
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickRelativeDefect
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickEquation

/-! # Mutual recovery of actual affine lifts and relative solutions (Section 12.4) -/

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
variable (a : S.Respects L)

/-- The relative equation in the permitted edge module. -/
abbrev Solutions :=
  {h : (P.tensor (Kernel π)).allowed K L E //
    (P.tensor (Kernel π)).r1 K L E h = -S.marked L a}

/-- Testing the law on actual affine maps agrees with testing all components
of the relative equation. -/
theorem law_relative (e : (P.extend B).Aligned K) (h : (P.tensor (Kernel π)).allowed K L E) :
    P.Law K B c (S.forget (S.lifts h.val)) ↔
      (P.tensor (Kernel π)).r1 K L E h = -S.marked L a := by
  rw [S.forget_lifts,S.repair_iff e]
  exact ⟨fun p => Subtype.ext p, fun p => congrArg Subtype.val p⟩

/-- Realization of solutions on the original diagram, inverse to extracting
each translation from a family of actual operations. -/
def objects (e : (P.extend B).Aligned K) : S.Solutions L E a ≃ S.Actual L E :=
  restrictEquiv S.lifts (fun h => h ∈ (P.tensor (Kernel π)).allowed K L E)
    (fun h => (P.tensor (Kernel π)).r1 K L E h = -S.marked L a)
    (S.Keeps L E) (fun g => P.Law K B c (S.forget g))
    (S.keeps_iff L E) (S.law_relative L E a e)

/-- On each edge the equivalence uses precisely the reference translation. -/
theorem objects_val (e : (P.extend B).Aligned K) (h : S.Solutions L E a) :
    S.forget (S.objects L E a e h).val = S.changeBy h.val.val := rfl

end Source
end Core

end SHIGURE.AffineReduction
