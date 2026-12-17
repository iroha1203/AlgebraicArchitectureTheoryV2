import Formal.SHIGURE.Part4.DeformationsObstructions.ThickArrows

/-! # Full recovery of the permitted comparisons with their labels (Section 12.4) -/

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
  (h g : S.Solutions L E a)

/-- Extract the permitted label of an actual arrow, including preservation
of the locked edges as a consequence of its two endpoints. -/
def label (b : S.Arrow L E (S.objects L E a e h) (S.objects L E a e g)) :
    S.Labels L E a h g :=
  let p := (S.arrow_iff L E a e h g b.val).mp b.property
  ⟨⟨P.gauges π b.val,S.preserves L E a h g _ p.1 p.2⟩,Subtype.ext p.2⟩

/-- Reconstruct a comparison on all inputs of every vertex. -/
def identify (b : S.Labels L E a h g) :
    S.Arrow L E (S.objects L E a e h) (S.objects L E a e g) :=
  ⟨(P.gauges π).symm b.val.val, (S.arrow_iff L E a e h g _).mpr (by
    rw [Equiv.apply_symm_apply]
    exact ⟨b.val.property.1,congrArg Subtype.val b.property⟩)⟩

/-- The equivalence on arrows keeps distinct all actual vertex comparisons. -/
def arrows : S.Arrow L E (S.objects L E a e h) (S.objects L E a e g) ≃ S.Labels L E a h g where
  toFun := S.label L E a e h g
  invFun := S.identify L E a e h g
  left_inv b := by
    apply Subtype.ext
    exact (P.gauges π).symm_apply_apply b.val
  right_inv b := by
    apply Subtype.ext
    apply Subtype.ext
    exact (P.gauges π).apply_symm_apply b.val.val

/-- The recovered arrow has the given affine translation at each vertex. -/
theorem identify_apply (b : S.Labels L E a h g) (i : V) (x : B ⊗[k] P.A i) :
    ((S.identify L E a e h g b).val i).val x = insert π (P.A i) (b.val.val i) + x :=
  P.gauge_symm π _ i x

end Source
end Core

end SHIGURE.AffineReduction
