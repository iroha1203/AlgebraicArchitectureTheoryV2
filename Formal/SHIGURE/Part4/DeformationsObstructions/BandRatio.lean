import Formal.SHIGURE.Part4.DeformationsObstructions.BandRestriction

/-! # The unique target automorphism between two parallel isomorphisms -/

noncomputable section
namespace SHIGURE.Banded
open Cech CategoryTheory
universe u v w t r z
variable {I : Type u} {X : Type v} {U : I → Set X}
variable {D : Diagram.{u,v,t,r,z} U} {M : Coeff.{u,v,w} U}

namespace Band
variable (L : Band D M) {A : Region U} {i j : I} {hi : A ≤ piece U i} {hj : A ≤ piece U j}

/-- The additive origin is the identity automorphism. -/
theorem zero (hi : A ≤ piece U i) : L.iota hi 0 = 𝟙 _ := by
  apply (cancel_epi (L.iota hi 0)).mp
  rw [← L.add,add_zero,Category.comp_id]

/-- Recover the conjugation formula on the current region. -/
theorem Central.apply {L : Band D M} {f : D.obj (here j hj) ⟶ D.obj (here i hi)}
    (hf : L.Central f) (a : sections M A) : L.iota hj a ≫ f = f ≫ L.iota hi a := by
  have h := hf le_rfl a
  rw [D.cut_self] at h
  exact h

variable (f g : D.obj (here j hj) ⟶ D.obj (here i hi))

/-- Reading the ratio reconstructs the first arrow from the second. -/
theorem recover : g ≫ L.iota hi (L.ratio f g) = f := by
  rw [L.ratio_apply,IsIso.hom_inv_id_assoc]

/-- The correction is forced by the two given arrows. -/
theorem ratio_eq (a : sections M A) :
    L.ratio f g = a ↔ g ≫ L.iota hi a = f := by
  constructor
  · rintro rfl
    exact L.recover f g
  · intro h
    apply (L.iota hi).injective
    apply (cancel_epi g).mp
    rw [L.recover,h]

/-- Trivial ratio detects actual equality on the intersection. -/
theorem ratio_zero : L.ratio f g = 0 ↔ f = g := by
  rw [L.ratio_eq,L.zero,Category.comp_id,eq_comm]

end Band

end SHIGURE.Banded
