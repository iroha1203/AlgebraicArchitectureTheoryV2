import Formal.SHIGURE.Part4.DeformationsObstructions.BandData

/-! # Restriction of transition arrows and their ratios in Proposition 12.7 -/

noncomputable section
namespace SHIGURE.Banded
open Cech CategoryTheory
universe u v w t r z
variable {I : Type u} {X : Type v} {U : I → Set X}
variable {D : Diagram.{u,v,t,r,z} U} {M : Coeff.{u,v,w} U} {A B : Region U}

/-- The functor laws of the intersection diagram preserve inverse transitions. -/
theorem Diagram.cut_inv (D : Diagram.{u,v,t,r,z} U) (h : B ≤ A) {i j : Tag D.G A}
    (f : D.obj i ⟶ D.obj j) : D.cut h (inv f) = inv (D.cut h f) := by
  apply IsIso.eq_inv_of_hom_inv_id
  rw [← D.cut_comp, IsIso.hom_inv_id, D.cut_id]

namespace Band
variable (L : Band D M) {i j k : I}
variable {hi : A ≤ piece U i} {hj : A ≤ piece U j} {hk : A ≤ piece U k}

/-- The band identifies a ratio with the corresponding loop at the target. -/
theorem ratio_apply (f g : D.obj (here j hj) ⟶ D.obj (here i hi)) :
    L.iota hi (L.ratio f g) = inv g ≫ f :=
  (L.iota hi).apply_symm_apply _

/-- Naturality of the band lets us compute ratios directly on a smaller intersection. -/
theorem cut_ratio (h : B ≤ A) (f g : D.obj (here j hj) ⟶ D.obj (here i hi)) :
    res M h (L.ratio f g) =
      L.ratio (hi := h.trans hi) (hj := h.trans hj) (D.cut h f) (D.cut h g) := by
  apply (L.iota (h.trans hi)).injective
  rw [← L.natural h hi, L.ratio_apply, D.cut_comp, D.cut_inv, L.ratio_apply]

variable {L} {f : D.obj (here j hj) ⟶ D.obj (here i hi)}

/-- Compatibility on all subregions gives compatibility after restricting the arrow. -/
theorem Central.cut (hf : L.Central f) (h : B ≤ A) :
    L.Central (hi := h.trans hi) (hj := h.trans hj) (D.cut h f) := by
  intro C e a
  rw [D.cut_cut]
  exact hf (e.trans h) a

/-- Two compatible transitions transport each section through their composite. -/
theorem Central.comp {g : D.obj (here i hi) ⟶ D.obj (here k hk)}
    (hf : L.Central f) (hg : L.Central g) : L.Central (f ≫ g) := by
  intro C h a
  rw [D.cut_comp, ← Category.assoc, hf h a, Category.assoc, hg h a, Category.assoc]

end Band

end SHIGURE.Banded
