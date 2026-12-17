import Formal.SHIGURE.Part4.DeformationsObstructions.BandTriple

/-! # Comparing the two composites on a quadruple intersection in Proposition 12.7 -/

noncomputable section
namespace SHIGURE.Banded.Transitions
open Cech CategoryTheory
universe u v w t r z
variable {I : Type u} [LinearOrder I] {X : Type v} {U : I → Set X}
variable {D : Diagram.{u,v,t,r,z} U} {M : Coeff.{u,v,w} U}
variable (g : Transitions D) (L : Band D M) {A : Region U} {i j k l : I}

/-- The four defects satisfy the additive relation on every common region.
Conjugation along the last arrow transports the defect at `j` to the target `i`. -/
theorem quadruple (hg : Aligned L g) (hi : A ≤ piece U i) (hj : A ≤ piece U j)
    (hk : A ≤ piece U k) (hl : A ≤ piece U l) (e : i < j) (d : j < k) (p : k < l) :
    g.defect L hj hk hl d p + g.defect L hi hj hl e (d.trans p) =
      g.defect L hi hk hl (e.trans d) p + g.defect L hi hj hk e d := by
  have hc : L.Central (g.link hi hj e) := hg.link hi hj e
  rw [add_comm (g.defect L hj hk hl d p)]
  apply (L.iota hi).injective
  apply (cancel_epi (g.link hi hl (e.trans (d.trans p)))).mp
  rw [L.add, L.add]
  calc
    _ = (g.link hk hl p ≫ g.link hj hk d) ≫ g.link hi hj e := by
      rw [← Category.assoc, g.compare L hi hj hl e (d.trans p), Category.assoc,
        ← hc.apply, ← Category.assoc, g.compare L hj hk hl d p]
    _ = g.link hk hl p ≫ g.link hj hk d ≫ g.link hi hj e := Category.assoc _ _ _
    _ = _ := by
      rw [← g.compare L hi hj hk e d, ← Category.assoc,
        ← g.compare L hi hk hl (e.trans d) p, Category.assoc]

end SHIGURE.Banded.Transitions
