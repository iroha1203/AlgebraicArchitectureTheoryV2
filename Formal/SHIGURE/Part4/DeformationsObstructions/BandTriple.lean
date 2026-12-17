import Formal.SHIGURE.Part4.DeformationsObstructions.BandTransition
import Formal.SHIGURE.Part4.DeformationsObstructions.CechDiffLow

/-! # The actual triple composite of Proposition 12.7 -/

noncomputable section
namespace SHIGURE.Banded
open Cech CategoryTheory
universe u v w t r z
variable {I : Type u} [LinearOrder I] {X : Type v} {U : I → Set X}
variable {D : Diagram.{u,v,t,r,z} U} {M : Coeff.{u,v,w} U}

namespace Transitions
variable (g : Transitions D) (L : Band D M)
variable {A : Region U} {i j k : I}

/-- The target loop comparing the two-step path with the single transition. -/
def defect (hi : A ≤ piece U i) (hj : A ≤ piece U j) (hk : A ≤ piece U k)
    (e : i < j) (d : j < k) : sections M A :=
  L.ratio (g.link hj hk d ≫ g.link hi hj e) (g.link hi hk (e.trans d))

/-- Evaluate the defect as the ratio with the direct transition. -/
theorem defect_eq (hi : A ≤ piece U i) (hj : A ≤ piece U j) (hk : A ≤ piece U k)
    (e : i < j) (d : j < k) :
    g.defect L hi hj hk e d =
      L.ratio (g.link hj hk d ≫ g.link hi hj e) (g.link hi hk (e.trans d)) := rfl

/-- The coefficient of the triple is read on the whole intersection. -/
def discrepancy : Cochains M 2 := fun s =>
  g.defect L (overlap_le U s 0) (overlap_le U s 1) (overlap_le U s 2)
    (s.strictMono (by decide)) (s.strictMono (by decide))

/-- Restricting the defect really computes the same composite on the smaller region. -/
theorem cut_defect {B : Region U} (h : B ≤ A)
    (hi : A ≤ piece U i) (hj : A ≤ piece U j) (hk : A ≤ piece U k)
    (e : i < j) (d : j < k) :
    res M h (g.defect L hi hj hk e d) =
      g.defect L (h.trans hi) (h.trans hj) (h.trans hk) e d := by
  unfold defect
  rw [L.cut_ratio,D.cut_comp,g.cut_link,g.cut_link,g.cut_link]

/-- Recover the two-step composite by correcting the direct transition. -/
theorem compare (hi : A ≤ piece U i) (hj : A ≤ piece U j) (hk : A ≤ piece U k)
    (e : i < j) (d : j < k) :
    g.link hi hk (e.trans d) ≫ L.iota hi (g.defect L hi hj hk e d) =
      g.link hj hk d ≫ g.link hi hj e :=
  L.recover _ _

end Transitions

end SHIGURE.Banded
