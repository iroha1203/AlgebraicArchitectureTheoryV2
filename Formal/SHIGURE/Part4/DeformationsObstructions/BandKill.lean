import Formal.SHIGURE.Part4.DeformationsObstructions.BandClass
import Formal.SHIGURE.Part4.DeformationsObstructions.BandCoherent

/-! # Killing the class while keeping all local objects fixed -/

noncomputable section
namespace SHIGURE.Banded
open Cech CategoryTheory
universe u v w t r z
variable {I : Type u} [LinearOrder I] {X : Type v} {U : I → Set X}
variable {D : Diagram.{u,v,t,r,z} U} {M : Coeff.{u,v,w} U}

namespace Transitions
variable (g : Transitions D) (L : Band D M)

/-- Vanishing is exactly rectifiability by a one-cochain, before invoking
effectivity. With the stated sign the correction is the negative primitive. -/
theorem rectify (hg : Aligned L g) :
    g.obstruction L hg = 0 ↔ ∃ a : Cochains M 1, (g.adjust L a).Coherent := by
  change classOf M 2 (g.marked L hg) = 0 ↔ _
  rw [classOf_zero (n := 1)]
  constructor
  · rintro ⟨a,ha⟩
    change delta M 1 a = g.discrepancy L at ha
    refine ⟨-a,((g.adjust L (-a)).discrepancy_zero L).mp ?_⟩
    rw [g.formula L hg,map_neg,ha,add_neg_cancel]
  · rintro ⟨a,ha⟩
    have h := ((g.adjust L a).discrepancy_zero L).mpr ha
    rw [g.formula L hg] at h
    refine ⟨-a,?_⟩
    change delta M 1 (-a) = g.discrepancy L
    rw [map_neg,← eq_neg_of_add_eq_zero_left h]

end Transitions

end SHIGURE.Banded
