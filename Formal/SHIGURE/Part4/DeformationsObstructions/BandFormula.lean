import Formal.SHIGURE.Part4.DeformationsObstructions.BandFaces

/-! # The positive correction sign in Proposition 12.7 -/

noncomputable section
namespace SHIGURE.Banded
open Cech CategoryTheory
universe u v w t r z
variable {I : Type u} [LinearOrder I] {X : Type v} {U : I → Set X}
variable {D : Diagram.{u,v,t,r,z} U} {M : Coeff.{u,v,w} U}

namespace Transitions
variable (g : Transitions D) (L : Band D M)

/-- Correcting on the full double intersections adds precisely the
ordered Čech differential, without altering any local object. -/
theorem formula (hg : Aligned L g) (a : Cochains M 1) :
    (g.adjust L a).discrepancy L = g.discrepancy L + delta M 1 a := by
  funext s
  change (g.adjust L a).defect L _ _ _ _ _ = g.defect L _ _ _ _ _ + delta M 1 a s
  rw [delta_one,← correction_face a s 0,← correction_face a s 1,← correction_face a s 2]
  rw [defect_eq,defect_eq]
  rw [adjust_link,adjust_link,adjust_link]
  exact L.triangle_shift _ _ _ (hg.link _ _ _) _ _ _

end Transitions

end SHIGURE.Banded
