import Formal.SHIGURE.Part4.DeformationsObstructions.BandClosed
import Formal.SHIGURE.Part4.DeformationsObstructions.BandFormula
import Formal.SHIGURE.Part4.DeformationsObstructions.CechDiffComplex

/-! # The degree-two class of fixed objects with specified transitions -/

noncomputable section
namespace SHIGURE.Banded
open Cech CategoryTheory
universe u v w t r z
variable {I : Type u} [LinearOrder I] {X : Type v} {U : I → Set X}
variable {D : Diagram.{u,v,t,r,z} U} {M : Coeff.{u,v,w} U}

namespace Transitions
variable (g : Transitions D) (L : Band D M)

/-- The actual cocycle, with the groupoid discrepancy as its representative. -/
def marked (hg : Aligned L g) : (delta M 2).ker := ⟨_,g.cocycle L hg⟩

/-- The degree-two obstruction in the cohomology of the ordered complex. -/
def obstruction (hg : Aligned L g) : H M 2 := classOf M 2 (g.marked L hg)

/-- Equality of the two classes reduces to a single coboundary.
No extension of local objects is needed. -/
theorem invariant (hg : Aligned L g) (a : Cochains M 1) :
    (g.adjust L a).obstruction L (g.aligned_adjust L hg a) = g.obstruction L hg := by
  unfold obstruction
  rw [← sub_eq_zero,← map_sub,classOf_zero (n := 1)]
  refine ⟨a,?_⟩
  change delta M 1 a = (g.adjust L a).discrepancy L - g.discrepancy L
  rw [g.formula L hg,add_sub_cancel_left]

/-- All aligned systems of arrows on the same objects give one class. -/
theorem independent (hg : Aligned L g) {q : Transitions D} (hq : Aligned L q) :
    q.obstruction L hq = g.obstruction L hg := by
  obtain ⟨a,rfl⟩ := g.reach L q
  exact g.invariant L hg a

end Transitions

end SHIGURE.Banded
