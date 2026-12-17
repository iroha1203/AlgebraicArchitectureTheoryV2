import Formal.SHIGURE.Part4.DeformationsObstructions.BandTransition
import Formal.SHIGURE.Part4.DeformationsObstructions.BandShift

/-! # All changes of transitions between the fixed objects -/

noncomputable section
namespace SHIGURE.Banded
open Cech CategoryTheory
universe u v w t r z
variable {I : Type u} [LinearOrder I] {X : Type v} {U : I → Set X}
variable {D : Diagram.{u,v,t,r,z} U} {M : Coeff.{u,v,w} U}

namespace Transitions
variable (g : Transitions D) (L : Band D M)

/-- Postcompose each transition with the prescribed automorphism at its target. -/
def adjust (a : Cochains M 1) : Transitions D := fun s =>
  g s ≫ L.iota (overlap_le U s 0) (a s)

/-- Compute a corrected transition on the full ordered pair. -/
theorem adjust_apply (a : Cochains M 1) (s : Simplex I 1) :
    g.adjust L a s = g s ≫ L.iota (overlap_le U s 0) (a s) := rfl

/-- Every correction continues to act on the same identified automorphism sheaf. -/
theorem aligned_adjust (hg : Aligned L g) (a : Cochains M 1) : Aligned L (g.adjust L a) :=
  fun s => Band.Central.shift (hg s) (a s)

/-- The ratio computes the unique correction to a second family. -/
theorem adjust_iff (q : Transitions D) (a : Cochains M 1) :
    g.adjust L a = q ↔ ∀ s, L.ratio (q s) (g s) = a s := by
  constructor
  · rintro rfl s
    exact (L.ratio_eq _ _ _).mpr rfl
  · intro h
    exact funext fun s => (L.ratio_eq _ _ _).mp (h s)

/-- Every family with these endpoints is obtained by correction. -/
theorem reach (q : Transitions D) : ∃ a, g.adjust L a = q :=
  ⟨fun s => L.ratio (q s) (g s), (g.adjust_iff L q _).mpr fun _ => rfl⟩

/-- Restrict a corrected transition to any smaller region. -/
theorem adjust_link (a : Cochains M 1) {A : Region U} {i j : I}
    (hi : A ≤ piece U i) (hj : A ≤ piece U j) (e : i < j) :
    (g.adjust L a).link hi hj e =
      g.link hi hj e ≫ L.iota hi (res M (pair_le hi hj e) (a (pair e))) := by
  change D.cut (pair_le hi hj e) (g.adjust L a (pair e)) = _
  rw [adjust_apply,D.cut_comp,L.natural]
  rfl

end Transitions

end SHIGURE.Banded
