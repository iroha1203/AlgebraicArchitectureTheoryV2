import Formal.SHIGURE.Part4.DeformationsObstructions.BandReverse

/-! # Computing the extended transition at the original pair -/

noncomputable section
namespace SHIGURE.Banded
open Cech CategoryTheory
universe u v w t r z
variable {I : Type u} [LinearOrder I] {X : Type v} {U : I → Set X}
variable {D : Diagram.{u,v,t,r,z} U} {M : Coeff.{u,v,w} U}

namespace Transitions
variable (g : Transitions D)

/-- On the given ordered pair, no transport or choice of representative
alters the original arrow. -/
theorem link_pair (s : Simplex I 1) :
    g.link (overlap_le U s 0) (overlap_le U s 1) (s.strictMono (by decide)) = g s := by
  have aux {p q : Simplex I 1} (h : overlap U p ≤ overlap U q) (eq : q = p) :
      HEq (D.cut h (g q)) (g p) := by
    subst q
    exact heq_of_eq (D.cut_self _)
  have e : pair (s.strictMono (show (0 : Fin 2) < 1 by decide)) = s := by
    ext k
    rcases (show ∀ t : Fin 2, t = 0 ∨ t = 1 by decide) k with rfl | rfl <;> rfl
  exact eq_of_heq (aux (pair_le (overlap_le U s 0) (overlap_le U s 1) (s.strictMono (by decide))) e)

/-- In particular the extension uses the full double intersection. -/
theorem entry_pair (s : Simplex I 1) :
    g.entry (overlap_le U s 0) (overlap_le U s 1) = g s := by
  rw [g.entry_of_lt _ _ (s.strictMono (by decide)),g.link_pair]

end Transitions

end SHIGURE.Banded
