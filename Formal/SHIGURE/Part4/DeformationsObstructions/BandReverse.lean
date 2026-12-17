import Formal.SHIGURE.Part4.DeformationsObstructions.BandTransition

/-! # Extending the ordered transitions of Proposition 12.7

## Implementation notes

Evaluate both orientations on a common region so that further restrictions
use the same index order. Choosing new arrows for the reversed pairs would
lose the prescribed relation to the original transitions.
-/

noncomputable section
namespace SHIGURE.Banded.Transitions
open Cech CategoryTheory
universe u v t r z
variable {I : Type u} [LinearOrder I] {X : Type v} {U : I → Set X}
variable {D : Diagram.{u,v,t,r,z} U} (g : Transitions D) {A : Region U} {i j : I}

/-- The arrow from the local object at `j` to the one at `i` on any common region. -/
def entry (hi : A ≤ piece U i) (hj : A ≤ piece U j) :
    D.obj (here j hj) ⟶ D.obj (here i hi) :=
  if e : i < j then g.link hi hj e
  else if d : j < i then inv (g.link hj hi d)
  else eqToHom (by
    have h : i = j := le_antisymm (le_of_not_gt d) (le_of_not_gt e)
    subst j
    rfl)

/-- On increasing pairs the extension recovers the given restricted arrow. -/
theorem entry_of_lt (hi : A ≤ piece U i) (hj : A ≤ piece U j) (e : i < j) :
    g.entry hi hj = g.link hi hj e := by
  rw [entry, dif_pos e]

/-- The decreasing pair uses the inverse in the groupoid of the common region. -/
theorem entry_of_gt (hi : A ≤ piece U i) (hj : A ≤ piece U j) (e : j < i) :
    g.entry hi hj = inv (g.link hj hi e) := by
  rw [entry, dif_neg e.not_gt, dif_pos e]

/-- The diagonal contributes only the identity of the chosen local object. -/
theorem entry_self (hi : A ≤ piece U i) : g.entry hi hi = 𝟙 _ := by
  rw [entry, dif_neg (lt_irrefl i), dif_neg (lt_irrefl i), eqToHom_refl]

/-- Reversing either orientation in Proposition 12.7 inverts the transition. -/
theorem entry_swap (hi : A ≤ piece U i) (hj : A ≤ piece U j) :
    g.entry hj hi = inv (g.entry hi hj) := by
  rcases lt_trichotomy i j with e | rfl | e
  · rw [g.entry_of_gt hj hi e, g.entry_of_lt hi hj e]
  · rw [g.entry_self hi, IsIso.inv_id]
  · rw [g.entry_of_lt hj hi e, g.entry_of_gt hi hj e, IsIso.inv_inv]

/-- Restriction preserves the extension, including reversed and repeated indices. -/
theorem cut_entry {B : Region U} (h : B ≤ A) (hi : A ≤ piece U i) (hj : A ≤ piece U j) :
    D.cut h (g.entry hi hj) = g.entry (h.trans hi) (h.trans hj) := by
  rcases lt_trichotomy i j with e | rfl | e
  · rw [g.entry_of_lt hi hj e, g.entry_of_lt (h.trans hi) (h.trans hj) e, g.cut_link]
  · rw [g.entry_self hi, g.entry_self (h.trans hi), D.cut_id]
    rfl
  · rw [g.entry_of_gt hi hj e, g.entry_of_gt (h.trans hi) (h.trans hj) e,
      D.cut_inv, g.cut_link]

end SHIGURE.Banded.Transitions
