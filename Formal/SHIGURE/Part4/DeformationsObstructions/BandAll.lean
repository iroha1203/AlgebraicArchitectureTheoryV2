import Formal.SHIGURE.Part4.DeformationsObstructions.BandOrder

/-! # From ordered Čech compatibility to all descent equations in Proposition 12.7 -/

noncomputable section
namespace SHIGURE.Banded.Transitions
open Cech CategoryTheory
universe u v t r z
variable {I : Type u} [LinearOrder I] {X : Type v} {U : I → Set X}
variable {D : Diagram.{u,v,t,r,z} U} {g : Transitions D} {A : Region U} {i j k : I}

/-- Interchange the first two indices by cancelling the inverse at the target. -/
private theorem entry_comp_swap_left
    (hi : A ≤ piece U i) (hj : A ≤ piece U j) (hk : A ≤ piece U k)
    (h : g.entry hi hk ≫ g.entry hj hi = g.entry hj hk) :
    g.entry hj hk ≫ g.entry hi hj = g.entry hi hk := by
  rw [← h, Category.assoc, g.entry_swap hi hj, IsIso.inv_hom_id, Category.comp_id]

/-- Interchange the last two indices by cancelling the inverse at the source. -/
private theorem entry_comp_swap_right
    (hi : A ≤ piece U i) (hj : A ≤ piece U j) (hk : A ≤ piece U k)
    (h : g.entry hk hj ≫ g.entry hi hk = g.entry hi hj) :
    g.entry hj hk ≫ g.entry hi hj = g.entry hi hk := by
  rw [← h, ← Category.assoc, g.entry_swap hj hk, IsIso.hom_inv_id, Category.id_comp]

/-- Insert the third index into the ordered pair and transport the resulting
equation back along the adjacent transpositions. -/
private theorem Coherent.entry_comp_of_le_left (hg : g.Coherent)
    (hi : A ≤ piece U i) (hj : A ≤ piece U j) (hk : A ≤ piece U k) (e : i ≤ j) :
    g.entry hj hk ≫ g.entry hi hj = g.entry hi hk := by
  rcases le_total j k with d | d
  · exact hg.entry_comp_of_le hi hj hk e d
  apply entry_comp_swap_right hi hj hk
  rcases le_total i k with f | f
  · exact hg.entry_comp_of_le hi hk hj f d
  exact entry_comp_swap_left hi hk hj (hg.entry_comp_of_le hk hi hj f e)

/-- The ordered equations of Proposition 12.7 give descent compatibility
on every common region, including reversed and repeated indices. -/
theorem Coherent.entry_comp (hg : g.Coherent)
    (hi : A ≤ piece U i) (hj : A ≤ piece U j) (hk : A ≤ piece U k) :
    g.entry hj hk ≫ g.entry hi hj = g.entry hi hk := by
  rcases le_total i j with e | e
  · exact hg.entry_comp_of_le_left hi hj hk e
  exact entry_comp_swap_left hi hj hk (hg.entry_comp_of_le_left hj hi hk e)

end SHIGURE.Banded.Transitions
