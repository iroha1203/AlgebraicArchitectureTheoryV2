import Formal.SHIGURE.Part4.DeformationsObstructions.LoopFamily

/-! # The orientation convention of Proposition 12.18 -/

noncomputable section
namespace SHIGURE.Banded.Loop
universe u v w t r z
open CategoryTheory Cech
variable {I : Type u} [LinearOrder I] {X : Type v} {U : I → Set X}
  {D : Diagram.{u,v,t,r,z} U} (g : Transitions D)
  {A B : Region U} {i j k l : I}
variable (a : Family D)

/-- On every part of an ascending pair this is exactly the restriction
of the independently specified correction. -/
theorem ascending (hi : A ≤ piece U i) (hj : A ≤ piece U j) (e : i < j) :
    atPair g a hi hj = restrict D (pair_le hi hj e) (a (pair e)) := by
  rw [atPair,g.entry_of_lt hi hj e,(correct g a).entry_of_lt hi hj e,
    Transitions.link,Transitions.link,correct_apply,D.cut_comp]
  exact unique _ (restrict D (pair_le hi hj e) (a (pair e)))

/-- The diagonal never changes. -/
theorem diagonal (hi : A ≤ piece U i) : atPair g a hi hi = 1 := by
  apply Aut.ext
  rw [atPair,g.entry_self,(correct g a).entry_self]
  change inv (𝟙 _) ≫ 𝟙 _ = 𝟙 _
  rw [IsIso.inv_hom_id]

/-- On the reversed edge the inverse correction must be transported
by the reverse transition. -/
theorem reverse (hi : A ≤ piece U i) (hj : A ≤ piece U j) :
    atPair g a hj hi = transport (g.entry hj hi) (atPair g a hi hj)⁻¹ := by
  apply Aut.ext
  rw [transport_hom,inverse_hom]
  change inv (g.entry hj hi) ≫ (correct g a).entry hj hi =
    inv (g.entry hj hi) ≫ inv (inv (g.entry hi hj) ≫ (correct g a).entry hi hj) ≫ g.entry hj hi
  rw [g.entry_swap hi hj,(correct g a).entry_swap hi hj,IsIso.inv_comp,IsIso.inv_inv,
    Category.assoc,IsIso.hom_inv_id,Category.comp_id]

end SHIGURE.Banded.Loop
