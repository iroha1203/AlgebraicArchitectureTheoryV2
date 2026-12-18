import Formal.SHIGURE.Part4.DeformationsObstructions.LoopGroupoid

/-! # The correction determined by an identification in Proposition 12.18 -/

noncomputable section
namespace SHIGURE.Banded.Loop
universe u v w t r z
open CategoryTheory Cech
variable {I : Type u} [LinearOrder I] {X : Type v} {U : I → Set X}
  {D : Diagram.{u,v,t,r,z} U} {g : Transitions D}
  {A B : Region U} {i j k l : I}
namespace Fixed
variable {x y : D.G}

/-- Use a local identification of a global object to give a coherent
correction relative to the chosen reference. -/
def induced (g : Transitions D) (e : Identification D x) : Fixed g :=
  ⟨(correct g).symm e.induced,(ordered_iff _ _).mpr (by
    rw [Equiv.apply_symm_apply]
    exact e.coherent)⟩

/-- The transition system of the resulting correction is the original
ratio of identifications. -/
theorem edges_induced (e : Identification D x) :
    (induced g e).edges = e.induced :=
  (correct g).apply_symm_apply _

/-- On every overlap, including reversed pairs and repetitions,
the transition is the ratio through the common global object. -/
theorem entry_induced (e : Identification D x) (hi : A ≤ piece U i)
    (hj : A ≤ piece U j) :
    e.induced.entry hi hj = inv (e.read hj) ≫ e.read hi := by
  rcases lt_trichotomy i j with h|rfl|h
  · rw [Transitions.entry_of_lt _ _ _ h,e.link_induced]
  · rw [Transitions.entry_self,IsIso.inv_hom_id]
  · rw [Transitions.entry_of_gt _ _ _ h,e.link_induced,IsIso.inv_comp,IsIso.inv_inv]

end Fixed

end SHIGURE.Banded.Loop
