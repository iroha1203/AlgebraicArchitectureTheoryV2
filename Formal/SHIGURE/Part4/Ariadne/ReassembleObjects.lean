import Formal.SHIGURE.Part4.Ariadne.ReassembleData

/-! # Recovering objects of an intermediate region in Theorem 11.7 -/

namespace SHIGURE.Ariadne.Reassemble
open Assembly Blocks Fiber
open CategoryTheory Quiver Piece
universe l o u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X}
  {k : Type o} [Field k] [∀ x, Module k (R.A x)]
  {L : Layout K} {H : Frame K R} {J : Type l} {W : Closed K}

/-- Object part of Theorem 11.7, step 4. The children cover the intermediate
region and retain shared edges in their public coordinates. At every scope,
their strict family determines a unique permitted repair, and restriction
recovers even the private coordinate of each child. -/
theorem children_bijective (C : J → Chart k L H)
    (outside : ∀ i j, j ≠ i → (C j).U.edges ⊆ (C i).O)
    (c : Closed.union (fun i => (C i).U) = W) (S : Set L.Candidate) :
    Function.Bijective (children C outside c S).obj := by
  constructor
  · intro A B h
    apply ObjectProperty.FullSubcategory.ext
    apply (Regional.glue_family C outside c ((children C outside c S).obj A)).unique
    · exact ⟨A.property, fun i => (get_child C c A i).symm⟩
    · rw [h]
      exact ⟨B.property, fun i => (get_child C c B i).symm⟩
  · intro a
    obtain ⟨A, ⟨ha, h⟩, _⟩ := Regional.glue_family C outside c a
    refine ⟨⟨A, ha⟩, ?_⟩
    apply Glue.ext
    funext i
    change (C i).put.obj (A.restrict (Regional.inside _ c i)) = a.point i
    rw [h i, Chart.put_get]

end SHIGURE.Ariadne.Reassemble
