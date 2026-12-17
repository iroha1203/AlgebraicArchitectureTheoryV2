import Formal.SHIGURE.Part4.DeformationsObstructions.TurnGraphCover
import Formal.SHIGURE.Part4.DeformationsObstructions.TurnGraphTest

/-! # Actual tree cover and failure to cover the edge -/

noncomputable section
namespace SHIGURE.Rotation
universe u v w i
variable {V : Type u} {E : Type v} {I : Type i}

open Cech
namespace Graph.Test

/-- Two copies of the original edge cover all three cells. -/
def repeated (_ : Bool) : Set (Bool ⊕ Unit) := Set.univ

/-- A tree cover can repeat a member without losing connectedness of intersections. -/
theorem good : single.Cover repeated where
  closed _ := closed
  covers _ := ⟨false,trivial⟩
  tree _ := tree
  connected A _ := by
    obtain ⟨A,S,_,rfl⟩ := A
    have h : (⋂ i ∈ S, repeated i) = Set.univ :=
      Set.eq_univ_of_forall fun _ => Set.mem_iInter₂.mpr fun _ _ => trivial
    change single.Connected (⋂ i ∈ S, repeated i)
    rw [h]
    exact tree.2.1

/-- Even covering both vertices cannot replace coverage of the original edge. -/
theorem bad : ¬single.Cover (fun b : Bool => {Sum.inl b}) := by
  intro c
  obtain ⟨b,h⟩ := c.covers (Sum.inr ())
  exact nomatch h

end Graph.Test

end SHIGURE.Rotation
