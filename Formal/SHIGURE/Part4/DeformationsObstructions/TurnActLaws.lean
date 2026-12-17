import Formal.SHIGURE.Part4.DeformationsObstructions.TurnActData
import Formal.SHIGURE.Part4.DeformationsObstructions.TurnWordUnique
import Formal.SHIGURE.Part4.DeformationsObstructions.TurnStateRestriction

/-! # Actual actions of relations and local transitivity -/

noncomputable section
namespace SHIGURE.Rotation
universe u v w i
variable {V : Type u} {E : Type v} {I : Type i}
variable {m : ℕ}
namespace Graph

open Cech CategoryTheory Opposite
variable {A B : Set (V ⊕ E)}
variable {G : Graph V E} {c : E → ZMod m}
open FreeAbelianGroup

/-- Restricting actual states intertwines the action of repair words. -/
theorem cut_act (h : A ⊆ B) (w : FreeAbelianGroup (atoms m B)) (x : G.State c B) :
    G.cut c h (act w x) = act (FreeAbelianGroup.map (cutAtom h) w) (G.cut c h x) := by
  apply Subtype.ext
  funext v
  rw [act_apply,perform_cut_apply]
  rfl

/-- The prescribed repair relations act trivially. -/
theorem act_trivial (w : FreeAbelianGroup (atoms m A)) (h : w ∈ relations m A)
    (x : G.State c A) : act w x = x := by
  apply Subtype.ext
  funext v
  rw [act_apply,(relation_iff w).mp h]
  exact one_mul _

/-- Conversely the action is free after quotienting, including on the empty graph. -/
theorem act_fixed (w : FreeAbelianGroup (atoms m A)) (x : G.State c A) :
    act w x = x ↔ w ∈ relations m A := by
  refine ⟨fun h => (relation_iff w).mpr ?_,fun h => act_trivial w h x⟩
  apply Subtype.ext
  funext v
  apply mul_right_cancel (b := x.val v)
  exact (act_apply w x v).symm.trans
    ((congrArg (fun z : G.State c A => z.val v) h).trans (one_mul _).symm)

/-- One generator suffices to take any state to any other state. -/
theorem transitive (h : G.Closed A) (k : G.Connected A) (x y : G.State c A) :
    ∃ w : FreeAbelianGroup (atoms m A), act w x = y := by
  let s : atoms m A := ⟨_,uniform_ratio h k x y⟩
  refine ⟨of s,?_⟩
  apply Subtype.ext
  funext v
  rw [act_apply,perform_of]
  exact inv_mul_cancel_right _ _

end Graph
end SHIGURE.Rotation
