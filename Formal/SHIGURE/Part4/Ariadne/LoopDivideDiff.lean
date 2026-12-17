import Formal.SHIGURE.Part4.Ariadne.LoopDivideRead

/-! # Both subdivided differentials in Example 11.17 -/

noncomputable section
namespace SHIGURE.Ariadne.DoubleLoop
open AffineTower Quiver

open Subdivision
local notation "mid" => midLabel ops ops repeated firstOp secondOp factors

/-- The first segment reads the new vertex label. The other segment
has the same change because their difference must vanish. -/
theorem split_zero (v : division.selection.C0) (hv : division.restrictVertex v = 0) :
    let t := mid (v Node.mid)
    triple (division.selection.d0 v) = (t,t,0) := by
  intro t
  let h := division.selection.d0 v
  have zero : division.collapse h = 0 := by
    rw [show h = _ from rfl, Factor.collapse_d0, hv, map_zero]
  have fst : (triple h).1 = t := by
    change mid (division.selection.d0 v (first repeated)) = _
    have hp : v (Node.old repeated.1) = 0 := congrFun hv repeated.1
    rw [Factor.gap_eq, Factor.gap, hp, map_zero, sub_zero]
  have snd := collapse_a h
  have last := collapse_b h
  rw [zero, Pi.zero_apply, map_zero, fst] at snd
  rw [zero, Pi.zero_apply, map_zero] at last
  exact Prod.ext fst (Prod.ext (sub_eq_zero.mp snd.symm) last.symm)

/-- The contracted cochain retains exactly the correction of the unsplit loop. -/
theorem old_face (a : (selection ops ops).C1) :
    label ops ops p ((selection ops ops).d1 cells a ()) = label ops ops p (a (loop .b)) := by
  let r := arrays ops ops (fun e : Edge (SingleObj Name) => e.2.1) a
  have h := degree_one (r (loop .a)) (r (loop .b)) ()
  rw [values_read] at h
  exact (congrFun (edge_labels ops ops cells a) ()).symm.trans h

/-- The two traversals leave the third entry z as the whole differential. -/
theorem split_one (h : division.selection.C1) :
    label ops ops p (division.selection.d1 (shape repeated cells) h (.inl ())) =
      (triple h).2.2 := by
  rw [Factor.collapse_d1]
  exact (old_face (division.collapse h)).trans (collapse_b h)

end SHIGURE.Ariadne.DoubleLoop
