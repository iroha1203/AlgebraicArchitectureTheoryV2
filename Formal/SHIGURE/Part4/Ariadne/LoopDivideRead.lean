import Formal.SHIGURE.Part4.Ariadne.LoopDivideData

/-! # Coordinates on the three subdivided edges of Example 11.17 -/

noncomputable section
namespace SHIGURE.Ariadne.DoubleLoop
open AffineTower Quiver

open Subdivision
local notation "mid" => midLabel ops ops repeated firstOp secondOp factors

/-- The second loop is kept, so its correction is still the candidate coordinate. -/
def kept : Rest repeated := ⟨loop .b, by intro h; cases h⟩

/-- Read the actual three translation coordinates in order. -/
def triple (h : division.selection.C1) : F × F × F :=
  (mid (h (first repeated)),label ops ops p (h (second repeated)),
    label ops ops p (h (keep repeated kept)))

/-- The split reflection has translation v-u. -/
theorem collapse_a (h : division.selection.C1) :
    label ops ops p (division.collapse h repeated) = (triple h).2.1 - (triple h).1 := by
  rw [Factor.collapse_pair, map_add, sub_eq_add_neg]
  exact congrArg (label ops ops p (h (second repeated)) + ·)
    (right_label ops ops repeated firstOp secondOp factors (h (first repeated)))

/-- The third coordinate is unchanged under contraction. -/
theorem collapse_b (h : division.selection.C1) :
    label ops ops p (division.collapse h (loop .b)) = (triple h).2.2 :=
  congrArg (label ops ops p) (division.collapse_keep h kept)

/-- Every triple occurs as an edge correction before imposing the face law. -/
theorem triple_onto : Function.Surjective triple := by
  rintro ⟨u,v,z⟩
  let g := (arrays ops ops (fun e : Edge (SingleObj Name) => e.2.1)).symm (values (v-u) z)
  let h := division.expand g ((mid).symm u)
  have c : arrays ops ops (fun e : Edge (SingleObj Name) => e.2.1)
      (division.collapse h) = values (v-u) z := by
    rw [show division.collapse h = g from division.collapse_expand _ _]
    exact LinearEquiv.apply_symm_apply _ _
  have hu : (triple h).1 = u := by
    change mid (division.expand g _ (first repeated)) = u
    rw [Factor.expand_first, AddEquiv.apply_symm_apply]
  have hv : label ops ops p (division.collapse h repeated) = v-u := congrFun c repeated
  rw [collapse_a, hu] at hv
  exact ⟨h, Prod.ext hu (Prod.ext (sub_left_inj.mp hv)
    ((collapse_b h).symm.trans (congrFun c (loop .b))))⟩

end SHIGURE.Ariadne.DoubleLoop
