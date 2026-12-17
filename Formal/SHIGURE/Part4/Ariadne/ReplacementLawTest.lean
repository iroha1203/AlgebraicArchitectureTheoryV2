import Formal.SHIGURE.Part4.Ariadne.ReplacementLawPieces

/-! # The incompatible pair in Corollary 11.25 -/

noncomputable section
namespace SHIGURE.Ariadne.Replacement.MissingLaw
open CategoryTheory AffineTower ParallelEdges
local notation "R" => ops (0 : Bool → F)

/-- Test actual gluing, retaining both original local objects. -/
def Extends (b : Erased) : Prop := ∃ a : Global,
  LocalRepair.ofGlobal a (region true) = b.left ∧ LocalRepair.ofGlobal a outside = b.right

/-- Identical local repairs give the same global translation value on
each retained edge, even if the remaining operations disagree. -/
theorem same_value {a b : Global} {U : Closed cells}
    (h : LocalRepair.ofGlobal a U = LocalRepair.ofGlobal b U) (d : U.edges) :
    (rows a).val d.val = (rows b).val d.val := by
  have ho : a.op d.val = b.op d.val := by
    rw [← LocalRepair.ofGlobal_op a U d,← LocalRepair.ofGlobal_op b U d,h]
  unfold rows
  rw [row_value,row_value,ho]

/-- The mixed face is exactly the missing condition, in both directions. -/
theorem extends_iff (x y : F) : Extends (mix x y) ↔ x = y := by
  constructor
  · rintro ⟨a,h,k⟩
    have hx := same_value (b := constant x) h ⟨e,Or.inl rfl⟩
    have hy := same_value (b := constant y) k ⟨side false,rfl⟩
    exact (hx.trans (at_constant x e)).symm.trans
      ((equal a).trans (hy.trans (at_constant y (side false))))
  · rintro rfl
    exact ⟨constant x,rfl,rfl⟩

/-- The actual pair (0,1) passes the empty test but cannot be glued. -/
theorem failure : ¬ Extends (mix 0 1) :=
  fun h => zero_ne_one ((extends_iff 0 1).mp h)

/-- A matching nonzero pair comes from an actual repair. -/
theorem success : Extends (mix 1 1) := (extends_iff 1 1).mpr rfl

end SHIGURE.Ariadne.Replacement.MissingLaw
