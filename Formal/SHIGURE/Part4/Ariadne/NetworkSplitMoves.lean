import Formal.SHIGURE.Part4.Ariadne.NetworkSplitLabels

/-! # The diagonal change of both segment labels in Example 11.14 -/

noncomputable section
namespace SHIGURE.Ariadne.Network
open AffineTower Quiver

open Subdivision CategoryTheory
variable (x y : F) (S : Set design.Candidate)
local notation "R" => ops true x y
local notation "mid" => midLabel R R repeated firstOp secondOp (factors x y)

/-- The old fixed vertex contributes no label after contraction. -/
theorem fixed_label {a b : Repairs true x y S} (f : a ⟶ b) :
    label R R p (f.vertex p) = 0 :=
  (moveEquiv R R cells (fun _ => 0) (aligned true x y) design S a b f).property.1 p trivial

/-- Every reidentification adds exactly its new vertex translation
to each of the two corrections, leaving their difference unchanged. -/
theorem diagonal {a b : Expanded x y S} (f : a ⟶ b) :
    let r := mid (f.vertex Node.mid)
    alpha x y S b = alpha x y S a + r ∧ beta x y S b = beta x y S a + r := by
  intro r
  have h := AffineTower.middle_label R R repeated firstOp secondOp (factors x y)
    cells (fun _ => 0) (aligned true x y) design eligible S f
  change r = alpha x y S b - alpha x y S a +
    firstOp.linear (label R R p ((contractHom x y S a b f).vertex p)) at h
  rw [fixed_label, map_zero, add_zero] at h
  have eq := (nonempty_hom_iff_eq true x y S _ _).mp ⟨contractHom x y S a b f⟩
  have v := contraction x y S a
  rw [eq, contraction] at v
  constructor
  · rw [h]
    abel
  · rw [h, ← sub_eq_iff_eq_add']
    calc
      _ = (beta x y S b - alpha x y S b) + alpha x y S b - beta x y S a := by abel
      _ = _ := by rw [v]; abel

end SHIGURE.Ariadne.Network
