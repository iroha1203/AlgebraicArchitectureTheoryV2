import Formal.SHIGURE.Part4.Ariadne.NetworkDualQuotient
import Formal.SHIGURE.Part4.Ariadne.NetworkDualColumns
import Formal.SHIGURE.Part4.Ariadne.NetworkCountSigns

/-! # Demand and projected candidate maps in Example 11.14 -/

noncomputable section
namespace SHIGURE.Ariadne.Network
open AffineTower Quiver

variable (x y : F)
local notation "R" => ops true x y
local notation "T" => selection R R
local notation "σ" => scalar R R

/-- The signed target in the two actual face coordinates. -/
theorem target_pair :
    facesLine true x y (-design.P.defect (diagram true x y) (law true x y)) = (x,y) := by
  have eq (i : Bool) : label R R p (-(diagram true x y).delta i) = if i then y else x := by
    rw [map_neg]
    have h := faceDefect_table R R cells (fun _ => 0) (aligned true x y) i
    change faceDefect (tables true x y) cells (fun _ => 0) i =
      label R R p ((diagram true x y).delta i) at h
    rw [← h]
    cases i
    · rw [(defect true x y).1, neg_neg]; rfl
    · rw [(defect true x y).2, neg_neg]; rfl
  exact Prod.ext (eq false) (eq true)

/-- Only y-x remains in the quotient after a value update. -/
theorem projected_target :
    obstructionLine x y (Demand.demand F design T σ (law true x y)) = y - x := by
  rw [Demand.demand, obstruction_project, target_pair]

/-- Both projected columns, including their scale in characteristic three. -/
theorem projected_column (d : design.Candidate) (t : F) :
    obstructionLine x y (Demand.B F design T σ d ((line R R d.val.2.1).symm t)) = t := by
  change obstructionLine x y (Demand.project F design T σ
    (Demand.contribution F design T σ d ((line R R d.val.2.1).symm t))) = t
  rw [obstruction_project]
  rcases candidates d with rfl | rfl
  · refine (congrArg (fun a : F × F => a.2 - a.1) (column_b true x y t)).trans ?_
    change -t - t = t
    rw [sub_eq_add_neg, ← neg_add, ← two_mul, twice, neg_neg]
  · refine (congrArg (fun a : F × F => a.2 - a.1) (column_c true x y t)).trans ?_
    exact sub_zero _

/-- Every candidate reaches every obstruction, independently of the input. -/
theorem candidate_onto (d : design.Candidate) :
    Function.Surjective (Demand.B F design T σ d) := by
  intro t
  exact ⟨(line R R d.val.2.1).symm (obstructionLine x y t),
    (obstructionLine x y).injective (projected_column x y d _)⟩

end SHIGURE.Ariadne.Network
