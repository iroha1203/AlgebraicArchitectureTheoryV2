import Formal.SHIGURE.Part4.Ariadne.NetworkDualData

/-! # Candidate columns before projection in Example 11.14 -/

noncomputable section
namespace SHIGURE.Ariadne.Network
open AffineTower Quiver

variable (reflect : Bool) (x y : F)
local notation "R" => ops reflect x y
local notation "T" => selection R R
local notation "σ" => scalar R R

/-- Reading a different loop after a single candidate insertion
gives zero in the coordinates of the full matrix. -/
theorem entry_slot_other (d : design.Candidate) (u : (selection R R).A d.val.2.1)
    (n : Name) (h : n ≠ name d.val) :
    entryAt reflect x y (Demand.slot F design T d u) n = 0 :=
  (congrArg (line R R p) (Demand.slot_other F design T d u (loop n)
    (fun e => h (congrArg name e)))).trans (map_zero _)

/-- The shared candidate contributes to both faces. Reflection
reverses its sign in the second face of Example 11.14. -/
theorem column_b (t : F) :
    facesLine reflect x y (Demand.contribution F design T σ b ((line R R p).symm t)) =
      (t, if reflect then -t else t) := by
  let u := (line R R p).symm t
  have hb : entryAt reflect x y (Demand.slot F design T b u) .b = t :=
    (congrArg (line R R p) (Demand.slot_self F design T b u)).trans
      ((line R R p).apply_symm_apply t)
  have hz := entry_slot_other reflect x y b u
  change facesLine reflect x y (Space.globalD1 F σ design.P (Demand.slot F design T b u)) = _
  rw [full_matrix]
  simp only [hb, hz .e (by simp [name, b, loop]), hz .a (by simp [name, b, loop]),
    hz .c (by simp [name, b, loop]), zero_add, zero_sub, add_zero, mul_zero]

/-- The candidate local to the second face has the same column
for both choices of the repeated operation in Example 11.14. -/
theorem column_c (t : F) :
    facesLine reflect x y (Demand.contribution F design T σ c ((line R R p).symm t)) =
      (0, t) := by
  let u := (line R R p).symm t
  have hc : entryAt reflect x y (Demand.slot F design T c u) .c = t :=
    (congrArg (line R R p) (Demand.slot_self F design T c u)).trans
      ((line R R p).apply_symm_apply t)
  have hz := entry_slot_other reflect x y c u
  change facesLine reflect x y (Space.globalD1 F σ design.P (Demand.slot F design T c u)) = _
  rw [full_matrix]
  simp only [hc, hz .e (by simp [name, c, loop]), hz .a (by simp [name, c, loop]),
    hz .b (by simp [name, c, loop]), zero_add, sub_zero, mul_zero, ite_self]

end SHIGURE.Ariadne.Network
