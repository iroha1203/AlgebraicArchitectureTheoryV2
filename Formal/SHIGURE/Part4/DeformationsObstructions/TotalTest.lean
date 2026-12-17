import Formal.SHIGURE.Part4.DeformationsObstructions.TotalDiff

/-! # Testing the vertical sign in a commuting integer square -/

noncomputable section
namespace SHIGURE.Totalization
open CategoryTheory
universe w

namespace Test

/-- Each row and column starts with the identity and then has zero maps. -/
def line (n : ℕ) : ℤ →+ ℤ := if n = 0 then AddMonoidHom.id _ else 0

/-- Both paths across the first square have value one on one. -/
def square : Grid.{0} where
  X _ _ := AddCommGrpCat.of ℤ
  h p _ := line p
  v _ q := line q
  hh p _ x := by change line (p+1) _ = 0; simp [line]
  vv _ q x := by change line (q+1) _ = 0; simp [line]
  hv p q x := by
    change line p (line q x) = line q (line p x)
    simp only [line]
    split <;> split <;> simp

/-- The middle component has opposite signs. -/
theorem middle (a b : ℤ) :
    square.diff 1 0 (a,b) = ((0 : ℤ), b - a, (0 : ℤ)) := by
  change ((0 : ℤ) + 0, (-1 : ℤ) ^ 1 • a + b, (0 : ℤ) + (0 : ℤ)) = _
  simp [sub_eq_add_neg,add_comm]

/-- An unsigned sum would give two instead of the required zero. -/
theorem wrong : square.diff 1 0 ((1 : ℤ),(1 : ℤ)) ≠ ((0 : ℤ),(2 : ℤ),(0 : ℤ)) := by
  rw [middle]
  intro h
  exact (by decide : (1 : ℤ) - 1 ≠ 2) (congrArg (fun z : ℤ × ℤ × ℤ => z.2.1) h)

end Test

end SHIGURE.Totalization
