import Formal.SHIGURE.Part4.DeformationsObstructions.TotalDiff

/-! # The sign in the total differential of Section 12.4

The vertical sign is constant along a column and changes across a row.
This makes the two paths around each square cancel in the total complex. -/

namespace SHIGURE.Totalization.Grid
universe w
variable (B : Grid.{w})

/-- The vertical contribution to the square of the total differential
vanishes by additivity and the column complex identity. -/
theorem signed_twice (n q : ℕ) (x : B.X n q) :
    B.signed n (q+1) (B.signed n q x) = 0 := by
  rw [B.sign, B.sign, map_zsmul, B.vv, zsmul_zero, zsmul_zero]

/-- A horizontal step changes the sign of the vertical map, so the
commuting square for `Grid.v` anticommutes for `Grid.signed`. -/
theorem cancel (n q : ℕ) (x : B.X n q) :
    B.signed (n+1) q (B.h n q x) + B.h n (q+1) (B.signed n q x) = 0 := by
  rw [B.sign, B.sign, map_zsmul, B.hv, pow_succ, mul_neg_one, neg_zsmul, neg_add_cancel]

/-- In cover degree zero, the comparison from the internal complex
uses the original vertical differential. -/
theorem signed_zero (q : ℕ) (x : B.X 0 q) :
    B.signed 0 q x = B.v 0 q x := by
  rw [B.sign, pow_zero, one_zsmul]

end SHIGURE.Totalization.Grid
