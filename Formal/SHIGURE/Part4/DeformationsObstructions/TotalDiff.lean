import Formal.SHIGURE.Part4.DeformationsObstructions.TotalData

/-! # Total differential with sign from the cover degree -/

noncomputable section
namespace SHIGURE.Totalization
open CategoryTheory
universe w

namespace Grid
variable (B : Grid.{w})

/-- Inclusion of the remaining diagonal after the first summand. -/
def rest (n q : ℕ) : B.diag n (q+1) →+ B.diag (n+1) q :=
  AddMonoidHom.inr (B.X (n+1) q) (B.diag n (q+1))

/-- The horizontal and signed vertical images of the leading entry. -/
def split (n q : ℕ) : B.X n q →+ B.diag (n+1) q :=
  (B.h n q).prod ((B.top n (q+1)).comp (B.signed n q))

/-- Total differential on a diagonal, including all the terms above a cutoff q. -/
def diff : ∀ n q, B.diag n q →+ B.diag (n+1) q
  | 0, q => B.split 0 q
  | n+1, q => (B.split (n+1) q).coprod ((B.rest (n+1) q).comp (diff n (q+1)))

/-- Reading the vertical entry uses the sign from the horizontal degree. -/
theorem sign (n q : ℕ) (a : B.X n q) : B.signed n q a = ((-1 : ℤ)^n) • B.v n q a := rfl

/-- The differential on a leading component. -/
theorem diff_top (n q : ℕ) (a : B.X n q) :
    B.diff n q (B.top n q a) = B.split n q a := by
  cases n with
  | zero => rfl
  | succ n =>
    change B.split (n+1) q a + B.rest (n+1) q (B.diff n (q+1) 0) = _
    rw [map_zero,map_zero,add_zero]

/-- Above the cutoff the remaining components form a subcomplex with degree shift. -/
theorem diff_rest (n q : ℕ) (b : B.diag n (q+1)) :
    B.diff (n+1) q (B.rest n q b) = B.rest (n+1) q (B.diff n (q+1) b) := by
  change B.split (n+1) q 0 + B.rest (n+1) q (B.diff n (q+1) b) = _
  rw [map_zero,zero_add]

end Grid

end SHIGURE.Totalization
