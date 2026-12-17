import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Group.Prod

/-! # The two differentials in Section 12.4

## Implementation notes

The first coordinate is the ordered cover degree, the second the internal
degree. We use commuting squares and introduce the sign in the total
differential. Peeling off the term of highest cover degree identifies the
rest with the next diagonal in the vertically truncated diagram. -/

noncomputable section
namespace SHIGURE.Totalization
open CategoryTheory
universe w

/-- A commuting first-quadrant double complex of abelian groups. -/
structure Grid where
  /-- Group in bidegree (p,q). -/
  X : ℕ → ℕ → Ab.{w}
  /-- Horizontal differential. -/
  h : ∀ p q, X p q →+ X (p+1) q
  /-- Vertical differential before insertion of the sign. -/
  v : ∀ p q, X p q →+ X p (q+1)
  /-- Horizontal square. -/
  hh : ∀ p q x, h (p+1) q (h p q x) = 0
  /-- Vertical square. -/
  vv : ∀ p q x, v p (q+1) (v p q x) = 0
  /-- Horizontal and vertical differentials commute. -/
  hv : ∀ p q x, h p (q+1) (v p q x) = v (p+1) q (h p q x)

namespace Grid
variable (B : Grid.{w})

/-- The finite diagonal from (n,q) to (0,q+n), with no padding. -/
def diag : ℕ → ℕ → Ab.{w}
  | 0, q => B.X 0 q
  | n+1, q => AddCommGrpCat.of (B.X (n+1) q × diag n (q+1))

/-- Include the summand of highest cover degree. -/
def top : ∀ n q, B.X n q →+ B.diag n q
  | 0, _ => AddMonoidHom.id _
  | n+1, q => AddMonoidHom.inl (B.X (n+1) q) (B.diag n (q+1))

/-- The signed vertical differential in cover degree p. -/
def signed (p q : ℕ) : B.X p q →+ B.X p (q+1) :=
  ((-1 : ℤ)^p) • B.v p q

end Grid

end SHIGURE.Totalization
