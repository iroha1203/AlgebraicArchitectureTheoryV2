import Formal.SHIGURE.Part4.Ariadne.FiberInputMap

/-! # The mapping cone in Theorem 11.21

## Implementation notes

Use the sign and order of Section 16.2 on every nonnegative degree.
The input complexes vanish in negative degrees, so the only nonzero
term that can remain below zero is the source in degree zero.
Its differential still has both components.
 -/

noncomputable section
namespace SHIGURE.Ariadne.Recovery
open CategoryTheory
universe u
variable {C D E : CochainComplex Ab.{u} ℕ} {δ : C.X 2}

namespace Cone

/-- The terms of the cone, with the zero summands in negative degrees suppressed. -/
def term (C D : CochainComplex Ab.{u} ℕ) : ℤ → Ab.{u}
  | .ofNat n => AddCommGrpCat.of (D.X n × C.X (n + 1))
  | .negSucc 0 => C.X 0
  | .negSucc (_ + 1) => AddCommGrpCat.of PUnit

variable (F : C ⟶ D)

/-- The two summands of the differential in nonnegative degrees. -/
def positive (n : ℕ) : (D.X n × C.X (n+1)) →+ (D.X (n+1) × C.X (n+2)) where
  toFun x := (D.d n (n+1) x.1 + F.f (n+1) x.2, -C.d (n+1) (n+2) x.2)
  map_zero' := by simp
  map_add' x y := by
    ext <;> simp [add_add_add_comm]
    exact add_comm _ _

/-- The differential at minus one, retaining the minus sign on the source. -/
def bottom : C.X 0 →+ (D.X 0 × C.X 1) where
  toFun a := (F.f 0 a, -C.d 0 1 a)
  map_zero' := by simp
  map_add' a b := by simp; exact add_comm _ _

/-- Consecutive maps in the full integer grading. -/
def diff : ∀ i : ℤ, term C D i ⟶ term C D (i + 1)
  | .ofNat n => AddCommGrpCat.ofHom (positive F n)
  | .negSucc 0 => AddCommGrpCat.ofHom (bottom F)
  | .negSucc (_ + 1) => 0

end Cone

end SHIGURE.Ariadne.Recovery
