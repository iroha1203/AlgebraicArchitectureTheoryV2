import Formal.SHIGURE.Part6.IntegerSmithNormalForm.Diagonal
import Formal.SHIGURE.Part6.IntegerSmithNormalForm.Isolation

/-! # Finite diagonalization with a divisibility chain

## Implementation notes

Well-founded pivot improvement is internal to Strategy.isolate. This outer
recursion removes one row and one column at each nonzero stage. A common
divisor survives every matrix multiplication, so in particular it divides
the new first entry after the recursive changes of basis. This is the
divisibility assertion of Lemmas 19.6 and 21.24.
-/

namespace SHIGURE.Smith

open Matrix
universe u
variable {R : Type u} [CommRing R] {m n : ℕ}

/-- Every common divisor survives both changes of basis in (19.4). -/
theorem Transform.dvd {A B : Mat R m n} (f : Transform A B) {a : R}
    (h : ∀ i j, a ∣ A i j) (i j) : a ∣ B i j := by
  simp only [← f.equation, Matrix.mul_apply]
  exact Finset.dvd_sum fun k _ => dvd_mul_of_dvd_left
    (Finset.dvd_sum fun l _ => dvd_mul_of_dvd_right (h l k) _) _

/-- A computed instance of (19.4) or (21.16), with invertible coordinate changes. -/
structure Form (D : Arithmetic R) (A : Mat R m n) where
  /-- The resulting rectangular matrix. -/
  mat : Mat R m n
  /-- Both forward and inverse coordinate changes. -/
  change : Transform A mat
  /-- All nonzero factors with their order and the shape of the remaining zeros. -/
  diag : Diagonal D mat

namespace Form

/-- Stop at a zero matrix of any dimensions. -/
def ofZero (D : Arithmetic R) (A : Mat R m n) (h : A = 0) : Form D A :=
  ⟨0, ⟨1, 1, by simp [h]⟩, Diagonal.zero D m n⟩

/-- Reassemble the transformation and extend the divisibility chain by one factor. -/
def extend {D : Strategy R} {A B : Mat R (m+1) (n+1)}
    (f : Transform A B) (s : Split D B) (t : Form D.toArithmetic s.rest) :
    Form D.toArithmetic A :=
  ⟨border s.pivot t.mat, (f.trans s.change).trans (t.change.border s.pivot),
    t.diag.cons s.pivot s.normal (t.change.dvd s.divides)⟩

/-- The padded diagonal entry formula directly on the two-sided product. -/
theorem equation {D : Arithmetic R} {A : Mat R m n} (f : Form D A) (i j) :
    (f.change.left.val * A * f.change.right.val) i j = if i.val = j.val then
      (if h : i.val < f.diag.rank then f.diag.entries ⟨i.val, h⟩ else 0) else 0 := by
  rw [f.change.equation]
  exact f.diag.apply i j

end Form

/-- Lemmas 19.6 and 21.24, structural recursion after isolating each pivot. -/
def Strategy.reduce [DecidableEq R] (D : Strategy R) :
    ∀ {m n} (A : Mat R m n), Form D.toArithmetic A
  | 0, _, A => Form.ofZero _ A (by ext i; exact Fin.elim0 i)
  | _+1, 0, A => Form.ofZero _ A (by ext i j; exact Fin.elim0 j)
  | m+1, n+1, A =>
    match scanBlock (fun i j => A i j = 0) with
    | .inl h => Form.ofZero _ A (Matrix.ext h)
    | .inr x =>
      let r := D.toArithmetic.start A x.val.1 x.val.2 x.property
      let s := D.isolate r.mat r.spec
      Form.extend r.change s (D.reduce s.rest)

end SHIGURE.Smith
