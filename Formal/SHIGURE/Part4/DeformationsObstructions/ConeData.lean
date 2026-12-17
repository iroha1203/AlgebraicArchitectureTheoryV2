import Formal.SHIGURE.Part4.DeformationsObstructions.ConeSupport
import Mathlib.Algebra.BigOperators.Fin

/-! # The ordered cochains of a single supported cell

## Implementation notes

The coordinate of a given cell is present only if all vertices of the
simplex contain it. Recording the support proof as an argument avoids
adding an artificial group of values on unsupported simplices. A function
on every simplex would need a separate condition requiring those entries
to be zero, including after each application of the contraction.
-/

noncomputable section
namespace SHIGURE.Cech.Cone
open CategoryTheory Opposite
universe u v w t r
variable {I : Type u} [LinearOrder I] {n : ℕ} {i : I}
variable {S : Set I} {G : Type w} [AddCommGroup G]

/-- Values for the given cell are required exactly on the simplices
in which this cell occurs. -/
abbrev Row (S : Set I) (G : Type w) (n : ℕ) :=
  ∀ s : Simplex I n, Supported S s → G

/-- The componentwise alternating differential. -/
def d (x : Row S G n) : Row S G (n+1) := fun s h =>
  ∑ k : Fin (n+2), (-1 : ℤ)^k.val • x (face s k) (h.face k)

/-- Contract towards an available vertex. A repeated first vertex
is a degenerate insertion and gives zero. -/
def lower (hi : i ∈ S) (x : Row S G (n+1)) : Row S G n := fun s hs =>
  if h : i < s 0 then x (prepend s h) (hs.extend hi h) else 0

/-- Compute a genuine insertion. -/
theorem lower_of_lt (hi : i ∈ S) (x : Row S G (n+1)) (s : Simplex I n)
    (hs : Supported S s) (h : i < s 0) :
    lower hi x s hs = x (prepend s h) (hs.extend hi h) := dif_pos h

/-- Zero for a repeated first index. -/
theorem lower_of_eq (hi : i ∈ S) (x : Row S G (n+1)) (s : Simplex I n)
    (hs : Supported S s) (h : i = s 0) :
    lower hi x s hs = 0 := dif_neg (not_lt_of_ge h.ge)

omit [AddCommGroup G] in
/-- Equal supported simplices read the same value. -/
theorem row_eq (x : Row S G n) {s t : Simplex I n} (hs : Supported S s)
    (ht : Supported S t) (e : s = t) : x s hs = x t ht := by
  subst t
  rfl

end SHIGURE.Cech.Cone
