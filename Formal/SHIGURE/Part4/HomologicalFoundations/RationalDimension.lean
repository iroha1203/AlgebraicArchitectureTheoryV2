import Mathlib.RingTheory.KrullDimension.Regular

/-!
# Dimension after a regular sequence (Appendix C.2)

Keep the inequality on the length so natural subtraction does not hide
a possible excess of equations over the dimension.
-/

namespace SHIGURE.RationalPoint
open RingTheory Sequence

/-- Extract the finite numerical dimension from the additive formula. -/
theorem dimension_sub {d : WithBot ℕ∞} {r n : ℕ} (h : d + r = n) :
    r ≤ n ∧ d = ↑(n - r) := by
  cases d with
  | bot => simp at h
  | coe d =>
    replace h : d + (r : ℕ∞) = n := by exact_mod_cast h
    induction d using ENat.recTopCoe with
    | top => simp at h
    | coe m =>
      have hm : m + r = n := by exact_mod_cast h
      subst n
      simp
      exact_mod_cast rfl

/-- A regular sequence in a Noetherian local ring of dimension n has
length at most n and cuts dimension by exactly its length. -/
theorem quotient_dimension {R : Type*} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    {n : ℕ} (h : ringKrullDim R = n) (rs : List R) (hr : IsRegular R rs) :
    rs.length ≤ n ∧ ringKrullDim (R ⧸ Ideal.ofList rs) = ↑(n - rs.length) :=
  dimension_sub ((ringKrullDim_add_length_eq_ringKrullDim_of_isRegular rs hr).trans h)

end SHIGURE.RationalPoint
