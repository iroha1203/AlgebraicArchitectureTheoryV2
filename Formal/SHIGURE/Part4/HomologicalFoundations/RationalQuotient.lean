import Formal.SHIGURE.Part4.HomologicalFoundations.RationalRegular
import Formal.SHIGURE.Part4.HomologicalFoundations.RationalHeight
import Formal.SHIGURE.Part4.HomologicalFoundations.RationalDimension

/-! # Regular quotients of polynomial local rings (Lemma C.2) -/

namespace SHIGURE.RationalPoint
open RingTheory Sequence
variable {k ι : Type*} [Field k] [Finite ι] (x : ι → k)

/-- Lemma C.2 at a rational point of affine space. Any model of the
localization can be used. The hypotheses of the local dimension formula
come from the polynomial algebra and the localization itself. -/
theorem regular_dimension {R : Type*} [CommRing R] [Algebra (MvPolynomial ι k) R]
    [IsLocalization.AtPrime R (pointIdeal x)] (rs : List R) (hr : IsRegular R rs) :
    rs.length ≤ Nat.card ι ∧
      ringKrullDim (R ⧸ Ideal.ofList rs) = ↑(Nat.card ι - rs.length) := by
  letI := IsLocalization.AtPrime.isLocalRing R (pointIdeal x)
  letI := IsLocalization.isNoetherianRing (pointIdeal x).primeCompl R inferInstance
  exact quotient_dimension (local_dimension x R) rs hr

/-- The same computation with the individual quotient conditions of C.2. -/
theorem dimension_of_nonZeroDivisors {R : Type*} [CommRing R] [Algebra (MvPolynomial ι k) R]
    [IsLocalization.AtPrime R (pointIdeal x)] (rs : List R)
    (h : ∀ i (hi : i < rs.length), Ideal.Quotient.mk (Ideal.ofList (rs.take i)) rs[i] ∈
      nonZeroDivisors (R ⧸ Ideal.ofList (rs.take i)))
    (hne : Nontrivial (R ⧸ Ideal.ofList rs)) :
    rs.length ≤ Nat.card ι ∧
      ringKrullDim (R ⧸ Ideal.ofList rs) = ↑(Nat.card ι - rs.length) :=
  regular_dimension x rs ((regular_iff rs).mpr ⟨h, hne⟩)

end SHIGURE.RationalPoint
