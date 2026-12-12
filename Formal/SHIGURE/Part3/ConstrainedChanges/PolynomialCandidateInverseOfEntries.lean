import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalExtraWitnessUniqueness

/-! # Inverse variables under entrywise coefficient change

## Implementation notes

The target readout need only agree entry by entry. The unit value
can change under coefficient transport, so compare its two inverses
only after evaluating the transported polynomial.
-/

universe u
noncomputable section

namespace SHIGURE.SemanticChanges.CompletionCandidates.PolynomialDiagramSpec.RawData

open MvPolynomial

variable {k R S : Type u} [CommRing k] [CommRing R] [CommRing S]
    [Algebra k R] [Algebra k S] {P : PolynomialDiagramSpec k}
    {x : P.RawData R} {y : P.RawData S} (f : R →ₐ[k] S)
    (entries : ∀ i, y.coordinates i = f (x.coordinates i))

include entries

/-- In Theorem 8.6 all original polynomials of Definition 8.5
follow the given ring map when the raw entries do. -/
theorem aeval_of_entries (p : MvPolynomial P.Coordinate k) :
    aeval y.coordinates p = f (aeval x.coordinates p) := by
  have coeff : y.coordinates = (x.mapCoefficients f).coordinates := by
    rw [x.mapCoefficients_coordinates f]
    exact funext entries
  rw [coeff, x.mapCoefficients_aeval]

/-- The re-extracted inverse variable in Theorem 8.6 is exactly
the image of the original one, also for a nonflat map. -/
theorem OriginalExtraWitness.inverse_of_entries
    (a : x.OriginalExtraWitness) (b : y.OriginalExtraWitness) (i : P.UnitName) :
    b.inverse i = f (a.inverse i) := by
  apply (b.conditions.unit i).mul_right_cancel
  rw [b.inverse_mul, aeval_of_entries f entries, ← map_mul, a.inverse_mul, map_one]

end SHIGURE.SemanticChanges.CompletionCandidates.PolynomialDiagramSpec.RawData
