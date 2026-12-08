import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialDiagramCoefficientTransport

/-! # Additional polynomial conditions on independent original readouts -/

universe u
noncomputable section

namespace SHIGURE.SemanticChanges.CompletionCandidates.PolynomialDiagramSpec.RawData

open MvPolynomial

variable {k R S : Type u} [CommRing k] [CommRing R] [CommRing S]
    [Algebra k R] [Algebra k S] {P : PolynomialDiagramSpec k}

/-- The extra locus is evaluated on the original scalar readout. A proof
uses only the original equalities and units on that readout. -/
structure OriginalExtraConditions (x : P.RawData R) : Prop where
  equation (i : P.EquationName) : aeval x.coordinates (P.extraEquation i) = 0
  unit (i : P.UnitName) : IsUnit (aeval x.coordinates (P.unitValue i))

/-- These are exactly the scalar equation and chosen inverse records required
by the candidate. Their index and coordinate data are unchanged. -/
structure OriginalExtraWitness (x : P.RawData R) where
  equation (i : P.EquationName) : aeval x.coordinates (P.extraEquation i) = 0
  inverse : P.UnitName → R
  inverse_mul (i : P.UnitName) : inverse i * aeval x.coordinates (P.unitValue i) = 1

variable {x : P.RawData R}

/-- An independent semantic unit evaluation supplies the inverse without
requiring any preexisting candidate or auxiliary inverse input. -/
noncomputable def OriginalExtraConditions.toWitness (h : x.OriginalExtraConditions) :
    x.OriginalExtraWitness where
  equation := h.equation
  inverse i := ↑((h.unit i).unit⁻¹)
  inverse_mul i := (h.unit i).val_inv_mul

/-- The exact polynomial evaluations and their unit properties specialize
along arbitrary original coefficient maps. -/
theorem OriginalExtraConditions.mapCoefficients (h : x.OriginalExtraConditions) (f : R →ₐ[k] S) :
    (x.mapCoefficients f).OriginalExtraConditions where
  equation i := by rw [x.mapCoefficients_aeval, h.equation, map_zero]
  unit i := by
    rw [x.mapCoefficients_aeval]
    exact (h.unit i).map f.toMonoidHom

/-- The evaluated signed inverse is transported entrywise through the same
coefficient homomorphism. -/
noncomputable def OriginalExtraWitness.mapCoefficients (h : x.OriginalExtraWitness) (f : R →ₐ[k] S) :
    (x.mapCoefficients f).OriginalExtraWitness where
  equation i := by rw [x.mapCoefficients_aeval, h.equation, map_zero]
  inverse i := f (h.inverse i)
  inverse_mul i := by rw [x.mapCoefficients_aeval, ← map_mul, h.inverse_mul, map_one]

end SHIGURE.SemanticChanges.CompletionCandidates.PolynomialDiagramSpec.RawData
