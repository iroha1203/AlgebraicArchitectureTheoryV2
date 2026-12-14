import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalTwoThreeIndependentProbeValue

/-! # The original gated value on the very same transported module isomorphism -/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.StateProbeExample

open AlgebraicGeometry CategoryTheory RealizationFamilies PolynomialRealizations
open PolynomialCandidateIndexedExecution ActualModelExamples SheafPolynomialTwoThreeDescentExamples

attribute [local instance] chartNativeGroupoid

/-- Recover the given transported isomorphism from its forward map to compare the affine probe with
the admitted value in Equation (8.1). -/
private theorem readout_iso (i : Fin 2) :
    (asIso (chartTransportedPinIso i).hom) = chartTransportedPinIso i :=
  Iso.ext rfl

/-- The isomorphism used for the rectangular chart is the actual original
labelled state pin carried through the whole signed identification. Its
forward-and-inverse probe is the native conditional value. -/
theorem chartTransportedPinIso_native_value (i : Fin 2) :
    endpointPolynomialProbeValue (chartTransportedPinIso i)
      (chartProbeForward i SortName.state) (chartProbeReverse i SortName.state)
      (Int.castRingHom (Γ(localCover.X i, ⊤))) twoThreeEndpointProbePolynomial =
        ((chartGatedObservation i).obj (chartGatedEndpoint i)).as := by
  have whole : endpointPolynomialProbeValue (asIso (chartTransportedPinIso i).hom)
      (chartProbeForward i SortName.state) (chartProbeReverse i SortName.state)
      (Int.castRingHom (Γ(localCover.X i, ⊤))) twoThreeEndpointProbePolynomial =
        twoThreeOriginalMemberProbeValue i := chartTransportedPin_value i
  rw [readout_iso] at whole
  exact whole.trans (chartGatedObservation_value i).symm

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.StateProbeExample
