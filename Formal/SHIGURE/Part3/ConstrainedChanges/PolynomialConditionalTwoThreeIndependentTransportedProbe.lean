import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalTwoThreeIndependentNativeAlpha
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalTwoThreeOriginalEndpointProbes
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalNativeFullPinProbe

/-! # The original signed probe in the prescribed independent fixed frame -/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.StateProbeExample

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates
open ActualModelExamples SheafPolynomialTwoThreeDescentExamples

/-- Change only the source coordinates of the original forward state probe. -/
def chartProbeForward (i : Fin 2) (s : (chartNativeTarget i).base.obj.signature.SortType) (_ : Unit) :
    EndpointScalarProbe (Marked.freeModuleSheaf (localCover.X i) 1) ((chartNativeTarget i).fiber.str.carrier s) :=
  (twoThreeOriginalMemberStateProbe i).transport (chartStateFrame i).symm (Iso.refl _)

/-- Use the inverse of the same source coordinate identification for the
original reverse state probe. -/
def chartProbeReverse (i : Fin 2) (s : (chartNativeTarget i).base.obj.signature.SortType) (_ : Unit) :
    EndpointScalarProbe ((chartNativeTarget i).fiber.str.carrier s) (Marked.freeModuleSheaf (localCover.X i) 1) :=
  (twoThreeOriginalMemberStateProbe i).transport (Iso.refl _) (chartStateFrame i).symm

/-- The native output pin comes from applying the same original α to the
independently prescribed state frame. -/
def chartTransportedPinIso (i : Fin 2) :
    Marked.freeModuleSheaf (localCover.X i) 1 ≅ (chartNativeTarget i).fiber.str.carrier SortName.state :=
  chartStateFrame i ≪≫ (originalFixedEndpoint i).onSort SortName.state

/-- The actual output pin bundles that same map together with its original
sort and its invertibility. -/
def chartTransportedPin (i : Fin 2) :
    PolynomialCandidateNativePins.FullPoints (Marked.freeModuleSheaf (localCover.X i) 1)
      (chartNativeTarget i) :=
  ⟨⟨SortName.state, (chartTransportedPinIso i).hom⟩, inferInstance⟩

/-- Recover the framed signed isomorphism from its invertible pin so the probe transport formula
applies in Construction 8.8. -/
private theorem chartTransportedPin_asIso (i : Fin 2) :
    asIso (chartTransportedPinIso i).hom = chartTransportedPinIso i :=
  Iso.ext rfl

/-- Evaluating the transported full pin recovers the original same polynomial
on both arrows of the actual signed identification. -/
theorem chartTransportedPin_value (i : Fin 2) :
    PolynomialCandidateNativePins.fullPinProbeValue (chartProbeForward i) (chartProbeReverse i)
        (Int.castRingHom (Γ(localCover.X i, ⊤))) twoThreeEndpointProbePolynomial (chartTransportedPin i) =
      twoThreeOriginalMemberProbeValue i := by
  change endpointPolynomialProbeValue (asIso (chartTransportedPinIso i).hom)
    (chartProbeForward i SortName.state) (chartProbeReverse i SortName.state)
    (Int.castRingHom (Γ(localCover.X i, ⊤))) twoThreeEndpointProbePolynomial =
      twoThreeOriginalMemberProbeValue i
  rw [chartTransportedPin_asIso]
  simpa only [chartTransportedPinIso, chartProbeForward, chartProbeReverse,
    Iso.trans_refl, twoThreeOriginalMemberProbeValue] using
    endpointPolynomialProbeValue_transport ((originalFixedEndpoint i).onSort SortName.state)
      (fun _ : Unit => twoThreeOriginalMemberStateProbe i) (fun _ : Unit => twoThreeOriginalMemberStateProbe i)
      (Int.castRingHom (Γ(localCover.X i, ⊤))) twoThreeEndpointProbePolynomial
      (chartStateFrame i).symm (Iso.refl _)

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.StateProbeExample
