import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalTwoThreeIndependentStateMark
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateNativePinFunctor
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFramedMode
import Formal.SHIGURE.Part3.SemanticChanges.TotalEndpointCartesian

/-! # The same whole signed external endpoint in the actual native total category -/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.StateProbeExample

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates
open ActualModelExamples SheafPolynomialTwoThreeDescentExamples

/-- The native theory of the same independently specified quadratic diagram. -/
abbrev chartTheory := polynomialCandidateVertexTheory stateSpec .source

/-- The actual local source of the original signed external endpoint. -/
abbrev chartNativeSource (i : Fin 2) : TotalCategory (sheafPolynomialDiagramSemantics (localCover.X i)) :=
  ⟨chartTheory, LocallyFreePolynomialModels.ofBounded (localModel i)⟩

/-- The independently fixed target of the same external endpoint. -/
abbrev chartNativeTarget (i : Fin 2) : TotalCategory (sheafPolynomialDiagramSemantics (localCover.X i)) :=
  ⟨chartTheory, LocallyFreePolynomialModels.ofBounded (localUnframed i)⟩

/-- Combine the identity theory map with the signed endpoint identification to construct the total
isomorphism required by Construction 8.8. -/
private def chartAlphaData (i : Fin 2) :
    TotalEndpointIso (sheafPolynomialDiagramSemantics (localCover.X i))
      (chartNativeSource i) (chartNativeTarget i) where
  theoryIso := Iso.refl chartTheory
  stateIso := endpointModeIsoEquiv (Interpretation.identity theory) (localModel i)
    (localUnframed i) (originalFixedEndpoint i)

/-- Keep both original arrows of the actual signed α in the native category. -/
def chartNativeAlpha (i : Fin 2) : chartNativeSource i ≅ chartNativeTarget i :=
  (chartAlphaData i).toIso

/-- The native action of the whole α takes the original state frame to that
frame followed by the actual original signed state identification. -/
theorem chartNativeAlpha_pin (i : Fin 2) :
    (PolynomialCandidateNativePins.functor (Marked.freeModuleSheaf (localCover.X i) 1)).map
      (chartNativeAlpha i).hom ⟨SortName.state, (chartStateFrame i).hom⟩ =
        ⟨SortName.state, (chartStateFrame i ≪≫ (originalFixedEndpoint i).onSort SortName.state).hom⟩ :=
  PolynomialCandidateNativePins.map_representative
    (Marked.freeModuleSheaf (localCover.X i) 1)
    (T := chartTheory) (U := chartTheory)
    (LocallyFreePolynomialModels.ofBounded (localModel i))
    (LocallyFreePolynomialModels.ofBounded (localUnframed i))
    (Interpretation.identity theory) (chartAlphaData i).stateIso.hom
    SortName.state (chartStateFrame i).hom

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.StateProbeExample
