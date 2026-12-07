import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalOrdinaryEndpointCompatibility
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalFixedEndpointDescent
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialTwoThreeDescentExamples

/-! # The whole externally fixed endpoint on the original D(2), D(3) cover -/

noncomputable section

namespace SHIGURE.PolynomialRealizations.SheafPolynomialTwoThreeDescentExamples
open CategoryTheory SemanticChanges
open ActualModelExamples SheafPolynomialQuadraticExamples

/-- The independent external identification uses the actual inverse chart model isomorphism. -/
def originalFixedEndpoint (r : Fin 2) :
    SheafPolynomialEndpointIso (Interpretation.identity theory) (localData.obj r)
      (globalModel.pullback (localCover.f r)) :=
  polynomialOrdinaryEndpoint (localModelIso r).symm

/-- The original selected parameter readout is the original fixed carrier mark. -/
theorem originalFixedEndpoint_parameter (r : Fin 2) :
    (originalFixedEndpoint r).onSort SortName.parameter = parameterMark r := rfl

/-- On D(3) the actual state readout uses the inverse of the nonidentity basis sign. -/
theorem originalFixedEndpoint_three_state :
    (originalFixedEndpoint 1).onSort SortName.state =
      (negativeIdentityIso ((localUnframed 1).str.carrier SortName.state)).symm := by
  change (sheafPolynomialCarrier SortName.state).mapIso (localModelIso 1).symm = _
  apply Iso.ext
  change (localModelIso 1).inv.onSort SortName.state = _
  change (localFrame 1 SortName.state).inv = _
  exact congrArg Iso.inv localFrame_three_state

/-- The external endpoint matches across all original overlap tests, through the actual full-datum comparison. -/
theorem originalFixedEndpoint_compatible :
    PolynomialFixedEndpointCompatible actualEquations (fun _ => 1) quadraticBounds localCover
      localData globalModel (Interpretation.identity theory) originalFixedEndpoint :=
  @polynomialOrdinaryEndpoint_compatible signature _ _ Unit actualEquations (fun _ => 1) quadraticBounds
    base localCover localData globalModel localDataIso.hom
    (fun r => (localModelIso r).symm) (fun _ => rfl)

/-- The new endpoint descent reconstructs the whole external identification on both actual charts. -/
theorem originalFixedEndpoint_descends :
    ∃! c : SheafPolynomialEndpointIso (Interpretation.identity theory)
      (polynomialDescendedModel actualEquations (fun _ => 1) quadraticBounds localCover localData) globalModel,
      ∀ r, c.pullback (localCover.f r) =
        polynomialNormalizedFixedEndpoint actualEquations (fun _ => 1) quadraticBounds localCover localData
          globalModel (Interpretation.identity theory) originalFixedEndpoint r :=
  polynomialFixedEndpoint_existsUnique actualEquations (fun _ => 1) quadraticBounds localCover localData
    globalModel (Interpretation.identity theory) originalFixedEndpoint (@originalFixedEndpoint_compatible)

end SHIGURE.PolynomialRealizations.SheafPolynomialTwoThreeDescentExamples
