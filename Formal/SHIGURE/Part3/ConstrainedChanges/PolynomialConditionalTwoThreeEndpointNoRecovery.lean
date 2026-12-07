import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalOriginalCoverEndpointReader
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalOrdinaryEndpointCompatibility
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalTwoThreeEndpointIncompatibility

/-! # The wrong parameter sign cannot be recovered on the original cover -/

noncomputable section

namespace SHIGURE.PolynomialRealizations.SheafPolynomialTwoThreeDescentExamples
open AlgebraicGeometry CategoryTheory SchemeDescent SemanticChanges
open ActualModelExamples SheafPolynomialQuadraticExamples

local notation "A" => polynomialDescendedModel actualEquations (fun _ => 1) quadraticBounds localCover localData
local notation "a" => Interpretation.identity theory

/-- Read the whole model isomorphism underlying a hypothetical global endpoint. -/
private def recoveredModelIso (c : SheafPolynomialEndpointIso a A globalModel) :
    A ≅ globalModel :=
  SheafPolynomialHom.isoOfCarrierIso (SheafPolynomialHom.ofIdentityChange c.toChange) c.onSort (fun _ => rfl)

/-- Read that same underlying model isomorphism on the original cover member. -/
private def recoveredMemberModelIso (c : SheafPolynomialEndpointIso a A globalModel) (r : Fin 2) :
    localData.obj r ≅ globalModel.pullback (localCover.f r) :=
  (polynomialDescendedLocalModelIso actualEquations (fun _ => 1) quadraticBounds localCover localData r).symm ≪≫
    (sheafPolynomialModelPullback (localCover.f r)).mapIso (recoveredModelIso c)

/-- The underlying pulled-back model isomorphism is the one read by the original endpoint API. -/
private theorem recoveredMemberEndpoint (c : SheafPolynomialEndpointIso a A globalModel) (r : Fin 2) :
    originalCoverEndpoint actualEquations (fun _ => 1) quadraticBounds localCover localData globalModel a c r =
      polynomialOrdinaryEndpoint (recoveredMemberModelIso c r) := by
  apply SheafPolynomialEndpointIso.ext
  funext s
  apply Iso.ext
  exact (conjugateFixedEndpointSource_hom
    (polynomialDescendedLocalModelIso actualEquations (fun _ => 1) quadraticBounds localCover localData r).symm
    (c.pullback (localCover.f r)) s).trans rfl

/-- A whole endpoint cannot read the two original wrong-sign charts.
Its ordinary descent comparison would imply the rejected D(6) square. -/
theorem wrongFixedEndpoint_no_original_recovery :
    ¬ ∃ c : SheafPolynomialEndpointIso a A globalModel, ∀ r : Fin 2,
      originalCoverEndpoint actualEquations (fun _ => 1) quadraticBounds localCover localData globalModel a c r =
        wrongFixedEndpoint r := by
  rintro ⟨c, hc⟩
  let compare := fppfPolynomialComparison theory (fun _ => 1) quadraticBounds localCover
  let m : localData ⟶ compare.obj globalModel :=
    (polynomialDescendedComparisonIso actualEquations (fun _ => 1) quadraticBounds localCover localData).inv ≫
      compare.map (recoveredModelIso c).hom
  have compatible := polynomialOrdinaryEndpoint_compatible actualEquations (fun _ => 1) quadraticBounds localCover
    m (recoveredMemberModelIso c) (fun _ => rfl)
  have same : (fun r : Fin 2 => polynomialOrdinaryEndpoint (recoveredMemberModelIso c r)) = wrongFixedEndpoint :=
    funext (fun r => (recoveredMemberEndpoint c r).symm.trans (hc r))
  exact wrongFixedEndpoint_not_compatible (same ▸ compatible)

end SHIGURE.PolynomialRealizations.SheafPolynomialTwoThreeDescentExamples
