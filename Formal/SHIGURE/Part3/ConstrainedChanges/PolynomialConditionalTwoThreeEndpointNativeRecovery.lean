import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalOriginalCoverEndpointExactRecovery
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalTwoThreeEndpointPositive

/-! # Whole endpoint recovery on the original D(2), D(3) cover -/

noncomputable section

namespace SHIGURE.PolynomialRealizations.SheafPolynomialTwoThreeDescentExamples
open AlgebraicGeometry CategoryTheory SemanticChanges
open ActualModelExamples SheafPolynomialQuadraticExamples

local notation "A" => polynomialDescendedModel actualEquations (fun _ => 1) quadraticBounds localCover localData
local notation "a" => Interpretation.identity theory
local notation "τ" => Iso.refl theory
local notation "hτ" => Theory.ofInterpretation_id theory

/-- The unique descended endpoint recovers the original two local
identifications, including the D(3) state sign, and their whole native
isomorphisms on every test of the two original schemes. -/
theorem originalFixedEndpoint_recovers_native :
    ∃! c : SheafPolynomialEndpointIso a A globalModel,
      (∀ r : Fin 2,
        originalCoverEndpoint actualEquations (fun _ => 1) quadraticBounds localCover localData globalModel a c r =
          originalFixedEndpoint r) ∧
      ∀ (r : Fin 2) (Y : Scheme) (g : Y ⟶ localCover.X r),
        c.toTheoryNativeIso (𝟙 theory) hτ Y (g ≫ localCover.f r) =
          originalCoverLocalNativeEndpoint actualEquations (fun _ => 1) quadraticBounds localCover localData
            globalModel a τ hτ r (originalFixedEndpoint r) Y g :=
  originalCoverEndpoint_existsUnique_native actualEquations (fun _ => 1) quadraticBounds localCover localData
    globalModel a τ hτ originalFixedEndpoint originalFixedEndpoint_compatible

end SHIGURE.PolynomialRealizations.SheafPolynomialTwoThreeDescentExamples
