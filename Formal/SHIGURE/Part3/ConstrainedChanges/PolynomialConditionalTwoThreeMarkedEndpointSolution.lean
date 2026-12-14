import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalOriginalMarkedEndpointSolution
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalTwoThreeMarkedEndpointProbe

/-! # The original D(2), D(3) change satisfies its polynomial endpoint condition -/

noncomputable section

namespace SHIGURE.PolynomialRealizations.SheafPolynomialTwoThreeDescentExamples

open AlgebraicGeometry CategoryTheory SemanticChanges
open SHIGURE.ConstrainedChanges ActualModelExamples SheafPolynomialQuadraticExamples

/-- Frame the three source sorts simultaneously for the chartwise solution condition of Equation
(8.1). -/
local instance twoThreeConditionalSourceFinite : Finite signature.SortType := twoThreeSharedSortFinite
/-- Finiteness of the fixed theory's sorts lets the same affine charts test the target in Equation
(8.1). -/
local instance twoThreeConditionalTargetFinite : Finite theory.signature.SortType := twoThreeSharedSortFinite

local notation "R" => fun _ : signature.SortType => 1
local notation "A" => polynomialDescendedModel actualEquations R quadraticBounds localCover localData
local notation "a" => Interpretation.identity theory
local notation "Cᵣ" => sharedEndpointFrameCover actualEquations R quadraticBounds localCover localData globalModel
local notation "Native" => LocallyFreePolynomialModels base theory
/-- Use the category of locally free quadratic models to construct the original change and its
source projection in Construction 8.8. -/
local instance twoThreeOriginalModeCategory : Category Native :=
  LocallyFreePolynomialModels.category (X := base) (T := theory)

local notation "forward" => fun _ : Unit => twoThreeForwardGlobalProbe
local notation "reverse" => fun _ : Unit => twoThreeReverseGlobalProbe
/-- Map the probe's integer coefficients into the base sections to evaluate the original signed
solution in Equation (8.1). -/
private abbrev probeCoefficients : ℤ →+* Γ(base, ⊤) :=
  Int.castRingHom _

local notation "coeff" => probeCoefficients
local notation "p" => twoThreeEndpointProbePolynomial

/-- The actual source readout of all locally free changes and commuting comparisons. -/
def twoThreeMarkedSourceReadout : ChangeGroupoid Native ⥤ Native :=
  Core.inclusion _ ⋙ Arrow.leftFunc

/-- The original noninvertible change in the locally free model category.
Its source is the same global model used by the signed endpoint recovery. -/
noncomputable def twoThreeMarkedOriginalRecord : ChangeGroupoid Native :=
  SemanticChanges.change Native
    (LocallyFreePolynomialModels.boundedChangeHomEquiv a A A
      (polynomialMixedDescendedChange actualEquations actualEquations R R quadraticBounds quadraticBounds
        localCover localData localData a localPrimitiveChange localMixedCompatible))

/-- For the source choice in Construction 8.8, reading the change descended from `D(2)` and
`D(3)` reduces to its bounded source in the locally free model category. -/
theorem twoThreeMarkedOriginalRecord_source :
    twoThreeMarkedSourceReadout.obj twoThreeMarkedOriginalRecord = LocallyFreePolynomialModels.ofBounded A :=
  rfl

/-- The prescribed nonconstant polynomial of the forward and inverse state
maps reads two on the original shared charts. The conditional solution
retains the same original nonlinear change and descended endpoint. -/
theorem twoThreeMarkedOriginalEndpoint_solution :
    ∃ whole : SheafPolynomialEndpointIso a A globalModel,
      originalCoverEndpoint actualEquations R quadraticBounds localCover localData globalModel a whole =
        originalFixedEndpoint ∧
        ∃ result : EvaluatedFiber
          (markedEndpointProbeEvaluation twoThreeMarkedSourceReadout SortName.state
            ((A).str.carrier SortName.state)
            ((LocallyFreePolynomialModels.ofBounded globalModel).interpretationPullback a) forward reverse coeff p)
          {value | ∀ i : (Cᵣ).I₀, ((Cᵣ).f i).appTop value = 1 + 1},
          result.fst = boundedMarkedEndpointObj twoThreeMarkedSourceReadout SortName.state
            twoThreeMarkedOriginalRecord twoThreeMarkedOriginalRecord_source whole ∧
            ∀ i : (Cᵣ).I₀,
              MvPolynomial.eval₂ (((Cᵣ).f i).appTop.hom.comp coeff)
                (nativeEndpointProbeValues whole SortName.state forward reverse ((Cᵣ).f i)) p = 1 + 1 := by
  obtain ⟨whole, recovers, solution, same, native⟩ :=
    originalMarkedEndpoint_exists_solution actualEquations R quadraticBounds localCover localData globalModel a
      twoThreeMarkedSourceReadout twoThreeMarkedOriginalRecord twoThreeMarkedOriginalRecord_source
      originalFixedEndpoint SortName.state forward reverse coeff p twoThreeSharedEndpoint_pairwise
      (fun i => {value : Γ((Cᵣ).X i, ⊤) | value = 1 + 1}) twoThreeGlobalProbe_chartValue
  exact ⟨whole, recovers, solution, same, fun i => (native i).trans (twoThreeGlobalProbe_chartValue i)⟩

end SHIGURE.PolynomialRealizations.SheafPolynomialTwoThreeDescentExamples
