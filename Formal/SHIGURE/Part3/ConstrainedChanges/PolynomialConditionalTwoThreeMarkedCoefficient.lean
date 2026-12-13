import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalMarkedProbeCoefficientFiber
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalTwoThreeMarkedEndpointSolution

/-! # The original signed endpoint evaluated on each actual affine test -/

noncomputable section
namespace SHIGURE.PolynomialRealizations.SheafPolynomialTwoThreeDescentExamples

open AlgebraicGeometry CategoryTheory SemanticChanges
open SHIGURE.ConstrainedChanges ActualModelExamples SheafPolynomialQuadraticExamples

/-- Use finiteness of the quadratic source sorts to frame all source carriers on the coefficient
tests of Corollary 8.9. -/
local instance twoThreeCoefficientSourceFinite : Finite signature.SortType := twoThreeSharedSortFinite
/-- Use the same finite sort set for the fixed target theory when refining the coefficient tests of
Corollary 8.9. -/
local instance twoThreeCoefficientTargetFinite : Finite theory.signature.SortType := twoThreeSharedSortFinite

local notation "A" => polynomialDescendedModel actualEquations (fun _ => 1) quadraticBounds localCover localData
local notation "Cᵣ" => sharedEndpointFrameCover actualEquations (fun _ => 1) quadraticBounds localCover localData globalModel
local notation "a" => Interpretation.identity theory
local notation "B" => LocallyFreePolynomialModels.interpretationPullback (Interpretation.identity theory)
  (LocallyFreePolynomialModels.ofBounded globalModel)

/-- Mark the descended model's state carrier to track the original record under coefficient change
in Construction 8.8. -/
private abbrev sourceModule : base.Modules := (A).str.carrier SortName.state

/-- Interpret the probe's integer coefficients as global sections before the coefficient transport
of Construction 8.8. -/
private abbrev originalCoefficients : ℤ →+* Γ(base, ⊤) := Int.castRingHom _

/-- The original written value condition on all its actual shared charts. -/
abbrev twoThreeOriginalProbeLocus : Set Γ(base, ⊤) :=
  {value | ∀ i : (Cᵣ).I₀, ((Cᵣ).f i).appTop value = 1 + 1}

/-- The original global scalar evaluation from the two directions of the
actual signed endpoint. -/
abbrev twoThreeOriginalProbeEvaluation :=
  markedEndpointProbeEvaluation twoThreeMarkedSourceReadout SortName.state sourceModule B
    (fun _ : Unit => twoThreeForwardGlobalProbe) (fun _ : Unit => twoThreeReverseGlobalProbe)
    originalCoefficients twoThreeEndpointProbePolynomial

/-- Project the global condition to the chosen affine test so pullback preserves the required value
two in Equation (8.1). -/
private abbrev coefficientAt (i : (Cᵣ).I₀) :=
  pullMarkedConditionalFiber twoThreeMarkedSourceReadout B SortName.state sourceModule ((Cᵣ).f i)
    (fun _ : Unit => twoThreeForwardGlobalProbe) (fun _ : Unit => twoThreeReverseGlobalProbe)
    originalCoefficients twoThreeEndpointProbePolynomial twoThreeOriginalProbeLocus
    {value : Γ((Cᵣ).X i, ⊤) | value = 1 + 1} (fun _ accepted => accepted i)

/-- Pull the original accepted nonlinear record and its entire stored
identification to each shared affine test. Its original evaluation condition
on that test gives the same written value in the chart's section ring. -/
theorem twoThreeMarkedEndpoint_coefficient (i : (Cᵣ).I₀) :
    ∃ whole : SheafPolynomialEndpointIso a A globalModel,
      originalCoverEndpoint actualEquations (fun _ => 1) quadraticBounds localCover localData globalModel a whole =
        originalFixedEndpoint ∧
      ∃ x : EvaluatedFiber twoThreeOriginalProbeEvaluation twoThreeOriginalProbeLocus,
        x.fst = boundedMarkedEndpointObj twoThreeMarkedSourceReadout SortName.state
          twoThreeMarkedOriginalRecord twoThreeMarkedOriginalRecord_source whole ∧
        x.fst.fst.fst = twoThreeMarkedOriginalRecord ∧
          let y := (coefficientAt i).obj x
          y.fst = (pullMarkedEndpoint twoThreeMarkedSourceReadout B SortName.state sourceModule ((Cᵣ).f i)).obj
            x.fst ∧ y.snd.as.val = 1 + 1 := by
  obtain ⟨whole, recovers, x, reads, _⟩ := twoThreeMarkedOriginalEndpoint_solution
  refine ⟨whole, recovers, x, reads, ?_, rfl, ((coefficientAt i).obj x).snd.as.property⟩
  exact congrArg (fun endpoint => endpoint.fst.fst) reads

end SHIGURE.PolynomialRealizations.SheafPolynomialTwoThreeDescentExamples
