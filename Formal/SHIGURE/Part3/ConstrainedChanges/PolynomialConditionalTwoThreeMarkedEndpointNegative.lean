import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalTwoThreeMarkedEndpointSolution

/-! # The same original change cannot satisfy the zero evaluation condition -/

noncomputable section

namespace SHIGURE.PolynomialRealizations.SheafPolynomialTwoThreeDescentExamples

open AlgebraicGeometry CategoryTheory SemanticChanges
open SHIGURE.ConstrainedChanges ActualModelExamples SheafPolynomialQuadraticExamples

local notation "R" => fun _ : signature.SortType => 1
local notation "A" => polynomialDescendedModel actualEquations R quadraticBounds localCover localData
local notation "a" => Interpretation.identity theory
local notation "forward" => fun _ : Unit => twoThreeForwardGlobalProbe
local notation "reverse" => fun _ : Unit => twoThreeReverseGlobalProbe
/-- Interpret the unchanged integer coefficients over the integral base for the zero condition test
of Equation (8.1). -/
private abbrev probeCoefficients : ℤ →+* Γ(base, ⊤) :=
  Int.castRingHom _

local notation "coeff" => probeCoefficients
local notation "p" => twoThreeEndpointProbePolynomial

/-- Evaluate the original marked state identification in both directions to test whether its value
can vanish in Equation (8.1). -/
private abbrev observedProbeEvaluation :=
  markedEndpointProbeEvaluation twoThreeMarkedSourceReadout SortName.state
  ((A).str.carrier SortName.state) (LocallyFreePolynomialModels.interpretationPullback a (LocallyFreePolynomialModels.ofBounded globalModel))
  forward reverse coeff p

/-- The actual original endpoint fixes the value of the same nonconstant
polynomial. Adding the equation that this value vanishes gives no solution. -/
theorem twoThreeMarkedOriginalEndpoint_no_zero_solution :
    ¬ ∃ whole : SheafPolynomialEndpointIso a A globalModel,
      originalCoverEndpoint actualEquations R quadraticBounds localCover localData globalModel a whole =
        originalFixedEndpoint ∧
        ∃ result : EvaluatedFiber observedProbeEvaluation {value : Γ(base, ⊤) | value = 0},
          result.fst = boundedMarkedEndpointObj twoThreeMarkedSourceReadout SortName.state
            twoThreeMarkedOriginalRecord twoThreeMarkedOriginalRecord_source whole := by
  rintro ⟨whole, recovers, result, same⟩
  have vanishes : (observedProbeEvaluation.obj result.fst).as = 0 :=
    (Discrete.eq_of_hom result.iso.hom).trans result.snd.as.property
  rw [same, boundedMarkedEndpointProbeValue, twoThreeGlobalProbe_of_original_recovery whole recovers] at vanishes
  have integer := congrArg (Scheme.ΓSpecIso (.of ℤ)).hom vanishes
  simp only [map_add, map_one, map_zero] at integer
  exact (by decide : ¬ ((1 : ℤ) + 1 = 0)) integer

end SHIGURE.PolynomialRealizations.SheafPolynomialTwoThreeDescentExamples
