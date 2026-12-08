import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalSharedEndpointPairwiseOfNormalized
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalTwoThreeSharedEndpointAffineReadout

/-! # Accept the same nonlinear example on the chosen affine refinement -/

noncomputable section

namespace SHIGURE.PolynomialRealizations.SheafPolynomialTwoThreeDescentExamples
open SemanticChanges
open ActualModelExamples SheafPolynomialQuadraticExamples

local instance twoThreeSharedPositiveFinite : Finite signature.SortType := twoThreeSharedSortFinite
local instance twoThreeSharedPositiveFiniteTarget : Finite theory.signature.SortType := twoThreeSharedSortFinite

local notation "R" => fun _ : signature.SortType => 1
local notation "Cᵣ" => sharedEndpointFrameCover actualEquations R quadraticBounds localCover localData
  globalModel
local notation "Dᵣ" => sharedEndpointRefinedData actualEquations R quadraticBounds localCover localData
  globalModel
local notation "Lᵣ" => originalEndpointFamilyOnSharedFrames actualEquations R quadraticBounds localCover localData
  globalModel (Interpretation.identity theory) originalFixedEndpoint

/-- The original nonlinear whole endpoint, including the nonidentity state sign on D(3),
satisfies the same shared affine overlap condition that rejects the wrong parameter sign. -/
theorem twoThreeSharedEndpoint_pairwise :
    PolynomialFixedEndpointPairwiseCompatible actualEquations R quadraticBounds Cᵣ Dᵣ
      globalModel (Interpretation.identity theory) Lᵣ :=
  sharedEndpointPairwise_of_normalized actualEquations R quadraticBounds localCover localData globalModel
    (Interpretation.identity theory) Lᵣ twoThreeSharedEndpoint_normalized_compatible

end SHIGURE.PolynomialRealizations.SheafPolynomialTwoThreeDescentExamples
