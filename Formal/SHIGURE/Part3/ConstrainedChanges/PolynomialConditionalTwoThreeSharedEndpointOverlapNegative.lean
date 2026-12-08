import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalSharedEndpointNormalizeCompatibility
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalTwoThreeSharedEndpointAffineReadout

/-! # Reject the same nonlinear example on the chosen affine refinement -/

noncomputable section

namespace SHIGURE.PolynomialRealizations.SheafPolynomialTwoThreeDescentExamples
open SemanticChanges
open ActualModelExamples SheafPolynomialQuadraticExamples

local instance twoThreeSharedNegativeFinite : Finite signature.SortType := twoThreeSharedSortFinite
local instance twoThreeSharedNegativeFiniteTarget : Finite theory.signature.SortType := twoThreeSharedSortFinite

local notation "R" => fun _ : signature.SortType => 1
local notation "Cᵣ" => sharedEndpointFrameCover actualEquations R quadraticBounds localCover localData
  globalModel
local notation "Dᵣ" => sharedEndpointRefinedData actualEquations R quadraticBounds localCover localData
  globalModel
local notation "Lᵣ" => originalEndpointFamilyOnSharedFrames actualEquations R quadraticBounds localCover localData
  globalModel (Interpretation.identity theory) wrongFixedEndpoint

/-- The parameter-sign failure on the original D(6) forces at least one genuine double
overlap of the chosen affine refinement to fail the same whole endpoint compatibility test. -/
theorem twoThreeSharedEndpoint_not_pairwise :
    ¬ PolynomialFixedEndpointPairwiseCompatible actualEquations R quadraticBounds Cᵣ Dᵣ
      globalModel (Interpretation.identity theory) Lᵣ :=
  fun bad => twoThreeSharedEndpoint_not_normalized_compatible
    (normalizedSharedEndpoint_compatible actualEquations R quadraticBounds localCover localData globalModel
      (Interpretation.identity theory) Lᵣ bad)

end SHIGURE.PolynomialRealizations.SheafPolynomialTwoThreeDescentExamples
