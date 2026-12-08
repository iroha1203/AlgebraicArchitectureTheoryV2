import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalOriginalEndpointFineReadout
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalTwoThreeSharedEndpointAffineReadout

/-! # Reject the same nonlinear example on the chosen affine refinement -/

noncomputable section

namespace SHIGURE.PolynomialRealizations.SheafPolynomialTwoThreeDescentExamples
open SemanticChanges
open ActualModelExamples SheafPolynomialQuadraticExamples

/-- The original source sort family on both signed charts is finite. -/
local instance twoThreeSharedNegativeFinite : Finite signature.SortType := twoThreeSharedSortFinite
/-- The actual fixed target has the same finite sort family in this example. -/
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
  fun bad => by
    obtain ⟨whole, readback, _⟩ :=
      originalEndpointFamily_recovers_of_sharedFrameOverlaps actualEquations R quadraticBounds
        localCover localData globalModel (Interpretation.identity theory) wrongFixedEndpoint bad
    exact wrongFixedEndpoint_no_original_recovery ⟨whole, congrFun readback⟩

end SHIGURE.PolynomialRealizations.SheafPolynomialTwoThreeDescentExamples
