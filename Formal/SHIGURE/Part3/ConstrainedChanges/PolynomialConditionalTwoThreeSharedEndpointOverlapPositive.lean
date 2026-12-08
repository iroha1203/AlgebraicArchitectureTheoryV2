import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalOriginalEndpointGeometricDescent
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalSharedEndpointPairwiseOfNormalized
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalTwoThreeSharedEndpointAffineReadout

/-! # Accept the same nonlinear example on the chosen affine refinement -/

noncomputable section

namespace SHIGURE.PolynomialRealizations.SheafPolynomialTwoThreeDescentExamples
open AlgebraicGeometry CategoryTheory SemanticChanges
open ActualModelExamples SheafPolynomialQuadraticExamples

/-- The original source sort family on both signed charts is finite. -/
local instance twoThreeSharedPositiveFinite : Finite signature.SortType := twoThreeSharedSortFinite
/-- The actual fixed target has the same finite sort family in this example. -/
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

/-- The actual geometric test recovers the same signed coarse family and its whole
native endpoint isomorphism on every further test of the original cover. -/
theorem twoThreeSharedEndpoint_geometric_recovers_native :
    ∃! c : SheafPolynomialEndpointIso (Interpretation.identity theory)
      (polynomialDescendedModel actualEquations R quadraticBounds localCover localData) globalModel,
      (∀ r : Fin 2, originalCoverEndpoint actualEquations R quadraticBounds localCover localData
        globalModel (Interpretation.identity theory) c r = originalFixedEndpoint r) ∧
      ∀ (r : Fin 2) (Y : Scheme) (g : Y ⟶ localCover.X r),
        c.toTheoryNativeIso (Iso.refl theory).hom (Theory.ofInterpretation_id theory) Y
          (g ≫ localCover.f r) =
          originalCoverLocalNativeEndpoint actualEquations R quadraticBounds localCover localData
            globalModel (Interpretation.identity theory) (Iso.refl theory)
            (Theory.ofInterpretation_id theory) r (originalFixedEndpoint r) Y g :=
  originalEndpoint_existsUnique_of_sharedGeometricOverlaps actualEquations R quadraticBounds
    localCover localData globalModel (Interpretation.identity theory) (Iso.refl theory)
    (Theory.ofInterpretation_id theory) originalFixedEndpoint twoThreeSharedEndpoint_pairwise

end SHIGURE.PolynomialRealizations.SheafPolynomialTwoThreeDescentExamples
