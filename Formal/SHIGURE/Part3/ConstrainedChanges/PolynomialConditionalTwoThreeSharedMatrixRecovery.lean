import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalOriginalEndpointMatrixDescent
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalTwoThreeSharedEndpointOverlapPositive
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalTwoThreeSharedEndpointOverlapNegative

/-! # The original sign tests in the actual common-frame matrices -/

noncomputable section

namespace SHIGURE.PolynomialRealizations.SheafPolynomialTwoThreeDescentExamples
open AlgebraicGeometry CategoryTheory SemanticChanges
open ActualModelExamples SheafPolynomialQuadraticExamples

/-- Use the three source sorts to test recovery of the signed identification by common-frame
matrices in Proposition 7.9. -/
local instance twoThreeSharedMatricesFinite : Finite signature.SortType := twoThreeSharedSortFinite
/-- Frame all three fixed target sorts on the source refinement to detect the incorrect parameter
sign in Proposition 7.9. -/
local instance twoThreeSharedMatricesFiniteTarget : Finite theory.signature.SortType := twoThreeSharedSortFinite

local notation "R" => fun _ : signature.SortType => 1
local notation "a" => Interpretation.identity theory
local notation "hτ" => Theory.ofInterpretation_id theory
local notation "Cᵣ" => sharedEndpointFrameCover actualEquations R quadraticBounds localCover localData globalModel
local notation "Dᵣ" => sharedEndpointRefinedData actualEquations R quadraticBounds localCover localData globalModel
local notation "Lᵣ" => originalEndpointFamilyOnSharedFrames actualEquations R quadraticBounds localCover localData globalModel a
local notation "source" => refinedDatumSourceFrame actualEquations R quadraticBounds localCover localData globalModel
local notation "target" => sharedEndpointTargetFrame actualEquations R quadraticBounds localCover localData globalModel
local notation "A" => polynomialDescendedModel actualEquations R quadraticBounds localCover localData

/-- The actual common-frame matrix equations recover both original members
and their whole native isomorphisms, including the D(3) state sign. -/
theorem twoThreeSharedMatrix_recovers_native :
    ∃! c : SheafPolynomialEndpointIso a A globalModel,
      (∀ r : Fin 2, originalCoverEndpoint actualEquations R quadraticBounds localCover localData globalModel a c r =
        originalFixedEndpoint r) ∧
      ∀ (r : Fin 2) (Y : Scheme) (g : Y ⟶ localCover.X r),
        c.toTheoryNativeIso (Iso.refl theory).hom hτ Y (g ≫ localCover.f r) =
          originalCoverLocalNativeEndpoint actualEquations R quadraticBounds localCover localData
            globalModel a (Iso.refl theory) hτ r (originalFixedEndpoint r) Y g := by
  have matrices := (polynomialFixedEndpointMatrixCompatible_iff actualEquations R quadraticBounds Cᵣ Dᵣ globalModel a
    (Lᵣ originalFixedEndpoint) source target).mpr twoThreeSharedEndpoint_pairwise
  exact originalEndpoint_existsUnique_of_sharedMatrixOverlaps actualEquations R quadraticBounds localCover localData
    globalModel a (Iso.refl theory) hτ originalFixedEndpoint matrices

/-- The wrong parameter sign fails the same matrix checks on the same
geometric refinement, although both original local identifications are isomorphisms. -/
theorem twoThreeSharedMatrix_rejects_wrongEndpoint :
    ¬ PolynomialFixedEndpointMatrixCompatible actualEquations R quadraticBounds Cᵣ Dᵣ globalModel a
      (Lᵣ wrongFixedEndpoint) source target :=
  fun matrices => twoThreeSharedEndpoint_not_pairwise
    ((polynomialFixedEndpointMatrixCompatible_iff actualEquations R quadraticBounds Cᵣ Dᵣ globalModel a
      (Lᵣ wrongFixedEndpoint) source target).mp matrices)

end SHIGURE.PolynomialRealizations.SheafPolynomialTwoThreeDescentExamples
