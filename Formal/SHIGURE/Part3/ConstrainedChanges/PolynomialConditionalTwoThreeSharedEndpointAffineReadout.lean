import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalSharedEndpointFaithfulness
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalOriginalEndpointFamilyOnSharedFrames
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalTwoThreeSharedFrames
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalTwoThreeEndpointNativeRecovery
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalTwoThreeEndpointNoRecovery

/-! # Refined effective descent detects the original signs on the common affine charts -/

noncomputable section

namespace SHIGURE.PolynomialRealizations.SheafPolynomialTwoThreeDescentExamples
open SemanticChanges
open ActualModelExamples SheafPolynomialQuadraticExamples

/-- Use the three source sorts to refine the original cover for affine readout of the signed
endpoint in Proposition 7.9. -/
local instance twoThreeSharedAffineFinite : Finite signature.SortType := twoThreeSharedSortFinite
/-- Frame all three target sorts on that refinement to compare the fixed identification with its
local readout in Proposition 7.9. -/
local instance twoThreeSharedAffineTargetFinite : Finite theory.signature.SortType := twoThreeSharedSortFinite

local notation "R" => fun _ : signature.SortType => 1
local notation "theoryMap" => Interpretation.identity theory
local notation "sourceModel" => polynomialDescendedModel actualEquations R quadraticBounds localCover localData
local notation "Cᵣ" => sharedEndpointFrameCover actualEquations R quadraticBounds localCover localData globalModel
local notation "coarse" => originalCoverEndpoint actualEquations R quadraticBounds localCover localData globalModel theoryMap
local notation "charts" => originalEndpointFamilyOnSharedFrames actualEquations R quadraticBounds localCover localData
  globalModel theoryMap
local notation "normalize" => normalizedSharedEndpoint actualEquations R quadraticBounds localCover localData
  globalModel theoryMap

/-- Restrict each member's endpoint along its actual refinement map to test recovery on the shared
affines of Proposition 7.9. -/
private noncomputable def restrictChart (i : (Cᵣ).I₀)
    (c : SheafPolynomialEndpointIso theoryMap (localData.obj (Sigma.fst i))
      (SheafPolynomialModel.pullback (localCover.f (Sigma.fst i)) globalModel)) :=
  restrictEndpointAlong (A := localData.obj (Sigma.fst i)) (F := globalModel) (a := theoryMap)
    (localCover.f (Sigma.fst i))
    (sharedEndpointFrameMap actualEquations R quadraticBounds localCover localData globalModel i) c

/-- The original state sign satisfies the native compatibility predicate on the actual shared cover. -/
theorem twoThreeSharedEndpoint_normalized_compatible :
    EndpointNativeCoverCompatible Cᵣ (normalize (charts originalFixedEndpoint)) := by
  obtain ⟨whole, read, _⟩ := originalFixedEndpoint_recovers_native
  exact endpointNativeCoverCompatible_of_readout Cᵣ (normalize (charts originalFixedEndpoint)) whole
    (originalEndpointFamily_normalized_readout actualEquations R quadraticBounds localCover localData
      globalModel theoryMap originalFixedEndpoint whole read.1)

/-- Effective descent of that compatible family recovers the original state sign on every chosen affine chart. -/
theorem twoThreeSharedEndpoint_recovers_on_affines :
    ∃! whole : SheafPolynomialEndpointIso theoryMap sourceModel globalModel,
      (∀ i, whole.pullback ((Cᵣ).f i) = normalize (charts originalFixedEndpoint) i) ∧
      ∀ i : (Cᵣ).I₀, restrictChart i (coarse whole i.1) = charts originalFixedEndpoint i :=
  sharedEndpoint_existsUnique_originalReadout actualEquations R quadraticBounds localCover localData
    globalModel theoryMap (charts originalFixedEndpoint) twoThreeSharedEndpoint_normalized_compatible

/-- Reading the wrong parameter sign on all shared charts would recover the forbidden original family. -/
theorem twoThreeSharedEndpoint_no_wrong_readout_on_affines :
    ¬ ∃ whole : SheafPolynomialEndpointIso theoryMap sourceModel globalModel, ∀ i : (Cᵣ).I₀,
      restrictChart i (coarse whole i.1) = charts wrongFixedEndpoint i := by
  rintro ⟨whole, read⟩
  have same := originalCoverEndpointFamily_eq_of_refinement actualEquations R quadraticBounds localCover
    localData globalModel theoryMap (L := coarse whole) (L' := wrongFixedEndpoint)
    (fun i => (read i).trans (originalEndpointFamilyOnSharedFrames_eq actualEquations R quadraticBounds localCover
      localData globalModel theoryMap wrongFixedEndpoint i))
  exact wrongFixedEndpoint_no_original_recovery ⟨whole, congrFun same⟩

/-- The wrong parameter sign fails the same native shared-cover compatibility predicate. -/
theorem twoThreeSharedEndpoint_not_normalized_compatible :
    ¬ EndpointNativeCoverCompatible Cᵣ (normalize (charts wrongFixedEndpoint)) := by
  intro bad
  obtain ⟨whole, read, _⟩ := sharedEndpoint_existsUnique_originalReadout actualEquations R quadraticBounds
    localCover localData globalModel theoryMap (charts wrongFixedEndpoint) bad
  exact twoThreeSharedEndpoint_no_wrong_readout_on_affines ⟨whole, read.2⟩

end SHIGURE.PolynomialRealizations.SheafPolynomialTwoThreeDescentExamples
