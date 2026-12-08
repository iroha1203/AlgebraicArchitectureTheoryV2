import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalSharedEndpointFaithfulness
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalTwoThreeSharedFrames
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalTwoThreeEndpointNativeRecovery
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalTwoThreeEndpointNoRecovery

/-! # Read and distinguish the original local endpoints on the common affine charts -/

noncomputable section

namespace SHIGURE.PolynomialRealizations.SheafPolynomialTwoThreeDescentExamples
open SemanticChanges
open ActualModelExamples SheafPolynomialQuadraticExamples

local instance twoThreeSharedAffineFinite : Finite signature.SortType := twoThreeSharedSortFinite

local notation "R" => fun _ : signature.SortType => 1
local notation "theoryMap" => Interpretation.identity theory
local notation "τ" => twoThreeSharedTheoryIso
local notation "sourceModel" => polynomialDescendedModel actualEquations R quadraticBounds localCover localData
local notation "Cᵣ" => sharedEndpointFrameCover actualEquations R quadraticBounds localCover localData globalModel τ
local notation "coarse" => originalCoverEndpoint actualEquations R quadraticBounds localCover localData globalModel theoryMap
private def restrictChart (i : (Cᵣ).I₀)
    (c : SheafPolynomialEndpointIso theoryMap (localData.obj (Sigma.fst i))
      (SheafPolynomialModel.pullback (localCover.f (Sigma.fst i)) globalModel)) :=
  restrictEndpointAlong (A := localData.obj (Sigma.fst i)) (F := globalModel) (a := theoryMap)
    (localCover.f (Sigma.fst i))
    (sharedEndpointFrameMap actualEquations R quadraticBounds localCover localData globalModel τ i) c

/-- The whole original endpoint recovers the state sign on every chosen affine chart
of the original two cover members. -/
theorem twoThreeSharedEndpoint_recovers_on_affines :
    ∃ whole : SheafPolynomialEndpointIso theoryMap sourceModel globalModel, ∀ i : (Cᵣ).I₀,
      restrictChart i (coarse whole i.1) = restrictChart i (originalFixedEndpoint i.1) := by
  obtain ⟨whole, read, _⟩ := originalFixedEndpoint_recovers_native
  exact ⟨whole, fun i => congrArg (restrictChart i) (read.1 i.1)⟩

/-- Any whole endpoint reading the wrong parameter sign on all the same affine charts
would recover the forbidden original family on D(2) and D(3). -/
theorem twoThreeSharedEndpoint_no_wrong_readout_on_affines :
    ¬ ∃ whole : SheafPolynomialEndpointIso theoryMap sourceModel globalModel, ∀ i : (Cᵣ).I₀,
      restrictChart i (coarse whole i.1) = restrictChart i (wrongFixedEndpoint i.1) := by
  rintro ⟨whole, read⟩
  have same := originalCoverEndpointFamily_eq_of_refinement actualEquations R quadraticBounds localCover
    localData globalModel theoryMap τ (L := coarse whole) (L' := wrongFixedEndpoint) read
  exact wrongFixedEndpoint_no_original_recovery ⟨whole, congrFun same⟩

end SHIGURE.PolynomialRealizations.SheafPolynomialTwoThreeDescentExamples
