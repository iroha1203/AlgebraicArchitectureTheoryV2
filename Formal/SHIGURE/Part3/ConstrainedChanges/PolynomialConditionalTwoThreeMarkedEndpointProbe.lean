import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalOriginalEndpointEvaluatedDescent
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalTwoThreeOriginalEndpointProbes
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalTwoThreeSharedEndpointOverlapPositive

/-! # A common original state probe for the signed D(2) and D(3) endpoint -/

noncomputable section

namespace SHIGURE.PolynomialRealizations.SheafPolynomialTwoThreeDescentExamples

open AlgebraicGeometry CategoryTheory Opposite SchemeDescent SemanticChanges RealizationFamilies
open ActualModelExamples SheafPolynomialQuadraticExamples

/-- Finiteness of the three source sorts supplies simultaneous frames for descent of the
Construction 8.8 reference endpoint. -/
local instance twoThreeMarkedSourceFinite : Finite signature.SortType := twoThreeSharedSortFinite
/-- Use the fixed theory's three sorts to frame the target on the same charts for the Construction
8.8 reference probe. -/
local instance twoThreeMarkedTargetFinite : Finite theory.signature.SortType := twoThreeSharedSortFinite

local notation "R" => fun _ : signature.SortType => 1
local notation "A" => polynomialDescendedModel actualEquations R quadraticBounds localCover localData
local notation "a" => Interpretation.identity theory
local notation "Cᵣ" => sharedEndpointFrameCover actualEquations R quadraticBounds localCover localData globalModel
local notation "Lᵣ" => originalEndpointFamilyOnSharedFrames actualEquations R quadraticBounds localCover localData
  globalModel a originalFixedEndpoint

/-- Pairwise compatibility on shared frames gives a unique global identification for the signed
Construction 8.8 probe by Proposition 7.9. -/
private theorem existsUniqueReferenceEndpoint :
    ∃! c : SheafPolynomialEndpointIso a A globalModel,
      originalCoverEndpoint actualEquations R quadraticBounds localCover localData globalModel a c =
        originalFixedEndpoint :=
  originalEndpointFamily_recovers_of_sharedFrameOverlaps actualEquations R quadraticBounds
    localCover localData globalModel a originalFixedEndpoint twoThreeSharedEndpoint_pairwise

/-- Choose the global endpoint recovering both signed local identifications to define the reference
probes in Construction 8.8. -/
private noncomputable def referenceEndpoint : SheafPolynomialEndpointIso a A globalModel :=
  existsUniqueReferenceEndpoint.exists.choose

/-- Use the recovered state component to identify the descended carrier with the unit line for both
probes of Construction 8.8. -/
private noncomputable def referenceState : ((A).str.carrier SortName.state) ≅ unitModule base :=
  referenceEndpoint.onSort SortName.state

/-- Fix the global unit input on the original descended state carrier. -/
noncomputable def twoThreeForwardGlobalProbe :
    EndpointScalarProbe ((A).str.carrier SortName.state) (globalModel.str.carrier SortName.state) where
  seed := referenceState.inv
  readout := 𝟙 _

/-- Use the same original global state marking to read the inverse component. -/
noncomputable def twoThreeReverseGlobalProbe :
    EndpointScalarProbe (globalModel.str.carrier SortName.state) ((A).str.carrier SortName.state) where
  seed := 𝟙 _
  readout := referenceState.hom

/-- The inverse identities of the reference state map give two unit contributions to the polynomial
in Equation (8.1). -/
private theorem reference_probeValue :
    endpointPolynomialProbeValue (referenceEndpoint.onSort SortName.state)
      (fun _ : Unit => twoThreeForwardGlobalProbe) (fun _ : Unit => twoThreeReverseGlobalProbe)
      (Int.castRingHom Γ(base, ⊤)) twoThreeEndpointProbePolynomial = 1 + 1 := by
  unfold endpointPolynomialProbeValue
  simp only [twoThreeEndpointProbePolynomial, MvPolynomial.eval₂_add, MvPolynomial.eval₂_X,
    endpointScalarProbeValues_forward, endpointScalarProbeValues_reverse]
  change (referenceState.inv ≫ referenceState.hom ≫ 𝟙 _).val.app (op ⊤) (1 : Γ(base, ⊤)) +
    (𝟙 _ ≫ referenceState.inv ≫ referenceState.hom).val.app (op ⊤) (1 : Γ(base, ⊤)) = _
  simp only [Category.comp_id, Iso.inv_hom_id]
  rfl

/-- Any endpoint that recovers the same two original identifications
has the same value with the fixed global probe. -/
theorem twoThreeGlobalProbe_of_original_recovery
    (whole : SheafPolynomialEndpointIso a A globalModel)
    (recovers : originalCoverEndpoint actualEquations R quadraticBounds localCover localData globalModel a whole =
      originalFixedEndpoint) :
    endpointPolynomialProbeValue (whole.onSort SortName.state)
      (fun _ : Unit => twoThreeForwardGlobalProbe) (fun _ : Unit => twoThreeReverseGlobalProbe)
      (Int.castRingHom Γ(base, ⊤)) twoThreeEndpointProbePolynomial = 1 + 1 := by
  have same : whole = referenceEndpoint :=
    existsUniqueReferenceEndpoint.unique recovers existsUniqueReferenceEndpoint.exists.choose_spec
  rw [same]
  exact reference_probeValue

/-- The same global probe reads two on each chosen chart of the compatible
original signed family, through the source counit in both directions. -/
theorem twoThreeGlobalProbe_chartValue (i : (Cᵣ).I₀) :
    sharedEndpointChartProbeValue actualEquations R quadraticBounds localCover localData globalModel a
      Lᵣ SortName.state (fun _ : Unit => twoThreeForwardGlobalProbe) (fun _ : Unit => twoThreeReverseGlobalProbe)
      (Int.castRingHom Γ(base, ⊤)) twoThreeEndpointProbePolynomial i = 1 + 1 := by
  rw [originalEndpointProbeReadout_of_recovery actualEquations R quadraticBounds localCover localData globalModel a
    originalFixedEndpoint SortName.state (fun _ : Unit => twoThreeForwardGlobalProbe)
    (fun _ : Unit => twoThreeReverseGlobalProbe) (Int.castRingHom Γ(base, ⊤))
    twoThreeEndpointProbePolynomial referenceEndpoint (existsUniqueReferenceEndpoint.exists.choose_spec) i,
    reference_probeValue, map_add, map_one]

end SHIGURE.PolynomialRealizations.SheafPolynomialTwoThreeDescentExamples
