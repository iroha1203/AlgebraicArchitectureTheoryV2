import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalMemberEndpointProbeEvaluation
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalTwoThreeSharedFrames
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalTwoThreeOriginalEndpointProbes

/-! # Signed original endpoint probes on every actual shared affine chart -/

noncomputable section
namespace SHIGURE.PolynomialRealizations.SheafPolynomialTwoThreeDescentExamples
open AlgebraicGeometry CategoryTheory Opposite SchemeDescent SemanticChanges RealizationFamilies
open ActualModelExamples SheafPolynomialQuadraticExamples

/-- Use the finite quadratic source signature to evaluate signed state probes on simultaneous frames
in Construction 8.8. -/
local instance twoThreeProbeSourceFinite : Finite signature.SortType := twoThreeSharedSortFinite
/-- The fixed theory has the same three sorts, allowing target probes on each shared affine chart of
Construction 8.8. -/
local instance twoThreeProbeTargetFinite : Finite theory.signature.SortType := twoThreeSharedSortFinite

local notation "R" => fun _ : signature.SortType => 1
local notation "Cᵣ" => sharedEndpointFrameCover actualEquations R quadraticBounds localCover localData globalModel

/-- Apply the two actual affine-chart matrices to the restricted member probes. -/
noncomputable def twoThreeSharedMemberProbeValue (i : (Cᵣ).I₀) : Γ((Cᵣ).X i, ⊤) :=
  memberEndpointChartProbeValue actualEquations R quadraticBounds localCover localData globalModel
    (Interpretation.identity theory) i SortName.state (originalFixedEndpoint i.1)
    (fun _ : Unit => twoThreeOriginalMemberStateProbe i.1) (fun _ : Unit => twoThreeOriginalMemberStateProbe i.1)
    (Int.castRingHom (Γ(localCover.X i.1, ⊤))) twoThreeEndpointProbePolynomial

/-- The same two matrix directions read the original member value on every
chosen common affine chart. -/
theorem twoThreeSharedMemberProbeValue_eq_member (i : (Cᵣ).I₀) :
    twoThreeSharedMemberProbeValue i =
      (sharedEndpointFrameMap actualEquations R quadraticBounds localCover localData globalModel i).appTop
        (twoThreeOriginalMemberProbeValue i.1) :=
  memberEndpointChartProbeValue_eq_member actualEquations R quadraticBounds localCover localData globalModel
    (Interpretation.identity theory) i SortName.state (originalFixedEndpoint i.1)
    (fun _ : Unit => twoThreeOriginalMemberStateProbe i.1) (fun _ : Unit => twoThreeOriginalMemberStateProbe i.1)
    (Int.castRingHom (Γ(localCover.X i.1, ⊤))) twoThreeEndpointProbePolynomial

/-- The transported probes give +2 on the shared charts above D(2) and −2
on those above D(3), in the actual chart section rings. -/
theorem twoThreeSharedMemberProbe_signs (i : (Cᵣ).I₀) :
    (i.1 = (0 : Fin 2) → twoThreeSharedMemberProbeValue i = 1 + 1) ∧
    (i.1 = (1 : Fin 2) → twoThreeSharedMemberProbeValue i = -1 + -1) := by
  constructor
  · intro member
    have value : twoThreeOriginalMemberProbeValue i.1 = 1 + 1 :=
      Eq.mpr (congrArg (fun r : Fin 2 => twoThreeOriginalMemberProbeValue r = 1 + 1) member)
        twoThreeOriginalMemberProbe_values.1
    rw [twoThreeSharedMemberProbeValue_eq_member, value, map_add, map_one]
  · intro member
    have value : twoThreeOriginalMemberProbeValue i.1 = -1 + -1 :=
      Eq.mpr (congrArg (fun r : Fin 2 => twoThreeOriginalMemberProbeValue r = -1 + -1) member)
        twoThreeOriginalMemberProbe_values.2
    rw [twoThreeSharedMemberProbeValue_eq_member, value, map_add, map_neg, map_one]

end SHIGURE.PolynomialRealizations.SheafPolynomialTwoThreeDescentExamples
