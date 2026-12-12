import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateFramedCarrierGL
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentFixedOverlapExampleDiagram

/-! # A full GL with the wrong state sign on D(6)

## Implementation notes

The negative state map has an inverse. It fails on the
nonlinear operation, independently of invertibility.
-/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.FixedOverlapExample

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates
open ActualModelExamples SheafPolynomialQuadraticExamples SheafPolynomialTwoThreeDescentExamples
open PolynomialCandidatePointPairwise PolynomialCandidatePointPairwise.RawPairwiseGL
open PolynomialCandidateComparisonFrames

local notation "negMap" => badCoefficientMaps
local notation "L" => overlapUnframed
local notation "rank₀" => fun _ : signature.SortType => 1

/-- The frame of Definition 8.5 pulled back to the actual overlap. -/
def residualFrame (s : signature.SortType) :
    Marked.freeModuleSheaf overlapScheme 1 ≅ (L).str.carrier s :=
  pullFreeFrame overlapMap (baseFrame s)

/-- The wrong sign in Theorem 8.6 is still an isomorphism on
each carrier. Its inverse is the same signed map. -/
def wrongSignIso (s : signature.SortType) : (L).str.carrier s ≅ (L).str.carrier s where
  hom := negMap s
  inv := negMap s
  hom_inv_id := by cases s <;> simp [badCoefficientMaps]
  inv_hom_id := by cases s <;> simp [badCoefficientMaps]

/-- Definition 8.5. Read this actual signed map in the same
two overlap frames used to impose primitive equations. -/
def wrongSignGL : PolynomialBasisFamily Γ(overlapScheme, ⊤) rank₀ :=
  fun s => framedCarrierIsoEquiv (residualFrame s) (residualFrame s) (wrongSignIso s)

/-- Theorem 8.6. This GL recovers the wrong native sign on
the state and the identity on the other two sorts. -/
theorem wrongSignGL_map (s : signature.SortType) :
    (frameGL (residualFrame s) (rankFrame rfl (residualFrame s)) (wrongSignGL s)).hom =
      negMap s := by
  simp only [rankFrame, eqToIso_refl, Iso.refl_trans]
  exact congrArg Iso.hom ((framedCarrierIsoEquiv (residualFrame s)
    (residualFrame s)).symm_apply_apply (wrongSignIso s))

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.FixedOverlapExample
