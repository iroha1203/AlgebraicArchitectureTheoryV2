import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalSharedEndpointFrames
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialTwoThreeDescentExamples

/-! # Apply the shared affine refinement to the original nonlinear D(2), D(3) datum -/

noncomputable section

namespace SHIGURE.PolynomialRealizations.SheafPolynomialTwoThreeDescentExamples
open AlgebraicGeometry CategoryTheory SchemeDescent SemanticChanges
open ActualModelExamples SheafPolynomialQuadraticExamples

/-- The source signature of the original quadratic model has exactly the three indicated sorts. -/
theorem twoThreeSharedSortFinite : Finite signature.SortType := by
  let index : SortName → Fin 3
    | .state => 0
    | .parameter => 1
    | .value => 2
  apply Finite.of_injective index
  intro s t
  cases s <;> cases t <;> decide

/-- Use one affine refinement of all three sorts of the quadratic source for the frame construction
of Proposition 7.9. -/
local instance twoThreeSharedFramesFinite : Finite signature.SortType := twoThreeSharedSortFinite
/-- Use finiteness of the integral target's sorts to frame it together with both local sources in
Proposition 7.9. -/
local instance twoThreeSharedTargetFinite : Finite theory.signature.SortType := twoThreeSharedSortFinite

/-- The generic construction selects the same affine opens for the original
changed-frame source and for the independently fixed integral quadratic target. -/
def twoThreeSharedFrameCover : FppfCover base :=
  sharedEndpointFrameCover actualEquations (fun _ => 1) quadraticBounds localCover
    localData globalModel

/-- Each selected affine chart maps back to its actual D(2) or D(3) member. -/
def twoThreeSharedFrameMap (i : twoThreeSharedFrameCover.I₀) :
    twoThreeSharedFrameCover.X i ⟶ localCover.X i.1 :=
  sharedEndpointFrameMap actualEquations (fun _ => 1) quadraticBounds localCover
    localData globalModel i

/-- The chosen refinement retains the original composite scheme maps. -/
theorem twoThreeSharedFrameMap_comp (i : twoThreeSharedFrameCover.I₀) :
    twoThreeSharedFrameMap i ≫ localCover.f i.1 = twoThreeSharedFrameCover.f i :=
  sharedEndpointFrameMap_comp actualEquations (fun _ => 1) quadraticBounds localCover
    localData globalModel i

end SHIGURE.PolynomialRealizations.SheafPolynomialTwoThreeDescentExamples
