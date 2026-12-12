import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateTwoThreeOriginalEvaluation
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateMarkedCandidateAdmission

/-! # One global marked example on both sides of the locus

## Implementation notes

For Definition 8.5 choose the unit polynomial 3 − 2X so the two
prescriptions give 1 and 5. This makes the positive example global
on D(2) and D(3) while keeping the obstruction at the prime five.
-/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.MarkedAtlasExample

open AlgebraicGeometry CategoryTheory SchemeDescent RealizationFamilies PolynomialRealizations MvPolynomial
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams
open PolynomialCandidateComparisonFrames PolynomialCandidatePointPairwise.RawPairwiseGL
open ActualModelExamples SheafPolynomialQuadraticExamples SheafPolynomialTwoThreeDescentExamples
open RealizationFamilies.Quotient IndependentMarkedDiagram
open AtlasExample (charts)

attribute [local instance] independentFixedRelEmpty independentFixedPartialEmpty

/-- This test of Definition 8.5 changes only the unit polynomial
of the integral nonlinear diagram with two fixed names. -/
abbrev twoSignSpec : PolynomialDiagramSpec ℤ :=
  spec.withUnitFamily Unit (fun _ => C 3 - C 2 * X ordinaryStateCoordinate)

/-- The same global model and state section are used for both
prescriptions of Definition 8.5. -/
def twoSignDiagram : IndependentMarkedDiagram twoSignSpec integral where
  model := originalOrdinaryUnitDiagram.model
  edge := originalOrdinaryUnitDiagram.edge
  fixedMark := originalOrdinaryUnitDiagram.fixedMark
  sharedFrame := originalOrdinaryUnitDiagram.sharedFrame
  sharedComm := originalOrdinaryUnitDiagram.sharedComm
  parameter := originalOrdinaryUnitDiagram.parameter

/-- The shape of this test for Theorem 8.6 has no path relations. -/
theorem twoSignRelations : twoSignDiagram.OriginalRelations := fun i => nomatch i

/-- In Definition 8.5 prescribe the ordinary state coordinate globally. -/
def twoSignDeclaration (negative : Bool) : OriginalExtraCoordinates twoSignSpec integral where
  labels := {ordinaryStateCoordinate}
  value _ := if negative then -1 else 1

/-- The unmodified integral frames meet the shared requirement in
Definition 8.5 on the two charts used to test Theorem 8.6. -/
def twoSignCharts (r : charts.I₀) : twoSignDiagram.OriginalAffineTest (charts.f r) where
  frame _ s := pullFreeFrame (charts.f r) (FixedOverlapExample.baseFrame s)
  shared _ _ _ := rfl

/-- For the chart test of Theorem 8.6 the integral state section
is itself a basis, so the resulting column is the identity. -/
private theorem frameMatrix {Y : Scheme} {M : Y.Modules} (a : Marked.freeModuleSheaf Y 1 ≅ M) :
    freeChartLinearMapMatrixEquiv (Iso.refl _) a a.hom = 1 := by
  refine (freeChartLinearMapMatrixEquiv_apply (Iso.refl _) a a.hom).trans ?_
  refine (congrArg (freeSheafLinearMapMatrixEquiv Y 1 1)
    ((CategoryTheory.Category.id_comp (a.hom ≫ a.inv)).trans a.hom_inv_id)).trans ?_
  exact freeSheafLinearMapMatrix_id Y 1

/-- For Theorem 8.6 the readout of the retained column is computed in
the actual chart frame, which is the restriction of the state section. -/
theorem twoSignCoordinate (r : charts.I₀) :
    (OriginalAffineTest.readout twoSignDiagram (twoSignCharts r)).coordinates ordinaryStateCoordinate = 1 := by
  let a := pullFreeFrame (charts.f r) (FixedOverlapExample.baseFrame .state)
  let e := (Scheme.ΓSpecIso (charts.X r)).commRingCatIsoToRingEquiv
  change e (freeChartLinearMapMatrixEquiv (Iso.refl _) a a.hom (0 : Fin 1) (0 : Fin 1)) = 1
  rw [frameMatrix, Matrix.one_apply, if_pos rfl, map_one]

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.MarkedAtlasExample
