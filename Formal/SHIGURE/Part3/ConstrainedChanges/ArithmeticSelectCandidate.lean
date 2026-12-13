import Formal.SHIGURE.Part3.ConstrainedChanges.ArithmeticMoveFrame

/-! # A recorded presentation over exactly the source charts

## Implementation notes

Retain the given cover in the extraction of Definition 8.5. An
inverse equivalence may choose another translation or another cover.
The following operations use the evaluations of the source records.
-/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges.DiagramLaws

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams
open PolynomialCandidateIndependent IndependentMarkedDiagram

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
  {T : Over (Spec (.of k))} (L : DiagramLaws P)
  (K : ∀ v, Set (L.Name v)) (d : OriginalExtraCoordinates P T)

local notation "M" => select L K

variable (X : MarkedAffineCandidate L.compile T)

local notation "B" => mark M (unmark L (Subtype.val (MarkedAffineCandidate.evaluate X)))
local notation "tests" => fun r => moveFrame L K (Subtype.val (MarkedAffineCandidate.evaluate X))
  (MarkedAffineCandidate.recordedTests X r)

/-- Restrict to the selected Law names using the actual chart legs. -/
def selectCandidate : MarkedAffineCandidate (M).compile T :=
  (B).extractMarkedCandidate X.evaluate.property X.U tests

/-- Keep all the fixed entries and inverse variables of Definition 8.5. -/
def selectRecords (w : X.Records (L.labels d)) :
    (L.selectCandidate K X).Records ((M).labels d) :=
  (B).extractMarkedRecords X.evaluate.property X.U tests ((M).labels d)
    (fun r => L.moveFrame_valid K d _ _ (X.recordedTests_valid _ w r))

/-- Evaluate the selected array at any coordinate on any original chart. -/
theorem selectCandidate_coordinates (r : X.U.I₀) :
    (((L.selectCandidate K X).D.core r).data).coordinates =
      ((X.D.core r).data).coordinates := by
  have e := (B).originalExplicitAtlas_data X.evaluate.property X.U tests r
  exact (congrArg PolynomialDiagramSpec.RawData.coordinates e).trans
    ((L.moveFrame_coordinates K X.evaluate.val (X.recordedTests r)).trans
      (congrArg PolynomialDiagramSpec.RawData.coordinates (X.recordedTests_data r)))

end SHIGURE.ConstrainedChanges.DiagramLaws
