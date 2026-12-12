import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateSupportedChart
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateRecordedInverseEntry

/-! # Supported entries commute with chartwise coefficient change

## Implementation notes

Use the refinement chosen by the original matrix functor. Its
actual morphism of coordinate rings acts on every retained entry.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory MvPolynomial PolynomialRealizations DeclarationContext
  SemanticChanges SemanticChanges.SetTheory SemanticChanges.CompletionCandidates

open AlgebraicGeometry PolynomialCandidateIndependent IndependentMarkedDiagram


open PolynomialCandidateIndexedExecution

variable {k : Type u} [CommRing k] {I : Type u}
    {P : I → PolynomialDiagramSpec k} {T V : Over (Spec (.of k))}
    (f : V ⟶ T) (decl : ∀ i, OriginalExtraCoordinates (P i) T)
    (i : I) (X : RecordedCandidate decl i)
local notation "C" => Sigma.fst X

variable (U : (v : (P i).shape.Vertex) → DeclarationContext (diagramPresentation (P i) v))
    (trees : DiagramPathTrees (P i))
    (closed : (diagramPathChoices (P i) trees).Closed (fun v => U (show (P i).shape.Vertex from v)))
    (fs : ∀ f s, Declaration.sort (((P i).fixedNames f).val.onSort s) ∈
      (U ((P i).fixedVertex f)).declarations)
    (ft : ∀ f t, Declaration.total (((P i).fixedNames f).val.onTotal t) ∈
      (U ((P i).fixedVertex f)).declarations)
    (fq : ∀ f q, Declaration.quantity (((P i).fixedNames f).val.onQuantity q) ∈
      (U ((P i).fixedVertex f)).declarations)
    (es : ∀ l, (↑((P i).extraEquation l).vars : Set (P i).Coordinate) ⊆ retainedDiagramCoordinates (P i) U)
    (us : ∀ l, (↑((P i).unitValue l).vars : Set (P i).Coordinate) ⊆ retainedDiagramCoordinates (P i) U)

local notation "Qctx" => supportedDiagramSpec (P i) U trees closed fs ft fq es us
local notation "indices" => selectedCoordinateEquiv (P i) U trees closed
local notation "sel" => selectedRawData (P i) U trees closed fs ft fq es us

/-- For Theorem 8.6, selecting an entry after the coefficient
action gives its original selected value mapped along the same
refinement leg. The index change is the one of Construction 7.5. -/
theorem selectedChart_change (j : (actualAffineTestCover (C).U f.left).I₀) (l : (Qctx).Coordinate) :
    (sel ((coefficientRecordedObject f decl i X).1.D.core j).data).coordinates l =
      chartEntryMap (actualAffineTestCover_chartMap (C).U f.left j)
        ((sel ((C).D.core (actualAffineTestCover_chartIndex (C).U f.left j)).data).coordinates l) := by
  rw [selectedRawData_coordinates, selectedRawData_coordinates]
  exact coefficientRecordedObject_entry f decl i X j ((indices).symm l).val

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals
