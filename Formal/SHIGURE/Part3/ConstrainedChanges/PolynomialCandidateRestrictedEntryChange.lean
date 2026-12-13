import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateRestrictedRecordedObject
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateSupportedChartChange

/-! # Two orders of restriction on the re-extracted entries

## Implementation notes

Use the same refinement leg for both procedures. The selected
candidate is itself re-extracted, so both sides are candidate data.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory MvPolynomial PolynomialRealizations DeclarationContext
  SemanticChanges SemanticChanges.SetTheory SemanticChanges.CompletionCandidates

open AlgebraicGeometry PolynomialCandidateIndependent IndependentMarkedDiagram

open PolynomialCandidateIndexedExecution PolynomialIndexedOriginalDiagrams

variable {k : Type u} [CommRing k] {I : Type u} {P : I → PolynomialDiagramSpec k}
  {T : Over (Spec (.of k))}
  (U : (i : I) → (v : (P i).shape.Vertex) → DeclarationContext (diagramPresentation (P i) v))
  (trees : (i : I) → DiagramPathTrees (P i))
  (closed : ∀ i, (diagramPathChoices (P i) (trees i)).Closed
    (fun v => U i (show (P i).shape.Vertex from v)))
  (fixedSorts : ∀ i f s, Declaration.sort (((P i).fixedNames f).val.onSort s) ∈
    (U i ((P i).fixedVertex f)).declarations)
  (fixedTotals : ∀ i f t, Declaration.total (((P i).fixedNames f).val.onTotal t) ∈
    (U i ((P i).fixedVertex f)).declarations)
  (fixedQuantities : ∀ i f q, Declaration.quantity (((P i).fixedNames f).val.onQuantity q) ∈
    (U i ((P i).fixedVertex f)).declarations)
  (extraSupport : ∀ i j, (↑((P i).extraEquation j).vars : Set (P i).Coordinate) ⊆
    retainedDiagramCoordinates (P i) (U i))
  (unitSupport : ∀ i j, (↑((P i).unitValue j).vars : Set (P i).Coordinate) ⊆
    retainedDiagramCoordinates (P i) (U i))

local notation "Qctx" => indexedDiagramContextSpecs P U trees closed fixedSorts fixedTotals
  fixedQuantities extraSupport unitSupport
variable (decl : ∀ i, OriginalExtraCoordinates (P i) T)

variable {V : Over (Spec (.of k))} (f : V ⟶ T) (i : I) (X : RecordedCandidate decl i)
local notation "smallDecl" => restrictedDeclarations U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport
local notation "small" => restrictedRecordedObject U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport
local notation "baseDecl" => (fun j => OriginalExtraCoordinates.pullback f (decl j))
local notation "before" => coefficientRecordedObject f (smallDecl decl) i (small decl i X)
local notation "after" => small baseDecl i (coefficientRecordedObject f decl i X)

/-- Coordinate projection for Definition 8.5. Indexing by the recorded chart keeps the scalar in the
ring needed for the refinement map. -/
def recordedCoordinate (r : X.1.U.I₀) (l : (P i).Coordinate) : X.1.U.X r :=
  (X.1.D.core r).data.coordinates l

/-- Transport lemma for Theorem 8.6, step 5. Re-extraction along the chosen refinement sends each
recorded scalar through that chart's ring map. -/
theorem recordedCoordinate_change (j : (actualAffineTestCover X.1.U f.left).I₀) (l : (P i).Coordinate) :
    recordedCoordinate baseDecl i (coefficientRecordedObject f decl i X) j l =
      chartEntryMap (actualAffineTestCover_chartMap X.1.U f.left j)
        (recordedCoordinate decl i X (actualAffineTestCover_chartIndex X.1.U f.left j) l) :=
  coefficientRecordedObject_entry f decl i X j l

/-- Theorem 8.6. The chart of the restricted record is obtained
by selecting exactly the supported entries of Definition 8.5. -/
theorem restrictedRecorded_entry (r : X.1.U.I₀) (l : (Qctx i).Coordinate) :
    recordedCoordinate (smallDecl decl) i (small decl i X) r l =
      (selectedRawData (P i) (U i) (trees i) (closed i)
    (fixedSorts i) (fixedTotals i) (fixedQuantities i) (extraSupport i) (unitSupport i) (X.1.D.core r).data).coordinates l :=
  congrArg (fun a => a.coordinates l) (selectedMarkedCandidate_data (P i) (U i) (trees i) (closed i)
    (fixedSorts i) (fixedTotals i) (fixedQuantities i) (extraSupport i) (unitSupport i) X.1 r)

/-- Theorem 8.6, step 5. The two orders of arbitrary coefficient
change and supported context restriction recover the same entries
on the actual new charts of Definition 8.5. -/
theorem restrictedRecorded_entry_change (j : (actualAffineTestCover X.1.U f.left).I₀)
    (l : (Qctx i).Coordinate) :
    recordedCoordinate (smallDecl baseDecl) i after j l =
      recordedCoordinate (fun a => ((smallDecl decl) a).pullback f) i before j l := by
  let m := actualAffineTestCover_chartIndex X.1.U f.left j
  let g := chartEntryMap (actualAffineTestCover_chartMap X.1.U f.left j)
  have src := restrictedRecorded_entry U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport
    decl i X m l
  have tgt := restrictedRecorded_entry U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport
    baseDecl i (coefficientRecordedObject f decl i X) j l
  have entry := selectedChart_change f decl i X (U i) (trees i) (closed i)
    (fixedSorts i) (fixedTotals i) (fixedQuantities i) (extraSupport i) (unitSupport i) j l
  have pulled := recordedCoordinate_change (smallDecl decl) f i (small decl i X) j l
  have square := (congrArg g src).symm.trans pulled.symm
  exact tgt.trans (entry.trans square)

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals
