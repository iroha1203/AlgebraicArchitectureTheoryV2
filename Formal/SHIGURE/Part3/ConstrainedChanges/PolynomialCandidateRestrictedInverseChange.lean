import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateRestrictedRecordedObject
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateRecordedInverseEntry

/-! # Two orders of restriction on the recorded inverse variables

## Implementation notes

Use uniqueness after re-extraction on each side. In both orders the
source inverse is mapped by the same affine refinement leg.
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

/-- Theorem 8.6. Read back the inverse of the restricted candidate
over each original chart. Definition 8.5 supplies the unit records. -/
theorem restrictedRecorded_inverse (r : X.1.U.I₀) (l : (P i).UnitName) :
    recordedInverse (smallDecl decl) i (small decl i X) r l = recordedInverse decl i X r l :=
  selectedMarkedCandidate_inverse (P i) (U i) (trees i) (closed i)
    (fixedSorts i) (fixedTotals i) (fixedQuantities i) (extraSupport i) (unitSupport i) (decl i) X.1 X.2
    (small decl i X).2 r l

/-- Theorem 8.6, step 5. Either order of arbitrary coefficient
change and supported restriction gives the same actual inverse
variables on the re-extracted charts of Definition 8.5. -/
theorem restrictedRecorded_inverse_change (j : (actualAffineTestCover X.1.U f.left).I₀)
    (l : (P i).UnitName) :
    recordedInverse (smallDecl baseDecl) i after j l =
      recordedInverse (fun a => ((smallDecl decl) a).pullback f) i before j l := by
  let m := actualAffineTestCover_chartIndex X.1.U f.left j
  let g := chartEntryMap (actualAffineTestCover_chartMap X.1.U f.left j)
  have src := restrictedRecorded_inverse U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport
    decl i X m l
  have tgt := restrictedRecorded_inverse U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport
    baseDecl i (coefficientRecordedObject f decl i X) j l
  have pulled := coefficientRecordedObject_inverse f (smallDecl decl) i (small decl i X) j l
  exact tgt.trans ((coefficientRecordedObject_inverse f decl i X j l).trans
    ((congrArg g src).symm.trans pulled.symm))

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals
