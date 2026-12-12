import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateColumnsAtShapeMap
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateRestrictedRecordedObject

/-! # Detecting restricted indexed sheaf comparisons

## Implementation notes

Package the common-shape column action at each actual translation
index. Retention reflects equality without any assumption on names.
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

variable {S : FiniteDiagramPresentation.{u}} {same : ∀ i, (P i).shape = S}
local notation "smLaw" => restrictedLawfulObject U trees closed fixedSorts fixedTotals
  fixedQuantities extraSupport unitSupport

open RealizationFamilies PolynomialCandidateNativePins
variable {i j : I} (D : IndependentLawfulObjects (P := P) T i)
    (E : IndependentLawfulObjects (P := P) T j) (v : S.Vertex)
local notation "w" => CategoryTheory.Functor.obj (Quotient.functor S.NamedRelation) v

/-- Theorem 8.6. Read the selected columns of Construction 7.5
in the full sheaf diagram at the actual translation index. -/
def indexedSheafColumns (M : T.left.Modules) :
    Points M ((independentDiagramAtShape (P := Qctx i) (same i) ((smLaw) i D).val ((smLaw) i D).property).obj w) →
    Points M ((independentDiagramAtShape (same i) D.val D.property).obj w) :=
  columnsAtShape (P i) (U i) (trees i) (closed i)
    (fixedSorts i) (fixedTotals i) (fixedQuantities i) (extraSupport i) (unitSupport i) D.val D.property S (same i) v M

/-- Theorem 8.6. Coincident images of retained columns of Definition
8.5 force equality already in the selected vertex. -/
theorem indexedSheafColumns_injective (M : T.left.Modules) :
    Function.Injective (indexedSheafColumns (same := same) U trees closed fixedSorts fixedTotals
      fixedQuantities extraSupport unitSupport D v M) :=
  columnsAtShape_injective (P i) (U i) (trees i) (closed i)
    (fixedSorts i) (fixedTotals i) (fixedQuantities i) (extraSupport i) (unitSupport i) D.val D.property S (same i) v M

/-- Theorem 8.6. The action of every arrow of the original execution
quotient commutes with reading the retained columns of Definition 8.5. -/
theorem indexedSheafColumns_map (b : S.Vertex) (f : w ⟶ (Quotient.functor S.NamedRelation).obj b)
    (M : T.left.Modules) (x : Points M
      ((independentDiagramAtShape (P := Qctx i) (same i) ((smLaw) i D).val ((smLaw) i D).property).obj w)) :
    indexedSheafColumns (same := same) U trees closed fixedSorts fixedTotals
      fixedQuantities extraSupport unitSupport D b M
      (PolynomialCandidateNativePins.map M
        ((independentDiagramAtShape (P := Qctx i) (same i) ((smLaw) i D).val ((smLaw) i D).property).map f) x) =
    PolynomialCandidateNativePins.map M ((independentDiagramAtShape (same i) D.val D.property).map f)
      (indexedSheafColumns (same := same) U trees closed fixedSorts fixedTotals
        fixedQuantities extraSupport unitSupport D v M x) :=
  columnsAtShape_map (P i) (U i) (trees i) (closed i)
    (fixedSorts i) (fixedTotals i) (fixedQuantities i) (extraSupport i) (unitSupport i) D.val D.property S (same i) v b f M x

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals
