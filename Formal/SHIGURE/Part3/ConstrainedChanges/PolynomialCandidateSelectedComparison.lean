import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateSelectedComparisonInverse
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateSelectedComparisonSquare

/-! # Restricting the original comparison on every path

## Implementation notes

Use the same quotient lifting as for coefficient change.
The restricted vertex chosen above supplies both the index
equation and the action on every retained column.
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

variable [Groupoid.{u} I] {S : FiniteDiagramPresentation.{u}} {same : ∀ i, (P i).shape = S}
    (J : OriginalDiagramIndex P S same) (A : IndexedContextInput P S same J U)
local notation "K" => indexedContextOriginalDiagramIndex P S same J U trees closed
    fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A
local notation "smLaw" => restrictedLawfulObject U trees closed fixedSorts fixedTotals
  fixedQuantities extraSupport unitSupport

open RealizationFamilies PolynomialCandidateNativePins
variable {i j : I} (D : IndependentLawfulObjects (P := P) T i)
    (E : IndependentLawfulObjects (P := P) T j) (v : S.Vertex)
local notation "w" => CategoryTheory.Functor.obj (Quotient.functor S.NamedRelation) v

local notation "D1" => independentDiagramAtShape (P := Qctx i) (same i)
    (Subtype.val (smLaw i D)) (Subtype.property (smLaw i D))
local notation "E1" => independentDiagramAtShape (P := Qctx j) (same j)
    (Subtype.val (smLaw j E)) (Subtype.property (smLaw j E))
local notation "Rows" => ofIndependentDiagrams (alignment := same)
    (readIndependentLawfulObjects (P := P) T)
local notation "SmallRows" => ofIndependentDiagrams (D := Qctx) (alignment := same)
    (readIndependentLawfulObjects (P := Qctx) T)

local notation "liftAt" => selectedComparisonVertex U trees closed fixedSorts fixedTotals
  fixedQuantities extraSupport unitSupport J A

local notation "πQ" => Quotient.functor S.NamedRelation
local notation "cols" => indexedSheafColumns (same := same) U trees closed fixedSorts fixedTotals
  fixedQuantities extraSupport unitSupport

/-- Theorem 8.6. A comparison of Definition 8.5 on the original
execution category restricts over exactly its given index arrow. -/
def selectedComparison (f : Comparison Rows J.theory ⟨i, D⟩ ⟨j, E⟩) :
    Comparison SmallRows (K).theory ⟨i, (smLaw) i D⟩ ⟨j, (smLaw) j E⟩ where
  index := f.index
  whole := Quotient.natIsoLift S.NamedRelation
    (Paths.liftNatIso (F := πQ ⋙ D1) (G := πQ ⋙ E1)
    (fun z => selectedComparisonVertexIso U trees closed fixedSorts fixedTotals
      fixedQuantities extraSupport unitSupport J A D E z f)
    (fun {a b} g => selectedComparisonVertex_square U trees closed fixedSorts fixedTotals
      fixedQuantities extraSupport unitSupport J A D E f ⟨a,b,g⟩))
  vertex_base z := (liftAt D E z f).property.1

/-- Theorem 8.6. Inclusion intertwines the whole restricted action
with the given comparison on every module column. -/
theorem selectedComparison_columns (f : Comparison Rows J.theory ⟨i, D⟩ ⟨j, E⟩)
    (M : T.left.Modules) (x : Points M ((D1).obj w)) :
    cols E v M (PolynomialCandidateNativePins.map M
      ((selectedComparison U trees closed fixedSorts fixedTotals
        fixedQuantities extraSupport unitSupport J A D E f).whole.hom.app w) x) =
    PolynomialCandidateNativePins.map M (f.whole.hom.app w) (cols D v M x) :=
  (liftAt D E v f).property.2 M x

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals
