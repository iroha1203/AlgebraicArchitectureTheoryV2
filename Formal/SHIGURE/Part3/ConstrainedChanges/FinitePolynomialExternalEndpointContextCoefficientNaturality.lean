import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialExternalEndpointContextCoefficient
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialExternalEndpointContextCoefficientComparisonApp

/-! # The external endpoint square at the owning natural comparison -/

universe u

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory DeclarationContext PolynomialRealizations SemanticChanges
  SemanticChanges.SetTheory SemanticChanges.CompletionCandidates PolynomialTotalTerminals
  PolynomialIndexedOriginalDiagrams PolynomialIndexedCoefficients PolynomialIndexedNativeComparisons

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  {I : Type u} [Groupoid.{u} I]
  (P : I → PolynomialDiagramSpec k) (Q : FiniteDiagramPresentation.{u})
  (same : ∀ i, (P i).shape = Q) (T : OriginalDiagramIndex P Q same)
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

local notation "Cctx" => indexedDiagramContextSpecs P U trees closed fixedSorts fixedTotals
  fixedQuantities extraSupport unitSupport
local notation "ctx" => indexedContextObject P U trees closed fixedSorts fixedTotals
  fixedQuantities extraSupport unitSupport
variable (A : IndexedContextInput P Q same T U)
  {D E : IndexedSemanticDiagram P (R := R)} (φ : D.1 ⟶ E.1) (v : Q.Vertex)
  (α : totalAtShape (P D.1) Q (same D.1) D.2 v ≅ totalAtShape (P E.1) Q (same E.1) E.2 v)
  (base : α.hom.base = (T.theory.toTheoryIndex.theory v).map φ)

variable {S : Type u} [CommRing S] [Algebra k S] (b : R →ₐ[k] S)

local notation "actualVertex" => externalEndpointContextCoefficientActualVertexIso P Q same T U
  trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A b

local notation "αc" => externalEndpointCoefficientThenContext P Q same T U trees closed
  fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A φ v α base b
local notation "cα" => externalEndpointContextThenCoefficient P Q same T U trees closed
  fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A φ v α base b

/-- Replacing the two vertical presentations of a square preserves the
same horizontal identifications. -/
private theorem replaceSquareComponents {C : Type*} [Category C] {X X' Y Y' : C}
    {left : X ≅ Y} {right : X' ≅ Y'}
    {source source' : X ≅ X'} {target target' : Y ≅ Y'}
    (hs : source' = source) (ht : target' = target)
    (square : left ≪≫ target = source ≪≫ right) :
    left ≪≫ target' = source' ≪≫ right := by
  cases hs
  cases ht
  exact square

/-- Both transports of the same original external identification commute
with the actual components of the owning whole indexed natural isomorphism. -/
theorem indexedContextExternalEndpointCoefficient_naturalComponent :
    αc ≪≫ actualVertex E v = actualVertex D v ≪≫ cα := by
  have source := externalEndpointContextCoefficientVertexIso_app P Q same T U trees closed fixedSorts
    fixedTotals fixedQuantities extraSupport unitSupport A b D v
  have target := externalEndpointContextCoefficientVertexIso_app P Q same T U trees closed fixedSorts
    fixedTotals fixedQuantities extraSupport unitSupport A b E v
  have nominal := indexedContextExternalEndpointCoefficient P Q same T U trees closed fixedSorts
    fixedTotals fixedQuantities extraSupport unitSupport A φ v α base b
  exact replaceSquareComponents source target nominal

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals
