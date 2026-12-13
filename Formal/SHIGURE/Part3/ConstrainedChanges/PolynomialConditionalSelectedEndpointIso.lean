import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalExternalEndpointInverse
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalSelectedEndpointCancel

/-! # Restriction of the external identification

## Implementation notes

Use the supported translation and its derived inverse. Each
direction restricts the given native arrow on the selected
columns, independently of any arrows at other vertices.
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
local notation "smLaw" => restrictedLawfulObject U trees closed fixedSorts fixedTotals
  fixedQuantities extraSupport unitSupport

open RealizationFamilies PolynomialCandidateNativePins
variable {i j : I} (D : IndependentLawfulObjects (P := P) T i)
    (E : IndependentLawfulObjects (P := P) T j) (φ : i ⟶ j) (v : S.Vertex)
local notation "w" => CategoryTheory.Functor.obj (Quotient.functor S.NamedRelation) v

local notation "D0" => independentDiagramAtShape (same i) D.val D.property
local notation "E0" => independentDiagramAtShape (same j) E.val E.property
local notation "D1" => independentDiagramAtShape (P := Qctx i) (same i)
    (Subtype.val (smLaw i D)) (Subtype.property (smLaw i D))
local notation "E1" => independentDiagramAtShape (P := Qctx j) (same j)
    (Subtype.val (smLaw j E)) (Subtype.property (smLaw j E))
local notation "vD" => independentDiagramAtShape_vertexTheory (same i) D.val D.property v
local notation "vE" => independentDiagramAtShape_vertexTheory (same j) E.val E.property v
local notation "sliceAt" => selectedEndpointArrow U trees closed fixedSorts fixedTotals
  fixedQuantities extraSupport unitSupport J A

/-- Corollary 8.9. Restrict a fixed identification at the
chosen vertex of an independent locally free diagram. -/
def selectedEndpointIso (α : (D0).obj w ≅ (E0).obj w)
    (base : α.hom.base ≫ eqToHom vE = eqToHom vD ≫ J.theory.map φ v) :
    (D1).obj w ≅ (E1).obj w where
  hom := (sliceAt D E φ v α.hom base).val
  inv := (sliceAt E D (Groupoid.inv φ) v α.inv (externalEndpoint_inverse J D E φ v α base)).val
  hom_inv_id := selectedEndpoint_cancel U trees closed fixedSorts fixedTotals fixedQuantities
    extraSupport unitSupport J A D E φ v (Groupoid.inv φ) α.hom α.inv base
    (externalEndpoint_inverse J D E φ v α base) (Groupoid.comp_inv φ) α.hom_inv_id
  inv_hom_id := selectedEndpoint_cancel U trees closed fixedSorts fixedTotals fixedQuantities
    extraSupport unitSupport J A E D (Groupoid.inv φ) v φ α.inv α.hom
    (externalEndpoint_inverse J D E φ v α base) base (Groupoid.inv_comp φ) α.inv_hom_id

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals
