import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateNativeIndexedMap

/-! # Restricting a single external endpoint comparison

## Implementation notes

Apply the original supported representative of Construction 7.5
at one vertex. The fixed identification of Construction 8.8 is
not required to extend to a comparison of whole diagrams.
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
local notation "dD" => independentDiagramAtShape_vertexTheory (P := Qctx i) (same i)
    (Subtype.val (smLaw i D)) (Subtype.property (smLaw i D)) v
local notation "dE" => independentDiagramAtShape_vertexTheory (P := Qctx j) (same j)
    (Subtype.val (smLaw j E)) (Subtype.property (smLaw j E)) v
local notation "inclD" => indexedSheafColumns (same := same) U trees closed fixedSorts fixedTotals
  fixedQuantities extraSupport unitSupport D v
local notation "inclE" => indexedSheafColumns (same := same) U trees closed fixedSorts fixedTotals
  fixedQuantities extraSupport unitSupport E v

/-- Corollary 8.9. Restrict the actual native map on the
specified theory component and read its effect on every column. -/
def selectedEndpointArrow (f : (D0).obj w ⟶ (E0).obj w)
    (base : f.base ≫ eqToHom vE = eqToHom vD ≫ J.theory.map φ v) :
    {g : (D1).obj w ⟶ (E1).obj w //
      g.base ≫ eqToHom dE = eqToHom dD ≫ (K).theory.map φ v ∧
      ∀ (M : T.left.Modules) (x : Points M ((D1).obj w)),
        inclE M (PolynomialCandidateNativePins.map M g x) =
          PolynomialCandidateNativePins.map M f (inclD M x)} :=
  Classical.indefiniteDescription _ (nativeIndexedMap_exists U trees closed fixedSorts fixedTotals
    fixedQuantities extraSupport unitSupport J A D E φ v f base)

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals
