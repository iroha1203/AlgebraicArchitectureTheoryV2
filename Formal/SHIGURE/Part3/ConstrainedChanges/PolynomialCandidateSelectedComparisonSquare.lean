import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateSelectedComparisonVertex
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateNativeIndexedSquare

/-! # Naturality of restricted comparisons on generators

## Implementation notes

The theory square uses the supported representatives. The other
component is reflected by inclusion of all selected columns.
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
    (E : IndependentLawfulObjects (P := P) T j)

local notation "D1" => independentDiagramAtShape (P := Qctx i) (same i)
    (Subtype.val (smLaw i D)) (Subtype.property (smLaw i D))
local notation "E1" => independentDiagramAtShape (P := Qctx j) (same j)
    (Subtype.val (smLaw j E)) (Subtype.property (smLaw j E))
local notation "Rows" => ofIndependentDiagrams (alignment := same)
    (readIndependentLawfulObjects (P := P) T)

local notation "liftAt" => selectedComparisonVertex U trees closed fixedSorts fixedTotals
  fixedQuantities extraSupport unitSupport J A

local notation "πQ" => Quotient.functor S.NamedRelation
local notation "cols" => indexedSheafColumns (same := same) U trees closed fixedSorts fixedTotals
  fixedQuantities extraSupport unitSupport

/-- Theorem 8.6. Restriction retains the naturality square at every
edge of Definition 8.5, even across two different translation indices. -/
theorem selectedComparisonVertex_square (f : Comparison Rows J.theory ⟨i, D⟩ ⟨j, E⟩)
    (edge : S.Edge) :
    (D1).map ((πQ).map edge.2.2.toPath) ≫ (liftAt D E edge.2.1 f).val =
      (liftAt D E edge.1 f).val ≫ (E1).map ((πQ).map edge.2.2.toPath) := by
  let a := liftAt D E edge.1 f
  let b := liftAt D E edge.2.1 f
  apply nativeColumns_ext
  · exact nativeIndexedSquare_base (K).theory ((smLaw) i D) ((smLaw) j E)
      f.index edge a.val b.val a.property.1 b.property.1
  intro M
  funext x
  apply indexedSheafColumns_injective (same := same) U trees closed fixedSorts fixedTotals
    fixedQuantities extraSupport unitSupport E edge.2.1 M
  rw [PolynomialCandidateNativePins.map_comp, PolynomialCandidateNativePins.map_comp,
    Function.comp_apply, Function.comp_apply, b.property.2, indexedSheafColumns_map,
    indexedSheafColumns_map, a.property.2]
  have h := congrArg (fun g => PolynomialCandidateNativePins.map M g (cols D edge.1 M x))
    (f.whole.hom.naturality ((πQ).map edge.2.2.toPath))
  simpa only [PolynomialCandidateNativePins.map_comp, Function.comp_apply] using h

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals
