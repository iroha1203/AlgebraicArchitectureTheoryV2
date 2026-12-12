import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateSelectedComparisonUnique
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateContextPinNames

/-! # Restriction of independent marked execution diagrams

## Implementation notes

The functor acts on the independent sheaf model. In particular
the comparison does not require a choice of atlas. The proof uses
the actual index and columns even when the index action is not faithful.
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

local notation "cols" => indexedSheafColumns (same := same) U trees closed fixedSorts fixedTotals
  fixedQuantities extraSupport unitSupport

local notation "cut" => selectedComparison U trees closed fixedSorts fixedTotals
  fixedQuantities extraSupport unitSupport J A

local notation "allG" => independentLawfulGroupoid J T
local notation "partG" => independentLawfulGroupoid K T

/-- Theorem 8.6, step 5. Restrict the independent diagrams of Definition
8.5 and their original marked comparisons along Construction 7.5. -/
def restrictedLawfulFunctor :
    letI := allG
    letI := partG
    (Σ i, IndependentLawfulObjects (P := P) T i) ⥤
      (Σ i, IndependentLawfulObjects (P := Qctx) T i) := by
  letI := allG
  letI := partG
  refine {
    obj := fun X => ⟨X.1, (smLaw) X.1 X.2⟩
    map := fun {X Y} f => ⟨cut X.2 Y.2 f.val,
      context_preservesNamedPins U trees closed fixedSorts fixedTotals
        fixedQuantities extraSupport unitSupport J A
        X Y f.val _ rfl (fun z => selectedComparison_columns U trees closed fixedSorts fixedTotals
          fixedQuantities extraSupport unitSupport J A X.2 Y.2 z f.val) f.property⟩
    map_id := ?_
    map_comp := ?_ }
  · intro X
    apply Subtype.ext
    refine selectedComparison_unique U trees closed fixedSorts fixedTotals
      fixedQuantities extraSupport unitSupport J A X.2 X.2
      (Comparison.refl X) (Comparison.refl _) rfl ?_
    intro z M x
    change cols X.2 z M (PolynomialCandidateNativePins.map M (𝟙 _) x) =
      PolynomialCandidateNativePins.map M (𝟙 _) (cols X.2 z M x)
    rw [PolynomialCandidateNativePins.map_id, PolynomialCandidateNativePins.map_id]
    rfl
  intro X Y Z f g
  apply Subtype.ext
  refine selectedComparison_unique U trees closed fixedSorts fixedTotals
    fixedQuantities extraSupport unitSupport J A X.2 Z.2
    (f.val.trans g.val) ((cut X.2 Y.2 f.val).trans (cut Y.2 Z.2 g.val)) rfl ?_
  intro z M x
  simp only [Comparison.trans, Iso.trans_hom, NatTrans.comp_app,
    PolynomialCandidateNativePins.map_comp, Function.comp_apply, selectedComparison_columns]

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals
