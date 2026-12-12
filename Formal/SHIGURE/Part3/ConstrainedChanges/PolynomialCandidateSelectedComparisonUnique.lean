import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateSelectedComparison

/-! # Characterizing restriction on the original execution category

## Implementation notes

Columns determine only the state part of a morphism. Its index
arrow is kept separately to recover the theory part as well.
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

local notation "Rows" => ofIndependentDiagrams (alignment := same)
    (readIndependentLawfulObjects (P := P) T)
local notation "SmallRows" => ofIndependentDiagrams (D := Qctx) (alignment := same)
    (readIndependentLawfulObjects (P := Qctx) T)

local notation "liftAt" => selectedComparisonVertex U trees closed fixedSorts fixedTotals
  fixedQuantities extraSupport unitSupport J A

local notation "πQ" => Quotient.functor S.NamedRelation
local notation "cols" => indexedSheafColumns (same := same) U trees closed fixedSorts fixedTotals
  fixedQuantities extraSupport unitSupport

local notation "cut" => selectedComparison U trees closed fixedSorts fixedTotals
  fixedQuantities extraSupport unitSupport J A
/-- Theorem 8.6. The column squares and the prescribed index arrow
uniquely determine the restricted comparison of Definition 8.5. -/
theorem selectedComparison_unique (f : Comparison Rows J.theory ⟨i, D⟩ ⟨j, E⟩)
    (g : Comparison SmallRows (K).theory ⟨i, (smLaw) i D⟩ ⟨j, (smLaw) j E⟩)
    (hi : g.index = f.index)
    (comm : ∀ (z : S.Vertex) (M : T.left.Modules) x,
      cols E z M (PolynomialCandidateNativePins.map M (g.whole.hom.app ((πQ).obj z)) x) =
        PolynomialCandidateNativePins.map M (f.whole.hom.app ((πQ).obj z)) (cols D z M x)) :
    cut D E f = g := by
  refine Comparison.ext hi.symm (Iso.ext (NatTrans.ext ?_))
  funext z
  obtain ⟨a⟩ := z
  let m := liftAt D E a f
  change m.val = g.whole.hom.app ((πQ).obj a)
  apply nativeColumns_ext
  · let eqE := independentDiagramAtShape_vertexTheory (P := Qctx j) (same j)
      ((smLaw) j E).val ((smLaw) j E).property a
    apply (cancel_mono (eqToHom eqE)).1
    rw [m.property.1, ← hi]
    exact (g.vertex_base a).symm
  intro M
  funext x
  exact indexedSheafColumns_injective (same := same) U trees closed fixedSorts fixedTotals
    fixedQuantities extraSupport unitSupport E a M
    ((m.property.2 M x).trans (comm a M x).symm)

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals
