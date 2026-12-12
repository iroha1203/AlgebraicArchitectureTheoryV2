import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateTestColumnsAtShape
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateSelectedComparison

/-! # Local action of the actual restricted comparison

## Implementation notes

Use the comparison on the entire execution quotient at the
chosen common vertex, then pull it to an arbitrary test scheme.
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
    (E : IndependentLawfulObjects (P := P) T j) (v : S.Vertex)
local notation "w" => CategoryTheory.Functor.obj (Quotient.functor S.NamedRelation) v

local notation "D1" => independentDiagramAtShape (P := Qctx i) (same i)
    (Subtype.val (smLaw i D)) (Subtype.property (smLaw i D))
local notation "Rows" => ofIndependentDiagrams (alignment := same)
    (readIndependentLawfulObjects (P := P) T)
local notation "cols" => indexedSheafColumns (same := same) U trees closed fixedSorts fixedTotals
  fixedQuantities extraSupport unitSupport

variable {Y : Scheme.{u}} (q : Y ⟶ T.left) (N : Y.Modules)
local notation "pull" => nativePolynomialPullback q
local notation "cut" => selectedComparison U trees closed fixedSorts fixedTotals
  fixedQuantities extraSupport unitSupport J A

omit [Groupoid I] in
/-- Theorem 8.6. On each test, inclusion of the retained columns
of Construction 7.5 still detects equality in the selected diagram. -/
theorem indexedSheafColumns_test_injective :
    Function.Injective (testColumns q (cols D v) N) :=
  columnsAtShape_test_injective (P i) (U i) (trees i) (closed i)
    (fixedSorts i) (fixedTotals i) (fixedQuantities i) (extraSupport i)
    (unitSupport i) D.val D.property S (same i) v q N

/-- Theorem 8.6, step 5. Even for local frames not defined over the
base, the supported restriction of a comparison of Definition 8.5
acts by exactly its original module maps on the retained coordinates. -/
theorem selectedComparison_test (f : Comparison Rows J.theory ⟨i, D⟩ ⟨j, E⟩)
    (x : Points N ((pull).obj ((D1).obj w))) :
    testColumns q (cols E v) N (PolynomialCandidateNativePins.map N
      ((pull).map ((cut D E f).whole.hom.app w)) x) =
    PolynomialCandidateNativePins.map N ((pull).map (f.whole.hom.app w))
      (testColumns q (cols D v) N x) := by
  apply testColumns_square
  · exact fun a p => columnsAtShape_pre (P j) (U j) (trees j) (closed j)
      (fixedSorts j) (fixedTotals j) (fixedQuantities j) (extraSupport j)
      (unitSupport j) E.val E.property S (same j) v a p
  exact selectedComparison_columns U trees closed fixedSorts fixedTotals
    fixedQuantities extraSupport unitSupport J A D E v f

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals
