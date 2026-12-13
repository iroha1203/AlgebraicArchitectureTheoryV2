import Formal.SHIGURE.Part3.ConstrainedChanges.ArithmeticDiagramRestriction
import Formal.SHIGURE.Part3.ConstrainedChanges.ArithmeticDiagramContextIndex
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialDiagramProperTerminals

/-! # The indexed arithmetic restriction on all diagrams and words

## Implementation notes

The common diagram context is the existing supported presentation for
the compiled equations. Its context inputs below all come from the
original primitive data. Keeping the original indexed syntax functor
also preserves the actual rule substitution on each input word.
-/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges.DiagramLaws

open CategoryTheory PolynomialRealizations SemanticChanges SemanticChanges.CompletionCandidates
  PolynomialIndexedOriginalDiagrams PolynomialSupportedTerminals MvPolynomial DeclarationContext

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  {I : Type u} [Groupoid.{u} I] {P : I → PolynomialDiagramSpec k}
  (L : ∀ i, DiagramLaws (P i))
  {Q : FiniteDiagramPresentation.{u}} {same : ∀ i, (P i).shape = Q}
  {T : OriginalDiagramIndex P Q same}
  {U : (i : I) → (v : (P i).shape.Vertex) → DeclarationContext (diagramPresentation (P i) v)}
  (D : ∀ i, (L i).Restriction (U i)) (A : IndexedContextInput P Q same T U)

/-- The target index is built from the given representatives and their
restrictions, with no action on completed models supplied. -/
def targetIndex : OriginalDiagramIndex (fun i => (D i).target) Q same :=
  indexedContextOriginalDiagramIndex (fun i => (L i).compile) Q same (index L T) U
    (fun i => (L i).pathTrees (D i).trees)
    (fun i => (L i).pathClosed (U i) (D i).trees (D i).closed)
    (fun i => (D i).fixedSorts) (fun i => (D i).fixedTotals) (fun i => (D i).fixedQuantities)
    (fun i => (L i).extraSupport (U i) (D i).extra (D i).keep)
    (fun i => (D i).unitSupport) (contextInput L A)

/-- Apply the original supported restriction to every native arrow. -/
def restrictNative (R : Type u) [CommRing R] [Algebra k R] :
    letI := indexedSemanticGroupoid (R := R) (fun i => (L i).compile) Q same (index L T)
    letI := indexedSemanticGroupoid (R := R) (fun i => (D i).target) Q same (targetIndex L D A)
    IndexedSemanticDiagram (fun i => (L i).compile) (R := R) ⥤
      IndexedSemanticDiagram (fun i => (D i).target) (R := R) :=
  indexedSemanticContextFunctor (R := R) (fun i => (L i).compile) Q same (index L T) U
    (fun i => (L i).pathTrees (D i).trees)
    (fun i => (L i).pathClosed (U i) (D i).trees (D i).closed)
    (fun i => (D i).fixedSorts) (fun i => (D i).fixedTotals) (fun i => (D i).fixedQuantities)
    (fun i => (L i).extraSupport (U i) (D i).extra (D i).keep)
    (fun i => (D i).unitSupport) (contextInput L A)

/-- Substitute into the original grammar over all translation indices. -/
def restrictWords (R : Type u) [CommRing R] [Algebra k R] :
    letI := indexedCandidateGroupoid (R := R) (fun i => (L i).compile) Q same (index L T)
    letI := indexedCandidateGroupoid (R := R) (fun i => (D i).target) Q same (targetIndex L D A)
    SyntaxGroupoid (indexedDiagramPresentation (fun i => (L i).compile) R) ⥤
      SyntaxGroupoid (indexedDiagramPresentation (fun i => (D i).target) R) :=
  indexedContextSyntaxFunctor (R := R) (fun i => (L i).compile) Q same (index L T) U
    (fun i => (L i).pathTrees (D i).trees)
    (fun i => (L i).pathClosed (U i) (D i).trees (D i).closed)
    (fun i => (D i).fixedSorts) (fun i => (D i).fixedTotals) (fun i => (D i).fixedQuantities)
    (fun i => (L i).extraSupport (U i) (D i).extra (D i).keep)
    (fun i => (D i).unitSupport) (contextInput L A)

end SHIGURE.ConstrainedChanges.DiagramLaws
