import Formal.SHIGURE.Part3.ConstrainedChanges.ArithmeticSyntaxSheaf
import Formal.SHIGURE.Part3.ConstrainedChanges.ArithmeticDiagramRestrictionFunctors
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateRestrictedSyntaxSquare

/-! # Restricting the framed syntax with the original Law support

## Implementation notes

Use the retained declarations, paths and comparison trees from the
free construction. A choice of an abstract quasi-inverse at each locus
would not specify how to restrict individual expressions and their marks.
-/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges.DiagramLaws

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams
open PolynomialCandidateIndependent IndependentMarkedDiagram PolynomialCandidateIndexedExecution

variable {k : Type u} [CommRing k] {I : Type u} [Groupoid.{u} I]
  {P : I → PolynomialDiagramSpec k} {S : FiniteDiagramPresentation.{u}}
  {same : ∀ i, (P i).shape = S} {T : Over (Spec (.of k))}
  (L : ∀ i, DiagramLaws (P i)) (J : OriginalDiagramIndex P S same)
  (d : ∀ i, OriginalExtraCoordinates (P i) T)

open PolynomialSupportedTerminals

variable {U : (i : I) → (v : (P i).shape.Vertex) → DeclarationContext (diagramPresentation (P i) v)}
  (D : ∀ i, (L i).Restriction (U i)) (A : IndexedContextInput P S same J U)

/-- Theorem 8.6 on all local expressions, their comparisons and the
independent diagrams. Every support condition on the new equations
is proved from the indicated names in the original vertex Laws. -/
def sheafRestrictionSquare :=
  restrictedSyntaxSquare (P := fun i => (L i).compile) U
    (fun i => (L i).pathTrees (D i).trees)
    (fun i => (L i).pathClosed (U i) (D i).trees (D i).closed)
    (fun i => (D i).fixedSorts) (fun i => (D i).fixedTotals) (fun i => (D i).fixedQuantities)
    (fun i => (L i).extraSupport (U i) (D i).extra (D i).keep)
    (fun i => (D i).unitSupport) (index L J) (contextInput L A)
    (fun i => (L i).labels (d i))

end SHIGURE.ConstrainedChanges.DiagramLaws
