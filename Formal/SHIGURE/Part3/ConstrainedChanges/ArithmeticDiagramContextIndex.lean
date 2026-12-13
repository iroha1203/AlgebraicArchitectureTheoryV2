import Formal.SHIGURE.Part3.ConstrainedChanges.ArithmeticDiagramIndex
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialDiagramContextModels

/-! # Compiling the original supported cross-index representatives

## Implementation notes

Compilation adds coefficient equations only. Reusing the marked names
and the original trees keeps the same translation index in Theorem 8.6.
Choosing representatives again could change the support condition.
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

/-- The same original representative trees and marked names give the
indexed restriction input on the coefficient presentation. -/
def contextInput (A : IndexedContextInput P Q same T U) :
    IndexedContextInput (fun i => (L i).compile) Q same (index L T) U where
  representatives := {
    representative := A.representatives.representative
    unit := A.representatives.unit
    composition := A.representatives.composition }
  supported := A.supported
  index_base := A.index_base
  edge_tree := A.edge_tree
  sharedSource_names := A.sharedSource_names
  sharedTarget_names := A.sharedTarget_names
  parameter_names := A.parameter_names

end SHIGURE.ConstrainedChanges.DiagramLaws
