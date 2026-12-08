import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndexedMarkedExecution
import Formal.SHIGURE.Part3.ConstrainedChanges.ConstrainedFamily

/-! # Read the selected native change of an original marked diagram -/

universe u w

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution

open AlgebraicGeometry CategoryTheory
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams

/-- The original vertex selected by either endpoint of the named edge. -/
def markedIndexedEndpointVertex {Q : FiniteDiagramPresentation.{u}} (edge : Q.Edge)
    (side : EndpointChoice) : Q.Vertex :=
  match side with
  | .source => edge.1
  | .target => edge.2.1

variable {k : Type u} [CommRing k] {I : Type u} [Groupoid.{u} I]
    {P : I → PolynomialDiagramSpec k} {Q : FiniteDiagramPresentation.{u}}
    {same : ∀ i, (P i).shape = Q} {X : Scheme.{u}} {O : I → Type w}
    (N : Diagrams (X := X) (same := same) O) (T : OriginalTheoryIndex P Q same)
    (marks : NamedPins N)

/-- Each original record supplies its selected generator as an actual
change. The original whole diagram comparison supplies its arrow square. -/
def markedIndexedEdgeReadout (edge : Q.Edge) :
    letI := markedGroupoid N T marks
    (Σ i, O i) ⥤ ChangeGroupoid (TotalCategory (sheafPolynomialDiagramSemantics X)) := by
  letI := markedGroupoid N T marks
  let generator := (Quotient.functor Q.NamedRelation).map edge.2.2.toPath
  exact {
    obj := fun D => SemanticChanges.change _ ((N.diagram D.1 D.2).map generator)
    map := fun f => ⟨Arrow.isoMk
      (f.val.whole.app ((Quotient.functor Q.NamedRelation).obj edge.1))
      (f.val.whole.app ((Quotient.functor Q.NamedRelation).obj edge.2.1))
      (f.val.whole.hom.naturality generator).symm⟩
    map_id := fun _ => by
      apply Core.hom_ext
      apply Arrow.hom_ext <;> rfl
    map_comp := fun _ _ => by
      apply Core.hom_ext
      apply Arrow.hom_ext <;> rfl }

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
