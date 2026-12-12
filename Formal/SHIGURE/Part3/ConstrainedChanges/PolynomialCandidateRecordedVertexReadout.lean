import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateCoefficientRecordedArrow
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateRecordedVertexTest

/-! # The original vertex of a coefficient comparison

## Implementation notes

Read the labelled model and the arrow on the original execution
before restricting to test schemes.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams
open PolynomialCandidateIndependent IndependentMarkedDiagram

variable {k : Type u} [CommRing k] {I : Type u} [Groupoid.{u} I]
    {P : I → PolynomialDiagramSpec k} {S : FiniteDiagramPresentation.{u}}
    {same : ∀ i, (P i).shape = S} {T : Over (Spec (.of k))}
    (J : OriginalDiagramIndex P S same)
    (decl : ∀ i, OriginalExtraCoordinates (P i) T)

variable (v : S.Vertex) (X Y : Σ i, RecordedCandidate decl i)

/-- Evaluate the actual marked model of Definition 8.5 before
restricting to a chart of the chosen cover. -/
abbrev recordedVertex :=
  (independentDiagramAtShape (same X.1) X.2.1.evaluate.val X.2.1.evaluate.property).obj ((Quotient.functor S.NamedRelation).obj v)

/-- Evaluate the entire matrix arrow of Theorem 8.6 at this vertex,
including its action on theories. -/
abbrev recordedVertexMap (a : RecordedMatrixHom J decl X Y) :
    recordedVertex (same := same) decl v X ⟶ recordedVertex (same := same) decl v Y :=
  letI := independentMarkedGroupoid J (readRecordedCandidate decl)
  (recordedMatrixHomEquiv J decl X Y a).val.whole.hom.app ((Quotient.functor S.NamedRelation).obj v)

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
