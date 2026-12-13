import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateCanonicalIndexedHom
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateMatrixGroupoidTransport

/-! # The marked matrix groupoid on each object's own fppf chart presentation -/

universe u v w w'

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution

open AlgebraicGeometry CategoryTheory
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams

/-- Infer the matrix Hom type for Theorem 8.6 from the domain of the marked Hom equivalence on each
pair of charts. -/
private abbrev equivalenceSource {A : Type v} {B : Type w} (_ : A ≃ B) := A

variable {k : Type u} [CommRing k] {I : Type u} [Groupoid.{u} I]
    {P : I → PolynomialDiagramSpec k} {S : FiniteDiagramPresentation.{u}}
    {same : ∀ i, (P i).shape = S} (J : OriginalDiagramIndex P S same)
    (T : Over (Spec (.of k)))

/-- Chart presentations with object-dependent covers form their original
indexed matrix groupoid. Each Hom is the full compatible dual-chart GL
family, including every original named mark. -/
def canonicalIndexedMatrixGroupoid : Groupoid (IndexedChartObject (P := P) T) := by
  letI := originalMarkedGroupoid J T
  exact matrixGroupoid (fun D E => equivalenceSource (canonicalIndexedMarkedHomEquiv J T D E))
    (canonicalIndexedMarkedHomEquiv J T)

/-- Evaluate a compatible GL family as its whole native comparison,
preserving composition, identity, and the original theory index. -/
def canonicalIndexedMatrixEvaluation :
    @CategoryTheory.Functor (IndexedChartObject (P := P) T) (canonicalIndexedMatrixGroupoid J T).toCategory
      (IndexedChartObject (P := P) T) (originalMarkedGroupoid J T).toCategory := by
  letI := originalMarkedGroupoid J T
  exact matrixEvaluation (fun D E => equivalenceSource (canonicalIndexedMarkedHomEquiv J T D E))
    (canonicalIndexedMarkedHomEquiv J T)

/-- Equality of matrix Homs is exactly equality of the original actual
native Homs, and every such native Hom is recovered. -/
def canonicalIndexedMatrixEvaluationFullyFaithful :
    @CategoryTheory.Functor.FullyFaithful
      (IndexedChartObject (P := P) T) (canonicalIndexedMatrixGroupoid J T).toCategory
      (IndexedChartObject (P := P) T) (originalMarkedGroupoid J T).toCategory
      (canonicalIndexedMatrixEvaluation J T) := by
  letI := originalMarkedGroupoid J T
  exact matrixEvaluationFullyFaithful
    (fun D E => equivalenceSource (canonicalIndexedMarkedHomEquiv J T D E)) (canonicalIndexedMarkedHomEquiv J T)

/-- The compatible matrix groupoid and the marked native descent groupoid
on the original chart objects are equivalent. -/
def canonicalIndexedMatrixGroupoidEquivalence :
    @CategoryTheory.Equivalence (IndexedChartObject (P := P) T) (IndexedChartObject (P := P) T)
      (canonicalIndexedMatrixGroupoid J T).toCategory (originalMarkedGroupoid J T).toCategory := by
  letI := originalMarkedGroupoid J T
  exact matrixEvaluationEquivalence
    (fun D E => equivalenceSource (canonicalIndexedMarkedHomEquiv J T D E)) (canonicalIndexedMarkedHomEquiv J T)

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
