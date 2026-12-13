import Formal.SHIGURE.Part3.ConstrainedChanges.ArithmeticSyntaxSheaf
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalFramedStrictRecovery

/-! # Arithmetic sheaf solutions at an independently fixed endpoint

## Implementation notes

The evaluation of Construction 8.8 sees the identification of the
actual endpoint. Form the conditional fiber over the original marked
diagram with its sheaf Laws. Fixing only its coordinate matrices would
lose evaluations that distinguish different identifications.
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


variable (edge : S.Edge) (side : EndpointChoice)
  (fixed : ModelGroupoid (TotalCategory (sheafPolynomialDiagramSemantics T.left)))

local notation "gate" => sheafLocus L J d
local notation "ev" => syntaxSheafEquivalence L J d
local notation "edgeMap" => gatedIndependentIndexedEdge J T gate edge

/-- Corollary 8.9. The actual local syntax over all arithmetic Laws
recovers every independent solution, with its prescribed identification. -/
def sheafSolutions {Z : Type*} :
    letI := independentLawfulGroupoid J T
    ∀ (E : RecordEndpointFiber edgeMap side fixed ⥤ Discrete Z) (V : Set Z),
    EvaluatedFiber (candidateEndpointComparison ev (edgeMap ⋙ side.functor _) fixed ⋙ E) V ≌
      EvaluatedFiber E V := by
  letI := independentLawfulGroupoid J T
  intro E V
  exact (evaluatedRecoveryOver ev (edgeMap ⋙ side.functor _) fixed E V).val

/-- The same solutions are equivalent to the presentation with
identity identification after expanding the original records. -/
def sheafStrict {Z : Type*} :
    letI := independentLawfulGroupoid J T
    ∀ (E : RecordEndpointFiber edgeMap side fixed ⥤ Discrete Z) (V : Set Z),
    EvaluatedFiber (candidateEndpointComparison ev (edgeMap ⋙ side.functor _) fixed ⋙ E) V ≌
      EvaluatedFiber ((strictEndpointPresentation edgeMap side fixed).functor ⋙ E) V := by
  letI := independentLawfulGroupoid J T
  intro E V
  exact (sheafSolutions L J d edge side fixed E V).trans
    (evaluatedPresentation (strictEndpointPresentation edgeMap side fixed) E V).symm

end SHIGURE.ConstrainedChanges.DiagramLaws
