import Formal.SHIGURE.Part3.ConstrainedChanges.ArithmeticSelectedLaw
import Formal.SHIGURE.Part3.ConstrainedChanges.ArithmeticDiagramRestriction

/-! # The original vertex equations on the restricted native diagrams

## Implementation notes

Read the retained expressions of Definition 6.1 directly on the target
signature. Compiling them a second time would duplicate the coefficient
conditions already present in the restricted equations.
-/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges.DiagramLaws

open PolynomialRealizations SemanticChanges SemanticChanges.CompletionCandidates
  PolynomialSupportedTerminals MvPolynomial DeclarationContext

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k} (L : DiagramLaws P)
  (U : (v : P.shape.Vertex) → DeclarationContext (diagramPresentation P v))

namespace Restriction

variable {R : Type u} [CommRing R] [Algebra k R] {L U} (D : L.Restriction U)

/-- Read each selected Law on the smaller declaration signature itself. -/
def laws : DiagramLaws D.target where
  Name := L.Name
  finite := L.finite
  law v i := ArithmeticSupport.select (L.law v i) (D.keep v i)

/-- The original supported reduction acts on all the active equations
and on every original diagram component at once. -/
def semantic (M : SemanticDiagram L.compile R) : SemanticDiagram D.target R :=
  diagramContextSemantic L.compile U (L.pathTrees D.trees) (L.pathClosed U D.trees D.closed)
    D.fixedSorts D.fixedTotals D.fixedQuantities (L.extraSupport U D.extra D.keep) D.unitSupport M

/-- The actual selected model at each vertex retains the assigned rank and
all primitive maps on the retained names. -/
theorem semantic_model (M : SemanticDiagram L.compile R) (v : P.shape.Vertex) :
    ((D.semantic M).models v).val = (M.models v).val.restrict (Selected.names (U v)) := rfl

/-- The two sides of every retained equation agree over every test algebra
on the actual result of restriction, before any syntax is chosen. -/
theorem semantic_holds (M : SemanticDiagram L.compile R) :
    D.laws.Holds (D.semantic M) := by
  intro v i
  letI : IsEmpty (diagramPresentation P v).signature.Rel := P.relationEmpty v
  letI : IsEmpty (diagramPresentation P v).signature.Partial := P.partialEmpty v
  exact (ArithmeticSupport.satisfiesLaw_select_iff (U := U v) (rank := P.rank v)
    (M.models v).val (algebraMap k R) (L.law v i) (D.keep v i)).mpr (L.forget_holds M v i)

end Restriction

end SHIGURE.ConstrainedChanges.DiagramLaws
