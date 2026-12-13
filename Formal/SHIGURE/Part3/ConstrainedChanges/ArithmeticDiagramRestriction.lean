import Formal.SHIGURE.Part3.ConstrainedChanges.ArithmeticDiagramPathTrees
import Formal.SHIGURE.Part3.ConstrainedChanges.ArithmeticDiagramSelection

/-! # Original data of a supported arithmetic diagram restriction

## Implementation notes

We use the original supported-diagram hypotheses for fixed vocabulary,
path trees and the authored extra equations and units. Only declaration
support is supplied for the retained arithmetic Laws. Their many compiled
coefficient equations require no further data.
-/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges.DiagramLaws

open PolynomialRealizations SemanticChanges SemanticChanges.CompletionCandidates
  PolynomialSupportedTerminals MvPolynomial DeclarationContext

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k} (L : DiagramLaws P)
  (U : (v : P.shape.Vertex) → DeclarationContext (diagramPresentation P v))

/-- The original context conditions plus the primitive dependencies of
each active Law. To forget some Laws first, use this on `L.select S`. -/
structure Restriction where
  trees : DiagramPathTrees P
  closed : (diagramPathChoices P trees).Closed U
  fixedSorts : ∀ f s, Declaration.sort ((P.fixedNames f).val.onSort s) ∈
    (U (P.fixedVertex f)).declarations
  fixedTotals : ∀ f t, Declaration.total ((P.fixedNames f).val.onTotal t) ∈
    (U (P.fixedVertex f)).declarations
  fixedQuantities : ∀ f q, Declaration.quantity ((P.fixedNames f).val.onQuantity q) ∈
    (U (P.fixedVertex f)).declarations
  extra : ∀ i, (↑(P.extraEquation i).vars : Set P.Coordinate) ⊆ retainedDiagramCoordinates P U
  units : ∀ i, (↑(P.unitValue i).vars : Set P.Coordinate) ⊆ retainedDiagramCoordinates P U
  keep : ∀ v i, ArithmeticSupport.names (P := diagramPresentation P v) (L.law v i) ⊆
    (U v).declarations

namespace Restriction

variable {L U} (D : L.Restriction U)

include D in
/-- The unit locus still uses only the coordinates of the retained names. -/
theorem unitSupport (i : L.compile.UnitName) :
    (↑(L.compile.unitValue i).vars : Set L.compile.Coordinate) ⊆
      retainedDiagramCoordinates L.compile U :=
  fun c hc => (L.retained_iff U c).mpr (D.units i hc)

/-- Apply the original supported diagram construction to the compiled
presentation, with every additional variable-support obligation discharged. -/
def target : PolynomialDiagramSpec k :=
  supportedDiagramSpec L.compile U (L.pathTrees D.trees) (L.pathClosed U D.trees D.closed)
    D.fixedSorts D.fixedTotals D.fixedQuantities (L.extraSupport U D.extra D.keep) D.unitSupport

end Restriction

end SHIGURE.ConstrainedChanges.DiagramLaws
