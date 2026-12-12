import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateSelectedSheafEdge
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateSelectedSheafFixed
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateSelectedSheafShared

/-! # Context restriction of the independent marked diagrams of Definition 8.5

## Implementation notes

Keep the sheaf carriers on the retained sorts. The original identities
on shared edges and the original parameter columns can then be used
without choosing any local basis.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory MvPolynomial PolynomialRealizations DeclarationContext
  SemanticChanges SemanticChanges.SetTheory SemanticChanges.CompletionCandidates

open AlgebraicGeometry PolynomialCandidateIndependent IndependentMarkedDiagram

variable {k : Type u} [CommRing k] (P : PolynomialDiagramSpec k)
    (U : (v : P.shape.Vertex) → DeclarationContext (diagramPresentation P v))
    (trees : DiagramPathTrees P)
    (closed : (diagramPathChoices P trees).Closed (fun v => U (show P.shape.Vertex from v)))
    (fs : ∀ f s, Declaration.sort ((P.fixedNames f).val.onSort s) ∈
      (U (P.fixedVertex f)).declarations)
    (ft : ∀ f t, Declaration.total ((P.fixedNames f).val.onTotal t) ∈
      (U (P.fixedVertex f)).declarations)
    (fq : ∀ f q, Declaration.quantity ((P.fixedNames f).val.onQuantity q) ∈
      (U (P.fixedVertex f)).declarations)
    (es : ∀ i, (↑(P.extraEquation i).vars : Set P.Coordinate) ⊆ retainedDiagramCoordinates P U)
    (us : ∀ i, (↑(P.unitValue i).vars : Set P.Coordinate) ⊆ retainedDiagramCoordinates P U)
    {T V : Over (Spec (.of k))} (D : IndependentMarkedDiagram P T)

local notation "Qctx" => supportedDiagramSpec P U trees closed fs ft fq es us

attribute [local instance] independentFixedRelEmpty independentFixedPartialEmpty

/-- Theorem 8.6, step 5. The supported specification of Construction
7.5 receives the entire original marked sheaf diagram by restriction.
The fixed names stay separate and all retained parameters use their
original columns. Path relations are checked separately. -/
def selectedSheafDiagram : IndependentMarkedDiagram Qctx T where
  model v := selectedSheafVertex P U (D.model v)
  edge e := selectedSheafEdge P U trees closed (D.edge e)
  fixedMark f := selectedSheafFixed P U (P.fixedNames f).val (fs f) (ft f) (fq f) (D.fixedMark f)
  sharedFrame v s hs := D.sharedFrame v s.val
    (selectedSheafShared P U trees closed fs ft fq es us v s hs)
  sharedComm e s hs := D.sharedComm e s.val hs
  parameter p := D.parameter p.val

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals
