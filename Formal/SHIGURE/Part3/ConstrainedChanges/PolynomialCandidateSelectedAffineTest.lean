import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateSelectedSheafDiagram
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentExtraTests
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateSelectedVertexPullback
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateNamedAffine

/-! # The selected affine test of a marked sheaf diagram

## Implementation notes

Use the original test map and frames. Reindexing the test vertex
through the pullback square lets the affine extraction theorem apply.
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

local notation "Ds" => selectedSheafDiagram P U trees closed fs ft fq es us D

variable {R : Type u} [CommRing R] {q : Spec (.of R) ⟶ T.left} (a : D.OriginalAffineTest q)

/-- Theorem 8.6, step 5. Retain the actual frames of Definition 8.5.
All new shared positions already had their required shared frame. -/
def selectedAffineTest : (Ds).OriginalAffineTest q where
  frame v s := a.frame v s.val
  shared v s h := a.shared v s.val (selectedSheafShared P U trees closed fs ft fq es us v s h)

/-- Theorem 8.6, step 5. Restrict the independent sheaf diagram
before testing. In the retained frames the entire natural structure
is the original one restricted to the names of Construction 7.5. -/
theorem selectedAffineTest_structure (v : P.shape.Vertex) :
    (SheafPolynomialModel.toSpecNaturalModel (R := R) (T := (Qctx).theory v) (rank := (Qctx).rank v)
      ((Qctx).degree v) (((Ds).model v).pullback q)
        ((selectedAffineTest P U trees closed fs ft fq es us D a).frame v)).val =
      (SheafPolynomialModel.toSpecNaturalModel (R := R) (T := P.theory v) (rank := P.rank v)
        (P.degree v) ((D.model v).pullback q) (a.frame v)).val.restrict (Selected.names (U v)) :=
  (specStructure_eq (S := equationTheory (selectedEquation (U v)))
    ((P.degree v).restrict (Selected.names (U v))) (selectedSheafVertex_pullback P U (D.model v) q)
    (fun s => a.frame v s.val) (fun s => a.frame v s.val) HEq.rfl).trans
      (namedAffine P U ((D.model v).pullback q) (a.frame v))

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals
