import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateSelectedSheafDiagram
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateNativeColumnsExt

/-! # Retained test columns in Theorem 8.6

## Implementation notes

The context embeds its labelled columns into the original columns
by forgetting only declaration witnesses. Track all state components
on the original sheaf module rather than selecting coordinates.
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

open RealizationFamilies PolynomialCandidateNativePins
local notation "Ds" => selectedSheafDiagram P U trees closed fs ft fq es us D
variable (M : T.left.Modules)

/-- Column map for Construction 7.5. A supported diagram restriction keeps the module map and
restores its ambient sort label for comparison along edges. -/
def retainedColumn (v : P.shape.Vertex) :
    Points M ((Ds).originalVertex v) → Points M (D.originalVertex v)
  | ⟨s, f⟩ => ⟨s.val, f⟩

/-- Injectivity lemma for Theorem 8.6. Subtype extensionality recovers the selected sort from the
ambient label, allowing equality of the column maps to be reflected. -/
theorem retainedColumn_injective (v : P.shape.Vertex) :
    Function.Injective (retainedColumn P U trees closed fs ft fq es us D M v) := by
  rintro ⟨s, x⟩ ⟨t, y⟩ same
  obtain ⟨st, xy⟩ := Sigma.mk.inj same
  obtain rfl : s = t := Subtype.ext st
  exact Sigma.ext rfl xy

/-- Generator calculation for Definition 8.5. The edge interpretation and its sheaf state map give
the two components needed to test a square on labelled columns. -/
theorem originalEdge_column {R : PolynomialDiagramSpec k}
    (A : IndependentMarkedDiagram R T) (e : R.shape.Edge)
    (s : (R.signature e.1).SortType) (p : M ⟶ (A.model e.1).str.carrier s) :
    PolynomialCandidateNativePins.map M (A.originalEdges.map e.2.2) ⟨s, p⟩ =
      ⟨(R.interpretation e).onSort s, p ≫ (A.edge e).onSort s⟩ := by
  exact map_representative M (T := polynomialCandidateVertexTheory R e.1)
    (U := polynomialCandidateVertexTheory R e.2.1) (LocallyFreePolynomialModels.ofBounded (A.model e.1))
    (LocallyFreePolynomialModels.ofBounded (A.model e.2.1)) (R.interpretation e)
    (A.originalEdges.map e.2.2).fiber s p

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals
