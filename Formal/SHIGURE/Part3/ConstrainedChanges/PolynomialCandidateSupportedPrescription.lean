import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateSupportedExtras
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateCoefficientTestEquiv

/-! # The original prescribed values on a supported context

## Implementation notes

Read each retained label by the same coordinate equivalence as
the raw arrays. Pullback of prescribed sections acts only on values.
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
    {T V : Over (Spec (.of k))} (decl : OriginalExtraCoordinates P T)

local notation "Qctx" => supportedDiagramSpec P U trees closed fs ft fq es us
local notation "indices" => selectedCoordinateEquiv P U trees closed

/-- Theorem 8.6 restricts the prescribed coordinates of Definition
8.5 to the declarations kept by Construction 7.5. Every retained
label uses its original global section. -/
def selectedPrescribed : OriginalExtraCoordinates Qctx T where
  labels := {j | ((indices).symm j).val ∈ decl.labels}
  value j := decl.value ⟨((indices).symm j.val).val, j.property⟩

/-- Selecting the supported declarations in Theorem 8.6 and
changing coefficients commute on labels and global sections. -/
theorem selectedPrescribed_pullback (f : V ⟶ T) :
    (selectedPrescribed P U trees closed fs ft fq es us decl).pullback f =
      selectedPrescribed P U trees closed fs ft fq es us (decl.pullback f) := rfl

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals
