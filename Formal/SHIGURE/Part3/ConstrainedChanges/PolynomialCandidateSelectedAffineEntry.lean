import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateSupportedData
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateRetainedCoefficient
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalAffineCoefficient
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateSelectedAffineTest

/-! # The retained entries in a selected affine test

## Implementation notes

Apply the coefficient identities to the natural structures in the
actual affine frames. The state and parameter maps are unchanged.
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

local notation "selTest" => selectedAffineTest P U trees closed fs ft fq es us D a
local notation "raw" => OriginalAffineTest.readout D a
local notation "newRaw" => OriginalAffineTest.readout (Ds) selTest
local notation "indices" => selectedCoordinateEquiv P U trees closed

/-- Theorem 8.6, step 5. The context readout has every retained
scalar of Definition 8.5 in the same frame, including coefficients
of nonlinear primitives, rectangular state matrices and columns. -/
theorem selectedAffineTest_entry (c : retainedDiagramCoordinates P U) :
    (newRaw).coordinates (indices c) = (raw).coordinates c.val := by
  rcases c with ⟨(⟨v, (⟨f, j, ν⟩ | ⟨w, j, ν⟩)⟩ | (⟨e, s, i, j⟩ | ⟨p, j⟩)), h⟩
  · have eq := retainedTotalEntry P U v _ _
      (selectedAffineTest_structure P U trees closed fs ft fq es us D a v) f h j ν
    have left := affineTest_total (Qctx) (Ds) selTest v ⟨f, h⟩ j
      ((supportedMonomialEquiv (totalRestrictionInputEquiv (Selected.names (U v)) (P.rank v) ⟨f, h⟩)
        ((P.degree v).total f)).symm ν)
    have right := affineTest_total P D a v f j ν
    have result := left.trans (eq.trans right.symm)
    exact result
  · have eq := retainedQuantityEntry P U v _ _
      (selectedAffineTest_structure P U trees closed fs ft fq es us D a v) w h j ν
    have left := affineTest_quantity (Qctx) (Ds) selTest v ⟨w, h⟩ j
      ((supportedMonomialEquiv (quantityRestrictionInputEquiv (Selected.names (U v)) (P.rank v) ⟨w, h⟩)
        ((P.degree v).quantity w)).symm ν)
    have right := affineTest_quantity P D a v w j ν
    have result := left.trans (eq.trans right.symm)
    exact result
  · rfl
  · rfl

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals
