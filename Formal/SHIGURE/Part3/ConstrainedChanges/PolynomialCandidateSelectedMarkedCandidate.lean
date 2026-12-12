import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateSelectedAffineAdmission
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateSupportedChart
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateSelectedSheafRelations
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateExtractMarkedCandidate

/-! # Restriction of a marked candidate on its own cover

## Implementation notes

Evaluate the independent diagram and restrict it, then extract the
actual marked atlas in the retained frames. This keeps the original
chart indices without assuming the comparison we want to construct.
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


variable (C : MarkedAffineCandidate P T)
local notation "prescribed" => selectedPrescribed P U trees closed fs ft fq es us decl
local notation "sel" => selectedSheafDiagram P U trees closed fs ft fq es us C.evaluate.val
local notation "ok" => selectedSheafRelations P U trees closed fs ft fq es us C.evaluate.val
    C.evaluate.property
local notation "tests" => (fun r => selectedAffineTest P U trees closed fs ft fq es us
    C.evaluate.val (C.recordedTests r))

/-- Theorem 8.6, steps 3 and 5. Extract the restricted diagram of
Definition 8.5 with its original overlaps, fixed names and sections
on the given cover, before applying the extra tests. -/
def selectedMarkedCandidate : MarkedAffineCandidate Qctx T :=
  (sel).extractMarkedCandidate ok C.U tests

/-- Theorem 8.6. The actual re-extracted candidate has all prescribed
entries and inverse witnesses on the same charts by the support
conditions of Definition 8.5 and Construction 7.5. -/
def selectedMarkedRecords (w : C.Records decl) :
    (selectedMarkedCandidate P U trees closed fs ft fq es us C).Records prescribed :=
  (sel).extractMarkedRecords ok C.U tests prescribed (fun r =>
    ⟨selectedAffineTest_allowed P U trees closed fs ft fq es us C.evaluate.val
      (C.recordedTests r) decl (C.recordedTests_valid decl w r).1,
    (selectedAffineTest_extra_iff P U trees closed fs ft fq es us C.evaluate.val
      (C.recordedTests r)).mpr (C.recordedTests_valid decl w r).2⟩)

/-- Theorem 8.6. The supported raw array is exactly the data of
the extracted candidate, including all its state entries. -/
theorem selectedMarkedCandidate_data (r : C.U.I₀) :
    ((selectedMarkedCandidate P U trees closed fs ft fq es us C).D.core r).data =
      selectedRawData P U trees closed fs ft fq es us (C.D.core r).data :=
  ((sel).originalExplicitAtlas_data ok C.U tests r).trans
    ((selectedAffineTest_readout P U trees closed fs ft fq es us C.evaluate.val
      (C.recordedTests r)).trans (selectedChart_evaluation P U trees closed fs ft fq es us C r))

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals
