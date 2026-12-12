import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateSupportedPrescription
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalRecordedTests

/-! # Restricting the recorded chart of a marked diagram

## Implementation notes

Apply the supported readout to the chart before and after
evaluation. Both arrays come from the original recorded object.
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

local notation "prescribed" => selectedPrescribed P U trees closed fs ft fq es us decl
variable (C : MarkedAffineCandidate P T) (r : C.U.I₀)
local notation "raw" => selectedRawData P U trees closed fs ft fq es us

/-- The selected array of Theorem 8.6 keeps every prescribed
section whose coordinate occurs in the context of Construction 7.5. -/
theorem selectedChart_prescribed (w : C.Records decl)
    (j : (Qctx).Coordinate) (h : j ∈ (prescribed).labels) :
    (raw (C.D.core r).data).coordinates j =
      (Scheme.ΓSpecIso (C.U.X r)).commRingCatIsoToRingEquiv
        ((C.U.f r).appTop.hom ((prescribed).value ⟨j,h⟩)) := by
  rw [selectedRawData_coordinates]
  exact (w r).property ((indices).symm j).val h

/-- The restriction of Construction 7.5 on Theorem 8.6's original
arrays agrees with the restriction of the independent affine readout
obtained by evaluation on those same charts. -/
theorem selectedChart_evaluation :
    raw (OriginalAffineTest.readout C.evaluate.val (C.recordedTests r)) =
      raw (C.D.core r).data :=
  congrArg (selectedRawData P U trees closed fs ft fq es us) (C.recordedTests_data r)

/-- The inverse record of Definition 8.5 still witnesses all
restricted unit equations and equalities in Theorem 8.6. -/
def selectedChart_witness (w : C.Records decl) :
    letI : Algebra k (C.U.X r) := (extraTestScalarMap (T := T) (C.U.f r)).toAlgebra
    (raw (C.D.core r).data).OriginalExtraWitness := by
  letI : Algebra k (C.U.X r) := (extraTestScalarMap (T := T) (C.U.f r)).toAlgebra
  exact selectedRawData_witness P U trees closed fs ft fq es us (C.D.core r).data (w r).val

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals
