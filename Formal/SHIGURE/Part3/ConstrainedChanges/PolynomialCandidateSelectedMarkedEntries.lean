import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateSelectedMarkedCandidate

/-! # The actual entries after re-extracting the selected candidate

## Implementation notes

Take the support restriction on the same cover. Compare the newly
constructed inverse witness by uniqueness on each original chart.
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

local notation "sm" => selectedMarkedCandidate P U trees closed fs ft fq es us C

/-- Theorem 8.6, step 5. Every actual retained entry is read from
the original coordinate before imposing the tests of Definition 8.5. -/
theorem selectedMarkedCandidate_entry (r : C.U.I₀) (c : retainedDiagramCoordinates P U) :
    (((sm).D.core r).data.coordinates (indices c)) = (C.D.core r).data.coordinates c.val := by
  rw [selectedMarkedCandidate_data]
  exact selectedRawData_entry P U trees closed fs ft fq es us (C.D.core r).data c

/-- Theorem 8.6, steps 3 and 5. The recorded inverse entries of the
restricted candidate of Definition 8.5 are the original entries. This
holds even for independent choices of the two inverse witnesses. -/
theorem selectedMarkedCandidate_inverse (w : C.Records decl) (z : (sm).Records prescribed)
    (r : C.U.I₀) (i : P.UnitName) :
    letI : Algebra k (C.U.X r) := (extraTestScalarMap (T := T) (C.U.f r)).toAlgebra
    letI : Algebra k ((sm).U.X r) := (extraTestScalarMap (T := T) ((sm).U.f r)).toAlgebra
    (z r).val.inverse i = (w r).val.inverse i := by
  letI : Algebra k (C.U.X r) := (extraTestScalarMap (T := T) (C.U.f r)).toAlgebra
  exact selectedRawData_inverse P U trees closed fs ft fq es us (C.D.core r).data
    ((sm).D.core r).data (selectedMarkedCandidate_entry P U trees closed fs ft fq es us C r)
    (w r).val (z r).val i

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals
