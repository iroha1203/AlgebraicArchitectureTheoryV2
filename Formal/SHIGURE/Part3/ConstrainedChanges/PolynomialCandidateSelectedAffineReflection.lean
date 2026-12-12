import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateSelectedAffineAdmission

/-! # Reflection for tests retaining every prescribed label

## Implementation notes

The selected chart already controls units and equations in both
directions. Recover the remaining scalar conditions using the inverse
on the retained label subtype, without assuming the other labels survive.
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

variable (decl : OriginalExtraCoordinates P T)
local notation "smaller" => selectedPrescribed P U trees closed fs ft fq es us decl
local notation "readSelected" => selectedRawData P U trees closed fs ft fq es us

/-- Theorem 8.6, step 5. If Construction 7.5 retains the prescribed
labels of Definition 8.5, the very same affine test passes in the
selected context exactly when it passed originally. -/
theorem selectedAffineTest_valid_iff (kept : decl.labels ⊆ retainedDiagramCoordinates P U) :
    (Ds).HasOriginalExtrasOn smaller selTest ↔ D.HasOriginalExtrasOn decl a := by
  have extra := selectedAffineTest_extra_iff P U trees closed fs ft fq es us D a
  refine ⟨fun valid => ⟨?_, extra.mp valid.2⟩,
    fun h => ⟨selectedAffineTest_allowed P U trees closed fs ft fq es us D a decl h.1,
      extra.mpr h.2⟩⟩
  intro i hi
  have retained (c : retainedDiagramCoordinates P U) (hc : c.val ∈ decl.labels) :
      (raw).coordinates c.val = (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv
        (q.appTop.hom (decl.value ⟨c.val, hc⟩)) := by
    obtain ⟨j, rfl⟩ := (indices).symm.surjective c
    have h := valid.1 j hc
    rw [selectedAffineTest_readout, selectedRawData_coordinates] at h
    exact h
  exact retained ⟨i, kept hi⟩ hi

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals
