import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateSelectedAffineEntry
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateSupportedPrescription
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateMarkedAtlasCriterion

/-! # Restriction of the independent allowed atlas in Theorem 8.6

## Implementation notes

Use one and the same affine cover, including its test maps. Retained
prescriptions descend by projection, whereas the support hypotheses
make the extra polynomial conditions equivalent in both directions.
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

/-- Theorem 8.6, step 5. On the independent chart the full readout
equals the supported coefficient array, even before imposing the
additional tests of Definition 8.5. -/
theorem selectedAffineTest_readout : newRaw = readSelected raw :=
  selectedRawData_eq_of_entries P U trees closed fs ft fq es us raw newRaw
    (selectedAffineTest_entry P U trees closed fs ft fq es us D a)

/-- Theorem 8.6, step 5. The original test of Definition 8.5
supplies all prescribed entries that survive Construction 7.5. -/
theorem selectedAffineTest_allowed (h : OriginalAffineTest.Allowed D a decl) :
    OriginalAffineTest.Allowed (Ds) selTest smaller := by
  intro j hj
  rw [selectedAffineTest_readout, selectedRawData_coordinates]
  exact h ((indices).symm j).val hj

/-- Theorem 8.6, step 5. The affine equations and units of Definition
8.5 can be tested before or after selecting a supported context. -/
theorem selectedAffineTest_extra_iff :
    OriginalAffineTest.ExtraConditions (Ds) selTest ↔ OriginalAffineTest.ExtraConditions D a := by
  letI : Algebra k R := (extraTestScalarMap (T := T) q).toAlgebra
  change (newRaw).OriginalExtraConditions ↔ (raw).OriginalExtraConditions
  rw [selectedAffineTest_readout]
  exact selectedRawData_extra_iff P U trees closed fs ft fq es us raw

/-- Theorem 8.6, step 5. Restrict the independent admissible locus of
Definition 8.5 on its given cover, with no candidate as input. -/
theorem selectedSheafDiagram_admits (h : D.admitsMarkedAtlas decl) :
    (Ds).admitsMarkedAtlas smaller := by
  obtain ⟨cover, tests, valid⟩ := h
  exact ⟨cover, fun r => selectedAffineTest P U trees closed fs ft fq es us D (tests r),
    fun r => ⟨selectedAffineTest_allowed P U trees closed fs ft fq es us D (tests r) decl (valid r).1,
      (selectedAffineTest_extra_iff P U trees closed fs ft fq es us D (tests r)).mpr (valid r).2⟩⟩

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals
