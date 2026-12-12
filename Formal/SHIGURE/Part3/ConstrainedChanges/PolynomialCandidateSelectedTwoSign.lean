import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateAllNamesSupport
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateSelectedAffineReflection
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateTwoSignObstruction

/-! # The two integral prescriptions after selecting the full context

## Implementation notes

This boundary case of Theorem 8.6 retains all coefficients including
the nonlinear operations. Use the actual pair of opens and vary only
the prescribed section, keeping the selected frames fixed.
-/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory MvPolynomial PolynomialRealizations DeclarationContext
  SemanticChanges SemanticChanges.SetTheory SemanticChanges.CompletionCandidates

open AlgebraicGeometry PolynomialCandidateIndependent IndependentMarkedDiagram

open MarkedAtlasExample
open PolynomialCandidateIndependent.AtlasExample (charts)

local notation "P0" => twoSignSpec
local notation "U0" => (fun v => full (diagramPresentation twoSignSpec v))
local notation "t0" => defaultDiagramPathTrees twoSignSpec
local notation "keep" => (fun _ _ => True.intro)
local notation "supp" => (fun _ {_} _ => allNames_retained twoSignSpec _)

/-- Theorem 8.6. Use the full context of Construction 7.5 on the
two original tests of the integral diagram. The labels and actual
values of Definition 8.5 are read on the selected sheaf diagram. -/
theorem selectedTwoSign_iff (negative : Bool) (r : charts.I₀) :
    (selectedSheafDiagram P0 U0 t0 (allNames_closed P0 t0) keep keep keep supp supp
      twoSignDiagram).HasOriginalExtrasOn
        (selectedPrescribed P0 U0 t0 (allNames_closed P0 t0) keep keep keep supp supp
          (twoSignDeclaration negative))
        (selectedAffineTest P0 U0 t0 (allNames_closed P0 t0) keep keep keep supp supp
          twoSignDiagram (twoSignCharts r)) ↔
      twoSignDiagram.HasOriginalExtrasOn (twoSignDeclaration negative) (twoSignCharts r) :=
  selectedAffineTest_valid_iff P0 U0 t0 (allNames_closed P0 t0) keep keep keep supp supp
    twoSignDiagram (twoSignCharts r) (twoSignDeclaration negative) (fun {_} _ => allNames_retained P0 _)

/-- Theorem 8.6. On D(2) and D(3) the selected tests still read the
ordinary state column and the unit polynomial has value one. -/
theorem selectedTwoSign_positive (r : charts.I₀) :
    (selectedSheafDiagram P0 U0 t0 (allNames_closed P0 t0) keep keep keep supp supp
      twoSignDiagram).HasOriginalExtrasOn
        (selectedPrescribed P0 U0 t0 (allNames_closed P0 t0) keep keep keep supp supp
          (twoSignDeclaration false))
        (selectedAffineTest P0 U0 t0 (allNames_closed P0 t0) keep keep keep supp supp
          twoSignDiagram (twoSignCharts r)) :=
  (selectedTwoSign_iff false r).mpr (twoSignValid r)

/-- Theorem 8.6. With the opposite prescription these very same
selected tests cannot all pass, since this would produce an atlas
of the original object at the forbidden value. -/
theorem selectedTwoSign_negative :
    ¬ ∀ r : charts.I₀,
      (selectedSheafDiagram P0 U0 t0 (allNames_closed P0 t0) keep keep keep supp supp
        twoSignDiagram).HasOriginalExtrasOn
          (selectedPrescribed P0 U0 t0 (allNames_closed P0 t0) keep keep keep supp supp
            (twoSignDeclaration true))
          (selectedAffineTest P0 U0 t0 (allNames_closed P0 t0) keep keep keep supp supp
            twoSignDiagram (twoSignCharts r)) :=
  fun h => twoSign_rejects ⟨charts, twoSignCharts, fun r => (selectedTwoSign_iff true r).mp (h r)⟩

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals
