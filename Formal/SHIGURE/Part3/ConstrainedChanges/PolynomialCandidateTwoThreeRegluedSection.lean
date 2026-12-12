import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateRegluedDiagramMarks
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateTwoThreeOriginalEvaluation

/-! # Recovery of the marked integral model across D(2) and D(3)

## Implementation notes

These tests concern the diagram and the marks before any extra locus
is imposed. The original integral section is a free frame. We test its
nonvanishing on the same rank-one module using the original unit point.
-/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.MarkedAtlasExample

open AlgebraicGeometry CategoryTheory PolynomialRealizations
open ActualModelExamples SheafPolynomialQuadraticExamples
open AtlasExample (charts)

/-- Evaluate the two actual charts with the fixed names and common frame. -/
private abbrev recovered :=
  originalOrdinaryUnitDiagram.regluedDiagram ordinaryUnit_relations charts ordinaryUnitCharts

/-- The original global state column is recovered through the counit
used for the ordinary action of the nonlinear model. -/
theorem integral_parameter_recovers :
    recovered.parameter () ≫
      (originalOrdinaryUnitDiagram.actualHomAtlas_modelIso (affineAtlasCover charts) ()).hom.onSort SortName.state =
      (FixedOverlapExample.baseFrame .state).hom :=
  originalOrdinaryUnitDiagram.regluedDiagram_parameter ordinaryUnit_relations charts ordinaryUnitCharts ()

/-- The reconstructed parameter cannot be replaced by zero. -/
theorem integral_parameter_ne_zero : recovered.parameter () ≠ 0 := by
  intro h
  have p := integral_parameter_recovers
  rw [h, Limits.zero_comp] at p
  have eq := (congrArg (fun f => (FixedOverlapExample.baseFrame .state).inv ≫ f) p).trans
    (FixedOverlapExample.baseFrame .state).inv_hom_id
  rw [Limits.comp_zero] at eq
  let F := Scheme.Modules.pullback (𝟙 base)
  let x : ModulePoint line (𝟙 base) := SheafPolynomialBasicExamples.unitPoint
  have e := congrArg (fun f : line ⟶ line => x ≫ F.map f) eq
  change x ≫ F.map (0 : line ⟶ line) = x ≫ F.map (𝟙 line) at e
  rw [F.map_zero, F.map_id, Limits.comp_zero, Category.comp_id] at e
  exact SheafPolynomialBasicExamples.unitPoint_ne_zero e.symm

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.MarkedAtlasExample
