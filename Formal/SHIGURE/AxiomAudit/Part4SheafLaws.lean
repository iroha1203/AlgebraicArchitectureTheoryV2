import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.DoubleDescent.SheafLawsCopying
import Formal.SHIGURE.Part4.DoubleDescent.SheafLawsData
import Formal.SHIGURE.Part4.DoubleDescent.SheafLawsExample
import Formal.SHIGURE.Part4.DoubleDescent.SheafLawsFormula
import Formal.SHIGURE.Part4.DoubleDescent.SheafLawsModels
import Formal.SHIGURE.Part4.DoubleDescent.SheafLawsRecovery

/-! # Kernel audit for Law and copying descent in Theorem 10.3 -/

namespace SHIGURE.AxiomAudit.Part4SheafLaws

/-- The Theorem 10.3 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.SheafLaws.copying_of_iso,
  SHIGURE.SheafLaws.copied_of_iso,
  SHIGURE.SheafLaws.glue_copying_iff,
  SHIGURE.SheafLaws.copying_iff,
  SHIGURE.SheafLaws.copyingComparison,
  SHIGURE.SheafLaws.copyingIsEquivalence,
  SHIGURE.SheafLaws.copyingProject,
  SHIGURE.SheafLaws.copyingComparison_project,
  SHIGURE.SheafLaws.copyingComparison_map,
  SHIGURE.SheafLaws.lawful,
  SHIGURE.SheafLaws.onCharts,
  SHIGURE.SheafLaws.copied,
  SHIGURE.SheafLaws.Example.witnessLaw,
  SHIGURE.SheafLaws.Example.problem,
  SHIGURE.SheafLaws.Example.yes,
  SHIGURE.SheafLaws.Example.no,
  SHIGURE.SheafLaws.Example.contrast,
  SHIGURE.SheafLaws.Example.charts_contrast,
  SHIGURE.SheafLaws.Example.copying_yes,
  SHIGURE.SheafLaws.Example.copying_contrast,
  SHIGURE.SheafLaws.Example.model,
  SHIGURE.SheafLaws.Example.recovered_contrast,
  SHIGURE.SheafLaws.Example.onModel,
  SHIGURE.SheafLaws.Example.onModel_not_isIso,
  SHIGURE.SheafLaws.formula_iso,
  SHIGURE.SheafLaws.inChart,
  SHIGURE.SheafLaws.formula_chart,
  SHIGURE.SheafLaws.formula_iff,
  SHIGURE.SheafLaws.lawful_iff,
  SHIGURE.SheafLaws.glue_lawful_iff,
  SHIGURE.SheafLaws.onCharts_of_iso,
  SHIGURE.SheafLaws.modelComparison,
  SHIGURE.SheafLaws.modelIsEquivalence,
  SHIGURE.SheafLaws.modelComparison_map,
  SHIGURE.SheafLaws.recover,
  SHIGURE.SheafLaws.recoverIso,
  SHIGURE.SheafLaws.recoverCopy,
  SHIGURE.SheafLaws.recoverCopyIso,
  SHIGURE.SheafLaws.recoverCopyIso_app,
  SHIGURE.SheafLaws.recoverMap,
  SHIGURE.SheafLaws.recoverMap_app
]

end SHIGURE.AxiomAudit.Part4SheafLaws

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4SheafLaws
