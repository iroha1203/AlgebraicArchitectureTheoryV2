import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.FragmentsGlobalization.ExhaustionActual
import Formal.SHIGURE.Part4.FragmentsGlobalization.ExhaustionArrows
import Formal.SHIGURE.Part4.FragmentsGlobalization.ExhaustionComparison
import Formal.SHIGURE.Part4.FragmentsGlobalization.ExhaustionDefects
import Formal.SHIGURE.Part4.FragmentsGlobalization.ExhaustionLimit
import Formal.SHIGURE.Part4.FragmentsGlobalization.ExhaustionLocality
import Formal.SHIGURE.Part4.FragmentsGlobalization.ExhaustionPermissions
import Formal.SHIGURE.Part4.FragmentsGlobalization.ExhaustionPermissionsTest
import Formal.SHIGURE.Part4.FragmentsGlobalization.ExhaustionPermittedArrows
import Formal.SHIGURE.Part4.FragmentsGlobalization.ExhaustionProjections
import Formal.SHIGURE.Part4.FragmentsGlobalization.ExhaustionRelative
import Formal.SHIGURE.Part4.FragmentsGlobalization.ExhaustionRelativeTest
import Formal.SHIGURE.Part4.FragmentsGlobalization.ExhaustionRepairTest
import Formal.SHIGURE.Part4.FragmentsGlobalization.ExhaustionRepairs
import Formal.SHIGURE.Part4.FragmentsGlobalization.ExhaustionWords

/-! # Kernel audit for the inverse limit and repairs in Construction 13.4 -/

namespace SHIGURE.AxiomAudit.Part4ExhaustionLimit

/-- The Construction 13.4 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Exhaustion.restrictRepair,
  SHIGURE.Exhaustion.read_repair,
  SHIGURE.Exhaustion.exists_repair,
  SHIGURE.Exhaustion.repair,
  SHIGURE.Exhaustion.Arrows,
  SHIGURE.Exhaustion.later_app,
  SHIGURE.Exhaustion.restrictArrow,
  SHIGURE.Exhaustion.exists_arrow,
  SHIGURE.Exhaustion.collect,
  SHIGURE.Exhaustion.comparison,
  SHIGURE.Exhaustion.comparison_apply,
  SHIGURE.Exhaustion.defect,
  SHIGURE.Exhaustion.solved,
  SHIGURE.Exhaustion.closed_iff,
  SHIGURE.Exhaustion.collect_bijective,
  SHIGURE.Exhaustion.limitIso,
  SHIGURE.Exhaustion.limitIso_hom,
  SHIGURE.Exhaustion.path_stage,
  SHIGURE.Exhaustion.script_stage,
  SHIGURE.Exhaustion.Permitted,
  SHIGURE.Exhaustion.projectPermitted,
  SHIGURE.Exhaustion.permitted_bijective,
  SHIGURE.Exhaustion.solutions,
  SHIGURE.Exhaustion.Test.permitted,
  SHIGURE.Exhaustion.Test.forbidden,
  SHIGURE.Exhaustion.Test.recover_identity,
  SHIGURE.Exhaustion.PermittedArrows,
  SHIGURE.Exhaustion.keepArrows,
  SHIGURE.Exhaustion.permittedArrows,
  SHIGURE.Exhaustion.translations,
  SHIGURE.Exhaustion.evaluate,
  SHIGURE.Exhaustion.evaluate_step,
  SHIGURE.Exhaustion.comparison_evaluate,
  SHIGURE.Exhaustion.universal,
  SHIGURE.Exhaustion.relativeIso,
  SHIGURE.Exhaustion.relativeIso_evaluate,
  SHIGURE.Exhaustion.relative_universal,
  SHIGURE.Exhaustion.Test.first_projection,
  SHIGURE.Exhaustion.Test.identity_only,
  SHIGURE.Exhaustion.Test.repaired,
  SHIGURE.Exhaustion.Cover.covers,
  SHIGURE.Exhaustion.Repairs,
  SHIGURE.Exhaustion.plans,
  SHIGURE.Exhaustion.repair_inter,
  SHIGURE.Exhaustion.Cover.exists_along,
  SHIGURE.Exhaustion.Cover.exists_during
]

end SHIGURE.AxiomAudit.Part4ExhaustionLimit

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4ExhaustionLimit
