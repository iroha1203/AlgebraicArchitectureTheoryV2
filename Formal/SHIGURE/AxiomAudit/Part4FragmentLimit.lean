import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.FragmentsGlobalization.FragmentAssemble
import Formal.SHIGURE.Part4.FragmentsGlobalization.FragmentCarrier
import Formal.SHIGURE.Part4.FragmentsGlobalization.FragmentCollapseTest
import Formal.SHIGURE.Part4.FragmentsGlobalization.FragmentLegs
import Formal.SHIGURE.Part4.FragmentsGlobalization.FragmentLimit
import Formal.SHIGURE.Part4.FragmentsGlobalization.FragmentMatch
import Formal.SHIGURE.Part4.FragmentsGlobalization.FragmentStageTest
import Formal.SHIGURE.Part4.FragmentsGlobalization.FragmentStages
import Formal.SHIGURE.Part4.FragmentsGlobalization.FragmentUnique

/-! # Kernel audit for the model category limit of Theorem 13.2 -/

namespace SHIGURE.AxiomAudit.Part4FragmentLimit

/-- The Theorem 13.2 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Fragments.family,
  SHIGURE.Fragments.assemble,
  SHIGURE.Fragments.assemble_project,
  SHIGURE.Fragments.restriction_write,
  SHIGURE.Fragments.restriction_carrier,
  SHIGURE.Fragments.restriction_evaluation,
  SHIGURE.Fragments.restriction_write_map,
  SHIGURE.Fragments.Test.close,
  SHIGURE.Fragments.Test.survives,
  SHIGURE.Fragments.leg,
  SHIGURE.Fragments.later,
  SHIGURE.Fragments.component_eq,
  SHIGURE.Fragments.recover,
  SHIGURE.Fragments.recover_at,
  SHIGURE.Fragments.limit,
  SHIGURE.Fragments.comparison,
  SHIGURE.Fragments.comparison_at,
  SHIGURE.Fragments.matched,
  SHIGURE.Fragments.matched_at,
  SHIGURE.Fragments.matchedLimit,
  SHIGURE.Fragments.matched_hom,
  SHIGURE.Fragments.Test.family,
  SHIGURE.Fragments.Test.familyOrder,
  SHIGURE.Fragments.Test.directed,
  SHIGURE.Fragments.Test.separate,
  SHIGURE.Fragments.Filtered,
  SHIGURE.Fragments.diagram,
  SHIGURE.Fragments.restriction,
  SHIGURE.Fragments.cone,
  SHIGURE.Fragments.projected_ext,
  SHIGURE.Fragments.unique
]

end SHIGURE.AxiomAudit.Part4FragmentLimit

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4FragmentLimit
