import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.FragmentsGlobalization.FragmentCofinal
import Formal.SHIGURE.Part4.FragmentsGlobalization.FragmentDetection
import Formal.SHIGURE.Part4.FragmentsGlobalization.FragmentFinite
import Formal.SHIGURE.Part4.FragmentsGlobalization.FragmentFiniteTest
import Formal.SHIGURE.Part4.FragmentsGlobalization.FragmentFixed
import Formal.SHIGURE.Part4.FragmentsGlobalization.FragmentPreserve
import Formal.SHIGURE.Part4.FragmentsGlobalization.FragmentPreserveTest
import Formal.SHIGURE.Part4.FragmentsGlobalization.FragmentRules
import Formal.SHIGURE.Part4.FragmentsGlobalization.FragmentRulesNegative
import Formal.SHIGURE.Part4.FragmentsGlobalization.FragmentRulesTest
import Formal.SHIGURE.Part4.FragmentsGlobalization.FragmentTower
import Formal.SHIGURE.Part4.FragmentsGlobalization.FragmentTowerFixed
import Formal.SHIGURE.Part4.FragmentsGlobalization.FragmentTowerLimit
import Formal.SHIGURE.Part4.FragmentsGlobalization.FragmentVisible

/-! # Kernel audit for fixed conditions and cofinal stages of Theorem 13.2 -/

namespace SHIGURE.AxiomAudit.Part4FragmentFixed

/-- The Theorem 13.2 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Fragments.sequence,
  SHIGURE.Fragments.Rules.accepts_iff,
  SHIGURE.Fragments.Rules.allows_iff,
  SHIGURE.Fragments.finiteOrder,
  SHIGURE.Fragments.finite_filtered,
  SHIGURE.Fragments.finiteLimit,
  SHIGURE.Fragments.finiteComparison,
  SHIGURE.Fragments.finite_visible,
  SHIGURE.Fragments.Test.finite_closure,
  SHIGURE.Fragments.Test.countable,
  SHIGURE.Fragments.Test.singletons,
  SHIGURE.Fragments.recover_fixed,
  SHIGURE.Fragments.recover_allowed,
  SHIGURE.Fragments.read_leg,
  SHIGURE.Fragments.comparison_fixed,
  SHIGURE.Fragments.comparison_allowed,
  SHIGURE.Fragments.Test.compare_tests,
  SHIGURE.Fragments.Rules,
  SHIGURE.Fragments.Rules.visible,
  SHIGURE.Fragments.Rules.accepts,
  SHIGURE.Fragments.Rules.allows,
  SHIGURE.Fragments.Rules.restrict,
  SHIGURE.Fragments.Rules.restrict_map,
  SHIGURE.Fragments.Test.without_law_le_whole,
  SHIGURE.Fragments.Test.fails,
  SHIGURE.Fragments.Test.constantsModel,
  SHIGURE.Fragments.Test.joint,
  SHIGURE.Fragments.Test.seen,
  SHIGURE.Fragments.Test.unseen,
  SHIGURE.Fragments.Test.passes,
  SHIGURE.Fragments.stages,
  SHIGURE.Fragments.stageOrder,
  SHIGURE.Fragments.tower,
  SHIGURE.Fragments.tower_visible,
  SHIGURE.Fragments.checked,
  SHIGURE.Fragments.finite_maps,
  SHIGURE.Fragments.tower_maps,
  SHIGURE.Fragments.selected,
  SHIGURE.Fragments.tower_diagram,
  SHIGURE.Fragments.towerLimit,
  SHIGURE.Fragments.reindex,
  SHIGURE.Fragments.reindex_at,
  SHIGURE.Fragments.Filtered.exists_piece_of_finite,
  SHIGURE.Fragments.Rules.visible_of_finite_support
]

end SHIGURE.AxiomAudit.Part4FragmentFixed

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4FragmentFixed
