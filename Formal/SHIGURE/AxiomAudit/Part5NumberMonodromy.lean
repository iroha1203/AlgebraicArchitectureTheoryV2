import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part5.Numbering.NumberComponent
import Formal.SHIGURE.Part5.Numbering.NumberDeck
import Formal.SHIGURE.Part5.Numbering.NumberFixed
import Formal.SHIGURE.Part5.Numbering.NumberMonoTest
import Formal.SHIGURE.Part5.Numbering.NumberMonodromy
import Formal.SHIGURE.Part5.Numbering.NumberSection
import Formal.SHIGURE.Part5.Numbering.NumberStabilizer

/-! # 命題D.9 の大域切断と固定点の対応の公理監査 -/

namespace SHIGURE.AxiomAudit.Part5NumberMonodromy

/-- 監査名前空間内で検査する命題。 -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Diagnostic.Numbering.component,
  SHIGURE.Diagnostic.Numbering.range_component,
  SHIGURE.Diagnostic.Numbering.closed_component,
  SHIGURE.Diagnostic.Numbering.connected_component,
  SHIGURE.Diagnostic.Numbering.componentMap,
  SHIGURE.Diagnostic.Numbering.surjective_component,
  SHIGURE.Diagnostic.Numbering.includePoint,
  SHIGURE.Diagnostic.Numbering.includePoint_injective,
  SHIGURE.Diagnostic.Numbering.mem_range_includePoint,
  SHIGURE.Diagnostic.Numbering.start,
  SHIGURE.Diagnostic.Numbering.includePoint_start,
  SHIGURE.Diagnostic.Numbering.deck,
  SHIGURE.Diagnostic.Numbering.deck_ι,
  SHIGURE.Diagnostic.Numbering.deck_comp,
  SHIGURE.Diagnostic.Numbering.deck_one,
  SHIGURE.Diagnostic.Numbering.deck_mul,
  SHIGURE.Diagnostic.Numbering.deck_isIso,
  SHIGURE.Diagnostic.Numbering.includePoint_deck,
  SHIGURE.Diagnostic.Numbering.mem_stabilizer_iff_act,
  SHIGURE.Diagnostic.Numbering.deck_bijective,
  SHIGURE.Diagnostic.Numbering.deck_partition,
  SHIGURE.Diagnostic.Numbering.branch,
  SHIGURE.Diagnostic.Numbering.branch_comp,
  SHIGURE.Diagnostic.Numbering.branch_value,
  SHIGURE.Diagnostic.Numbering.branch_eq,
  SHIGURE.Diagnostic.Numbering.fixed_of_section,
  SHIGURE.Diagnostic.Numbering.section_iff_fixed,
  SHIGURE.Diagnostic.Numbering.fixed_test,
  SHIGURE.Diagnostic.Numbering.based,
  SHIGURE.Diagnostic.Numbering.entries_based,
  SHIGURE.Diagnostic.Numbering.group,
  SHIGURE.Diagnostic.Numbering.monodromy,
  SHIGURE.Diagnostic.Numbering.monodromy_apply,
  SHIGURE.Diagnostic.Numbering.monodromy_injective,
  SHIGURE.Diagnostic.Numbering.mem_range_evaluate,
  SHIGURE.Diagnostic.Numbering.sectionsEquiv,
  SHIGURE.Diagnostic.Numbering.sectionsEquiv_apply,
  SHIGURE.Diagnostic.Numbering.nonempty_section_iff,
  SHIGURE.Diagnostic.Numbering.exists_section,
  SHIGURE.Diagnostic.Numbering.stabilizer,
  SHIGURE.Diagnostic.Numbering.mem_stabilizer_iff_preimage,
  SHIGURE.Diagnostic.Numbering.mem_stabilizer_iff
]

end SHIGURE.AxiomAudit.Part5NumberMonodromy

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part5NumberMonodromy
