import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part5.Numbering.NumberAbove
import Formal.SHIGURE.Part5.Numbering.NumberChart
import Formal.SHIGURE.Part5.Numbering.NumberConstant
import Formal.SHIGURE.Part5.Numbering.NumberLabel
import Formal.SHIGURE.Part5.Numbering.NumberLocal
import Formal.SHIGURE.Part5.Numbering.NumberLocally
import Formal.SHIGURE.Part5.Numbering.NumberRead
import Formal.SHIGURE.Part5.Numbering.NumberRootLocal
import Formal.SHIGURE.Part5.Numbering.NumberTransition
import Formal.SHIGURE.Part5.Numbering.NumberTrivial

/-! # 命題D.9 の置換加群局所系の公理監査 -/

namespace SHIGURE.AxiomAudit.Part5NumberLocal

/-- 監査名前空間内で検査する命題。 -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Diagnostic.Numbering.aboveSection,
  SHIGURE.Diagnostic.Numbering.aboveSection_fst,
  SHIGURE.Diagnostic.Numbering.aboveSection_snd,
  SHIGURE.Diagnostic.Numbering.aboveSection_isPullback,
  SHIGURE.Diagnostic.Numbering.mem_range_aboveSection,
  SHIGURE.Diagnostic.Numbering.open_aboveSection,
  SHIGURE.Diagnostic.Numbering.aboveSection_naturality,
  SHIGURE.Diagnostic.Numbering.deckAbove,
  SHIGURE.Diagnostic.Numbering.deckAbove_fst,
  SHIGURE.Diagnostic.Numbering.deckAbove_snd,
  SHIGURE.Diagnostic.Numbering.chart,
  SHIGURE.Diagnostic.Numbering.chart_fst,
  SHIGURE.Diagnostic.Numbering.chart_snd,
  SHIGURE.Diagnostic.Numbering.deckAbove_chart,
  SHIGURE.SmallEtale.locallyConstantModulePresheafOf,
  SHIGURE.SmallEtale.locallyConstantModulePresheafOf_isSheaf,
  SHIGURE.SmallEtale.locallyConstantModuleSheafOf,
  SHIGURE.SmallEtale.locallyConstantModuleSheafOf_obj,
  SHIGURE.SmallEtale.locallyConstantModuleSheafOf_map_apply,
  SHIGURE.SmallEtale.constToLocallyConstantModuleOf,
  SHIGURE.SmallEtale.constToLocallyConstantModuleOf_mem,
  SHIGURE.SmallEtale.constantModuleSheafIsoOf,
  SHIGURE.SmallEtale.constantModuleSheafIsoOf_fac,
  SHIGURE.SmallEtale.constantModuleSheafIsoOf_apply,
  SHIGURE.Diagnostic.Numbering.label,
  SHIGURE.Diagnostic.Numbering.label_comp,
  SHIGURE.Diagnostic.Numbering.sheet,
  SHIGURE.Diagnostic.Numbering.sheet_fst,
  SHIGURE.Diagnostic.Numbering.sheet_snd,
  SHIGURE.Diagnostic.Numbering.open_sheet,
  SHIGURE.Diagnostic.Numbering.sheet_partition,
  SHIGURE.Diagnostic.Numbering.deck_label,
  SHIGURE.Diagnostic.Numbering.splitIso,
  SHIGURE.Diagnostic.Numbering.splitIso_apply,
  SHIGURE.Diagnostic.Numbering.splitConstantIso,
  SHIGURE.Diagnostic.Numbering.readEquiv,
  SHIGURE.Diagnostic.Numbering.readEquiv_apply,
  SHIGURE.Diagnostic.Numbering.readAdj,
  SHIGURE.Diagnostic.Numbering.homEquiv_rootLocalIso,
  SHIGURE.Diagnostic.Numbering.readAdj_apply,
  SHIGURE.Diagnostic.Numbering.nilpotent_identity,
  SHIGURE.Diagnostic.Numbering.restrictIso,
  SHIGURE.Diagnostic.Numbering.restrictIso_hom,
  SHIGURE.Diagnostic.Numbering.rootLocalIso,
  SHIGURE.Diagnostic.Numbering.etaleLocalIso,
  SHIGURE.Diagnostic.Numbering.permute,
  SHIGURE.Diagnostic.Numbering.permute_apply,
  SHIGURE.Diagnostic.Numbering.permute_one,
  SHIGURE.Diagnostic.Numbering.permute_mul,
  SHIGURE.Diagnostic.Numbering.reading,
  SHIGURE.Diagnostic.Numbering.reading_transition,
  SHIGURE.Diagnostic.Numbering.readSections,
  SHIGURE.Diagnostic.Numbering.readSections_apply,
  SHIGURE.Diagnostic.Numbering.trivialization,
  SHIGURE.Diagnostic.Numbering.trivialization_apply
]

end SHIGURE.AxiomAudit.Part5NumberLocal

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part5NumberLocal
