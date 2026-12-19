import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part5.Transport.Normalize
import Formal.SHIGURE.Part5.Transport.NormalizeExample
import Formal.SHIGURE.Part5.Transport.NormalizeFour
import Formal.SHIGURE.Part5.Transport.NormalizeInternal
import Formal.SHIGURE.Part5.Transport.NormalizeLedger
import Formal.SHIGURE.Part5.Transport.NormalizeSection

/-! # 第15章 §15.2　冪等正規化と分裂の公理監査 -/

namespace SHIGURE.AxiomAudit.Part5Normalize

/-- 監査名前空間内で検査する命題。 -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Transport.Normalization.beta,
  SHIGURE.Transport.Normalization.induced,
  SHIGURE.Transport.Normalization.gamma,
  SHIGURE.Transport.Normalization.induced_idem,
  SHIGURE.Transport.Normalization.beta_isIso_iff,
  SHIGURE.Transport.Normalization.split_idem,
  SHIGURE.Transport.Normalization.imageIso,
  SHIGURE.Transport.Normalization.splitIso,
  SHIGURE.Transport.Normalization.imageIso_hom_f,
  SHIGURE.Transport.Normalization.imageIso_inv_f,
  SHIGURE.Transport.Normalization.splitIso_hom_f,
  SHIGURE.Transport.Normalization.splitIso_inv_f,
  SHIGURE.Transport.Normalization.unchanged,
  SHIGURE.Transport.Normalization.collected,
  SHIGURE.Transport.Normalization.collected_on_image,
  SHIGURE.Transport.Normalization.Four.system,
  SHIGURE.Transport.Normalization.Four.state,
  SHIGURE.Transport.Normalization.Four.preserves,
  SHIGURE.Transport.Normalization.Four.alpha,
  SHIGURE.Transport.Normalization.Four.d,
  SHIGURE.Transport.Normalization.Four.d_idem,
  SHIGURE.Transport.Normalization.Four.table,
  SHIGURE.Transport.Normalization.Four.induced_idempotent,
  SHIGURE.Transport.Normalization.Four.beta_not_injective,
  SHIGURE.Transport.Normalization.Four.ranges,
  SHIGURE.Transport.Normalization.Four.bijOn_range,
  SHIGURE.Transport.Normalization.Four.beta_bijOn,
  SHIGURE.Transport.Normalization.absorbs_iff,
  SHIGURE.Transport.Normalization.internal_split,
  SHIGURE.Transport.Normalization.LedgerApplication.splitSystem,
  SHIGURE.Transport.Normalization.LedgerApplication.singleSystem,
  SHIGURE.Transport.Normalization.LedgerApplication.q,
  SHIGURE.Transport.Normalization.LedgerApplication.s,
  SHIGURE.Transport.Normalization.LedgerApplication.q_apply,
  SHIGURE.Transport.Normalization.LedgerApplication.s_apply,
  SHIGURE.Transport.Normalization.LedgerApplication.section_q,
  SHIGURE.Transport.Normalization.LedgerApplication.ledgerSplitting,
  SHIGURE.Transport.Normalization.LedgerApplication.d,
  SHIGURE.Transport.Normalization.LedgerApplication.q_s,
  SHIGURE.Transport.Normalization.LedgerApplication.d_apply,
  SHIGURE.Transport.Normalization.LedgerApplication.d_pair,
  SHIGURE.Transport.Normalization.LedgerApplication.ledgerKaroubiIso,
  SHIGURE.Transport.Normalization.LedgerApplication.ledgerKaroubiIso_maps,
  SHIGURE.Transport.Normalization.LedgerApplication.ledgerImageIso,
  SHIGURE.Transport.Normalization.LedgerApplication.ledgerImageIso_hom,
  SHIGURE.Transport.Normalization.LedgerApplication.ledgerImageIso_inv,
  SHIGURE.Transport.Normalization.LedgerApplication.mem_image_iff,
  SHIGURE.Transport.Normalization.LedgerApplication.compact_step,
  SHIGURE.Transport.Normalization.LedgerApplication.compact_mem_image_iff,
  SHIGURE.Transport.Normalization.LedgerApplication.compact_not_mem_image,
  SHIGURE.Transport.Normalization.LedgerApplication.compact_not_preserved,
  SHIGURE.Transport.Normalization.LedgerApplication.compact_empty_word,
  SHIGURE.Transport.Normalization.LedgerApplication.normalized_word,
  SHIGURE.Transport.Normalization.LedgerApplication.translated_word,
  SHIGURE.Transport.Normalization.sectionImageIso,
  SHIGURE.Transport.Normalization.sectionImageIso_hom_apply,
  SHIGURE.Transport.Normalization.sectionImageIso_inv_apply,
  SHIGURE.Transport.Normalization.section_image_word_mem,
  SHIGURE.Transport.Normalization.section_image_quantity,
  SHIGURE.Transport.Normalization.section_image_observe,
  SHIGURE.Transport.Normalization.section_image_word_law,
  SHIGURE.Transport.Normalization.sectionComparisonIso,
  SHIGURE.Transport.Normalization.sectionComparisonIso_hom,
  SHIGURE.Transport.Normalization.sectionComparisonIso_inv,
  SHIGURE.Transport.Normalization.sectionComparisonIso_hom_imageInclusion,
  SHIGURE.Transport.Normalization.sectionComparisonIso_imageProjection_inv
]

end SHIGURE.AxiomAudit.Part5Normalize

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part5Normalize
