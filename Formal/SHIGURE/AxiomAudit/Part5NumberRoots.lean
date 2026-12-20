import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part5.Numbering.NumberAffine
import Formal.SHIGURE.Part5.Numbering.NumberDual
import Formal.SHIGURE.Part5.Numbering.NumberDualObstruction
import Formal.SHIGURE.Part5.Numbering.NumberNil
import Formal.SHIGURE.Part5.Numbering.NumberQuadratic
import Formal.SHIGURE.Part5.Numbering.NumberSpectrum
import Formal.SHIGURE.Part5.Numbering.NumberValues

/-! # 定理16.32 の固有値への同定と双対数の反例の公理監査 -/

namespace SHIGURE.AxiomAudit.Part5NumberRoots

/-- 監査名前空間内で検査する命題。 -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Diagnostic.Numbering.ringPoints,
  SHIGURE.Diagnostic.Numbering.affinePoints,
  SHIGURE.Diagnostic.Numbering.affinePoints_apply,
  SHIGURE.Diagnostic.Numbering.affineSections,
  SHIGURE.Diagnostic.Numbering.affineSections_evaluate,
  SHIGURE.Diagnostic.Numbering.dual_sq_zero,
  SHIGURE.Diagnostic.Numbering.dual_mem,
  SHIGURE.Diagnostic.Numbering.dual_subsingleton,
  SHIGURE.Diagnostic.Numbering.sq_ne_eps,
  SHIGURE.Diagnostic.Numbering.dual_no_section,
  SHIGURE.Diagnostic.Numbering.dual_values,
  SHIGURE.Diagnostic.Numbering.extendSection,
  SHIGURE.Diagnostic.Numbering.extendSection_val,
  SHIGURE.Diagnostic.Numbering.dual_no_etale,
  SHIGURE.Diagnostic.Numbering.surjective_of_isNilpotent_ker,
  SHIGURE.Diagnostic.Numbering.isHomeomorph_of_isPullback,
  SHIGURE.Diagnostic.Numbering.isPullback_restrictionPullback,
  SHIGURE.Diagnostic.Numbering.isHomeomorph_restrictionAbove,
  SHIGURE.Diagnostic.Numbering.isIso_restriction,
  SHIGURE.Diagnostic.Numbering.separated,
  SHIGURE.Diagnostic.Numbering.radical,
  SHIGURE.Diagnostic.Numbering.separated_monic,
  SHIGURE.Diagnostic.Numbering.radical_monic,
  SHIGURE.Diagnostic.Numbering.separated_eval₂,
  SHIGURE.Diagnostic.Numbering.radical_eval₂,
  SHIGURE.Diagnostic.Numbering.separatedSections,
  SHIGURE.Diagnostic.Numbering.radicalSections,
  SHIGURE.Diagnostic.Numbering.eigenRoots,
  SHIGURE.Diagnostic.Numbering.eigenMonodromy,
  SHIGURE.Diagnostic.Numbering.eigenMonodromy_apply,
  SHIGURE.Diagnostic.Numbering.spectral_section_iff,
  SHIGURE.Diagnostic.Numbering.isHomeomorph_restrictionFiber,
  SHIGURE.Diagnostic.Numbering.nilPoints,
  SHIGURE.Diagnostic.Numbering.nilPoints_apply,
  SHIGURE.Diagnostic.Numbering.nilPoints_fst,
  SHIGURE.Diagnostic.Numbering.nilPoints_snd,
  SHIGURE.Diagnostic.Numbering.rootValues,
  SHIGURE.Diagnostic.Numbering.rootValues_point,
  SHIGURE.Diagnostic.Numbering.rootSections_rootValues
]

end SHIGURE.AxiomAudit.Part5NumberRoots

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part5NumberRoots
