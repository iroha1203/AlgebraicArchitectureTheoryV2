import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.FragmentsGlobalization.DeterminationNative
import Formal.SHIGURE.Part4.FragmentsGlobalization.DeterminationSections
import Formal.SHIGURE.Part4.FragmentsGlobalization.DeterminationStableTest
import Formal.SHIGURE.Part4.FragmentsGlobalization.DeterminationTail
import Formal.SHIGURE.Part4.FragmentsGlobalization.DeterminationUnique
import Formal.SHIGURE.Part4.FragmentsGlobalization.DeterminationWordLimit
import Formal.SHIGURE.Part4.FragmentsGlobalization.DeterminationWordTest
import Formal.SHIGURE.Part4.FragmentsGlobalization.DeterminationWords

/-! # Kernel audit for finite determination in Example 13.8 and Proposition 13.9 -/

namespace SHIGURE.AxiomAudit.Part4Determination

/-- The Section 13.5 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Determination.Stable.down,
  SHIGURE.Determination.Stable.towerSets,
  SHIGURE.Determination.Stable.reindex,
  SHIGURE.Determination.Stable.realize,
  SHIGURE.Determination.Stable.realize_at,
  SHIGURE.Determination.Stable.realize_self,
  SHIGURE.Determination.Stable.adjacent,
  SHIGURE.Determination.Stable.lift,
  SHIGURE.Determination.Stable.sections,
  SHIGURE.Determination.Stable.determine,
  SHIGURE.Determination.Stable.evaluation,
  SHIGURE.Determination.Stable.stable,
  SHIGURE.Determination.Stable.bits,
  SHIGURE.Determination.Stable.bits_apply,
  SHIGURE.Determination.Stable.one_determines,
  SHIGURE.Determination.Stable.zero_misses,
  SHIGURE.Determination.Stable.restrict,
  SHIGURE.Determination.Stable.restrict_trans,
  SHIGURE.Determination.Stable.restrict_self,
  SHIGURE.Determination.Stable.bijective,
  SHIGURE.Determination.Stable.fill,
  SHIGURE.Determination.Stable.fill_above,
  SHIGURE.Determination.Stable.fill_self,
  SHIGURE.Determination.Stable.fill_below,
  SHIGURE.Determination.Stable.unique,
  SHIGURE.Determination.Words.coordinate_stable,
  SHIGURE.Determination.Words.limitEquiv,
  SHIGURE.Determination.Words.limit_equiv_apply,
  SHIGURE.Determination.Words.limit_equiv_symm_apply,
  SHIGURE.Determination.Words.truncate_bijective,
  SHIGURE.Determination.Words.witnesses,
  SHIGURE.Determination.Words.not_injective,
  SHIGURE.Determination.Words.stage,
  SHIGURE.Determination.Words.drop,
  SHIGURE.Determination.Words.onto,
  SHIGURE.Determination.Words.vanishes,
  SHIGURE.Determination.Words.truncate,
  SHIGURE.Determination.Words.truncate_apply
]

end SHIGURE.AxiomAudit.Part4Determination

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4Determination
