import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.Ariadne.EffectiveArrows
import Formal.SHIGURE.Part4.Ariadne.EffectiveCheck
import Formal.SHIGURE.Part4.Ariadne.EffectiveCorrespondence
import Formal.SHIGURE.Part4.Ariadne.EffectiveCriterion
import Formal.SHIGURE.Part4.Ariadne.EffectiveData
import Formal.SHIGURE.Part4.Ariadne.EffectiveExample
import Formal.SHIGURE.Part4.Ariadne.EffectiveLoop
import Formal.SHIGURE.Part4.Ariadne.EffectiveMatch
import Formal.SHIGURE.Part4.Ariadne.EffectiveRaw

/-! # Kernel audit for effective local formulas in Theorem 11.7 -/

namespace SHIGURE.AxiomAudit.Part4Effective

/-- The Section 11.4 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Ariadne.Effective.arrow_iff,
  SHIGURE.Ariadne.Effective.reident_iff,
  SHIGURE.Ariadne.Effective.pair,
  SHIGURE.Ariadne.Effective.pair_injective,
  SHIGURE.Ariadne.Effective.equal,
  SHIGURE.Ariadne.Effective.primitive,
  SHIGURE.Ariadne.Effective.valid,
  SHIGURE.Ariadne.Effective.arrow,
  SHIGURE.Ariadne.Effective.reident,
  SHIGURE.Ariadne.Effective.valid_decode,
  SHIGURE.Ariadne.Effective.primitive_encode,
  SHIGURE.Ariadne.Effective.reident_decode,
  SHIGURE.Ariadne.Effective.equal_iff,
  SHIGURE.Ariadne.Effective.primitive_iff,
  SHIGURE.Ariadne.Effective.valid_iff,
  SHIGURE.Ariadne.Effective.prepare,
  SHIGURE.Ariadne.Effective.encode,
  SHIGURE.Ariadne.Effective.decode,
  SHIGURE.Ariadne.Effective.target,
  SHIGURE.Ariadne.Effective.translate,
  SHIGURE.Ariadne.Effective.diagonal,
  SHIGURE.Ariadne.Effective.diagonal_prepare,
  SHIGURE.Ariadne.Effective.diagonal_test,
  SHIGURE.Ariadne.Effective.diagonal_valid,
  SHIGURE.Ariadne.Effective.diagonal_arrow,
  SHIGURE.Ariadne.Effective.inactive,
  SHIGURE.Ariadne.Effective.every_label,
  SHIGURE.Ariadne.ReferenceExample.loop_primitive,
  SHIGURE.Ariadne.ReferenceExample.loop_reident,
  SHIGURE.Ariadne.Effective.decode_pair,
  SHIGURE.Ariadne.Effective.encode_solution,
  SHIGURE.Ariadne.Effective.target_pair,
  SHIGURE.Ariadne.Effective.hom_iff,
  SHIGURE.Ariadne.Effective.encode_decode,
  SHIGURE.Ariadne.Effective.decode_encode,
  SHIGURE.Ariadne.Effective.decode_target,
  SHIGURE.Ariadne.Effective.encode_translate
]

end SHIGURE.AxiomAudit.Part4Effective

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4Effective
