import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.DoubleDescent.SupportCoverExample
import Formal.SHIGURE.Part4.DoubleDescent.SupportCoverPrimitives
import Formal.SHIGURE.Part4.DoubleDescent.SupportCoverReferences
import Formal.SHIGURE.Part4.DoubleDescent.SupportCoverTranslation
import Formal.SHIGURE.Part4.DoubleDescent.SupportCoverTranslationExample
import Formal.SHIGURE.Part4.DoubleDescent.SupportCoverWitness

/-! # Kernel audit for declaration supports in Setting 10.1 -/

namespace SHIGURE.AxiomAudit.Part4SupportCover

/-- The Setting 10.1 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.SupportCover.Example.both,
  SHIGURE.SupportCover.Example.in_union,
  SHIGURE.SupportCover.Example.contrast,
  SHIGURE.SupportCover.together_declarations,
  SHIGURE.SupportCover.exists_law_piece,
  SHIGURE.SupportCover.exists_operation_piece,
  SHIGURE.SupportCover.exists_quantity_piece,
  SHIGURE.SupportCover.exists_domain_piece,
  SHIGURE.SupportCover.Together,
  SHIGURE.SupportCover.together_iff,
  SHIGURE.SupportCover.Together.ambient,
  SHIGURE.SupportCover.witness,
  SHIGURE.SupportCover.witness_iff,
  SHIGURE.SupportCover.Translated,
  SHIGURE.SupportCover.Translated.ambient,
  SHIGURE.SupportCover.Translated.pullback,
  SHIGURE.SupportCover.Translated.overlap,
  SHIGURE.SupportCover.Translated.formula,
  SHIGURE.SupportCover.Translated.law,
  SHIGURE.SupportCover.Translated.model_square,
  SHIGURE.SupportCover.Translated.overlap_models,
  SHIGURE.SupportCover.Example.repeated,
  SHIGURE.SupportCover.Example.translated_contrast,
  SHIGURE.SupportCover.local_witness,
  SHIGURE.SupportCover.aligned_holds,
  SHIGURE.SupportCover.holds_cast,
  SHIGURE.SupportCover.global_witness
]

end SHIGURE.AxiomAudit.Part4SupportCover

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4SupportCover
