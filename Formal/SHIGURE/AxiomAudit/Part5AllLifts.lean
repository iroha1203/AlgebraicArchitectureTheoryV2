import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part5.Transport.AllLifts
import Formal.SHIGURE.Part5.Transport.AllLiftsExample
import Formal.SHIGURE.Part5.Transport.AllLiftsHom
import Formal.SHIGURE.Part5.Transport.AllLiftsObject
import Formal.SHIGURE.Part5.Transport.AllLiftsSquare
import Formal.SHIGURE.Part5.Transport.SectionCriterion
import Formal.SHIGURE.Part5.Transport.SectionDefect
import Formal.SHIGURE.Part5.Transport.SectionFour
import Formal.SHIGURE.Part5.Transport.SectionLift
import Formal.SHIGURE.Part5.Transport.SectionOrder
import Formal.SHIGURE.Part5.Transport.SectionProduct

/-! # 第15章 §15.5　群切断と全持ち上げの公理監査 -/

namespace SHIGURE.AxiomAudit.Part5AllLifts

/-- 監査名前空間内で検査する命題。 -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Transport.Lifting.AllLifts,
  SHIGURE.Transport.Lifting.liftArrow,
  SHIGURE.Transport.Lifting.liftArrow_fst,
  SHIGURE.Transport.Lifting.liftArrow_iso,
  SHIGURE.Transport.Lifting.Two.point,
  SHIGURE.Transport.Lifting.Two.comparison,
  SHIGURE.Transport.Lifting.Two.collapse,
  SHIGURE.Transport.Lifting.Two.both,
  SHIGURE.Transport.Lifting.Two.idem,
  SHIGURE.Transport.Lifting.Two.not_iso,
  SHIGURE.Transport.Lifting.Two.normalized,
  SHIGURE.Transport.Lifting.Two.object,
  SHIGURE.Transport.Lifting.Two.object_not_iso,
  SHIGURE.Transport.Lifting.allLiftsHomEquiv,
  SHIGURE.Transport.Lifting.allLiftsHomEquiv_apply_val,
  SHIGURE.Transport.Lifting.allLiftsHomEquiv_symm_apply_fst_iso,
  SHIGURE.Transport.Lifting.liftArrow_eta,
  SHIGURE.Transport.Lifting.allLiftsObjEquiv,
  SHIGURE.Transport.Lifting.endpoint_square,
  SHIGURE.Transport.Lifting.endpoint_image,
  SHIGURE.Transport.Lifting.endpoint_condition_iff,
  SHIGURE.Transport.Lifting.exists_normalized_section,
  SHIGURE.Transport.Lifting.defect_eq_one_iff,
  SHIGURE.Transport.Lifting.defect_one_left,
  SHIGURE.Transport.Lifting.defect_one_right,
  SHIGURE.Transport.Lifting.defect_eq_one_iff_exists_splitting,
  SHIGURE.Transport.Lifting.extension,
  SHIGURE.Transport.Lifting.extension_rightHom,
  SHIGURE.Transport.Lifting.extension_inl,
  SHIGURE.Transport.Lifting.section_apply,
  SHIGURE.Transport.Lifting.defect,
  SHIGURE.Transport.Lifting.defect_val,
  SHIGURE.Transport.Lifting.Four.reduce,
  SHIGURE.Transport.Lifting.Four.onto,
  SHIGURE.Transport.Lifting.Four.choose,
  SHIGURE.Transport.Lifting.Four.choose_one,
  SHIGURE.Transport.Lifting.Four.choose_unit,
  SHIGURE.Transport.Lifting.Four.choose_square,
  SHIGURE.Transport.Lifting.Four.choose_failure,
  SHIGURE.Transport.Lifting.liftExtension,
  SHIGURE.Transport.Lifting.liftExtension_inl,
  SHIGURE.Transport.Lifting.liftExtension_rightHom,
  SHIGURE.Transport.Lifting.liftDefect,
  SHIGURE.Transport.Lifting.liftDefect_val,
  SHIGURE.Transport.Lifting.liftDefect_iff,
  SHIGURE.Transport.Lifting.Four.reduce_eq_nonzero_iff,
  SHIGURE.Transport.Lifting.Four.lift_sq,
  SHIGURE.Transport.Lifting.Four.orderOf_lift,
  SHIGURE.Transport.Lifting.Four.orderOf_nonzero,
  SHIGURE.Transport.Lifting.Four.no_splitting,
  SHIGURE.Transport.Lifting.Four.defect_square,
  SHIGURE.Transport.Lifting.fst_surjective,
  SHIGURE.Transport.Lifting.productSection,
  SHIGURE.Transport.Lifting.productSection_apply,
  SHIGURE.Transport.Lifting.product_defect,
  SHIGURE.Transport.Lifting.product_splitting
]

end SHIGURE.AxiomAudit.Part5AllLifts

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part5AllLifts
