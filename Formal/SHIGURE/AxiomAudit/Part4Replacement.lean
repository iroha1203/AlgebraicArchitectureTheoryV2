import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.Ariadne.ReplacementAllData
import Formal.SHIGURE.Part4.Ariadne.ReplacementAllExternal
import Formal.SHIGURE.Part4.Ariadne.ReplacementAllGlobal
import Formal.SHIGURE.Part4.Ariadne.ReplacementAllMark
import Formal.SHIGURE.Part4.Ariadne.ReplacementAllOver
import Formal.SHIGURE.Part4.Ariadne.ReplacementAllReading
import Formal.SHIGURE.Part4.Ariadne.ReplacementAllRecode
import Formal.SHIGURE.Part4.Ariadne.ReplacementAllScopes
import Formal.SHIGURE.Part4.Ariadne.ReplacementAllSwap
import Formal.SHIGURE.Part4.Ariadne.ReplacementExistAffine
import Formal.SHIGURE.Part4.Ariadne.ReplacementExistCompare
import Formal.SHIGURE.Part4.Ariadne.ReplacementExistData
import Formal.SHIGURE.Part4.Ariadne.ReplacementLawData
import Formal.SHIGURE.Part4.Ariadne.ReplacementLawPieces
import Formal.SHIGURE.Part4.Ariadne.ReplacementLawTest
import Formal.SHIGURE.Part4.Ariadne.ReplacementPairArrows
import Formal.SHIGURE.Part4.Ariadne.ReplacementPairData
import Formal.SHIGURE.Part4.Ariadne.ReplacementPairInverse
import Formal.SHIGURE.Part4.Ariadne.ReplacementPairIso
import Formal.SHIGURE.Part4.Ariadne.ReplacementPairObjects
import Formal.SHIGURE.Part4.Ariadne.ReplacementPairTest
import Formal.SHIGURE.Part4.Ariadne.ReplacementVectorCompare
import Formal.SHIGURE.Part4.Ariadne.ReplacementVectorData
import Formal.SHIGURE.Part4.Ariadne.ReplacementVectorLaws
import Formal.SHIGURE.Part4.Ariadne.ReplacementVectorRead
import Formal.SHIGURE.Part4.Ariadne.ReplacementVectorTest

/-! # Kernel audit for strict gluing and arbitrary exteriors in Corollary 11.25 -/

namespace SHIGURE.AxiomAudit.Part4Replacement

/-- The Section 11.12 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Ariadne.Replacement.Changed,
  SHIGURE.Ariadne.Replacement.change,
  SHIGURE.Ariadne.Replacement.outside,
  SHIGURE.Ariadne.Replacement.outside_op,
  SHIGURE.Ariadne.Replacement.outside_app,
  SHIGURE.Ariadne.Replacement.inverse_outside,
  SHIGURE.Ariadne.Replacement.globalEquivalence,
  SHIGURE.Ariadne.Replacement.marked,
  SHIGURE.Ariadne.Replacement.marked_square,
  SHIGURE.Ariadne.Replacement.mark,
  SHIGURE.Ariadne.Replacement.mark_objects,
  SHIGURE.Ariadne.Replacement.mark_arrows,
  SHIGURE.Ariadne.Replacement.Over,
  SHIGURE.Ariadne.Replacement.overLeft,
  SHIGURE.Ariadne.Replacement.overBoth,
  SHIGURE.Ariadne.Replacement.readLocal,
  SHIGURE.Ariadne.Replacement.readLocal_injective,
  SHIGURE.Ariadne.Replacement.readLocal_faithful,
  SHIGURE.Ariadne.Replacement.project_readLocal,
  SHIGURE.Ariadne.Replacement.recode,
  SHIGURE.Ariadne.Replacement.unchanged,
  SHIGURE.Ariadne.Replacement.scopedOver,
  SHIGURE.Ariadne.Replacement.reverse,
  SHIGURE.Ariadne.Replacement.reversed,
  SHIGURE.Ariadne.Replacement.swap,
  SHIGURE.Ariadne.Replacement.twice,
  SHIGURE.Ariadne.Replacement.interchange,
  SHIGURE.Ariadne.Replacement.affine,
  SHIGURE.Ariadne.Replacement.affine_points,
  SHIGURE.Ariadne.Replacement.existence,
  SHIGURE.Ariadne.Replacement.inside,
  SHIGURE.Ariadne.Replacement.exterior,
  SHIGURE.Ariadne.Replacement.exists_iff,
  SHIGURE.Ariadne.Replacement.MissingLaw.layout,
  SHIGURE.Ariadne.Replacement.MissingLaw.Global,
  SHIGURE.Ariadne.Replacement.MissingLaw.rows,
  SHIGURE.Ariadne.Replacement.MissingLaw.equal,
  SHIGURE.Ariadne.Replacement.MissingLaw.constant,
  SHIGURE.Ariadne.Replacement.MissingLaw.at_constant,
  SHIGURE.Ariadne.Replacement.MissingLaw.outside,
  SHIGURE.Ariadne.Replacement.MissingLaw.not_cover,
  SHIGURE.Ariadne.Replacement.MissingLaw.both,
  SHIGURE.Ariadne.Replacement.MissingLaw.empty_sub,
  SHIGURE.Ariadne.Replacement.MissingLaw.forgetAll,
  SHIGURE.Ariadne.Replacement.MissingLaw.Erased,
  SHIGURE.Ariadne.Replacement.MissingLaw.mix,
  SHIGURE.Ariadne.Replacement.MissingLaw.Extends,
  SHIGURE.Ariadne.Replacement.MissingLaw.same_value,
  SHIGURE.Ariadne.Replacement.MissingLaw.extends_iff,
  SHIGURE.Ariadne.Replacement.MissingLaw.failure,
  SHIGURE.Ariadne.Replacement.MissingLaw.success,
  SHIGURE.Ariadne.Replacement.project_left_app,
  SHIGURE.Ariadne.Replacement.project_right_app,
  SHIGURE.Ariadne.Replacement.arrows,
  SHIGURE.Ariadne.Replacement.values,
  SHIGURE.Ariadne.Replacement.allowed,
  SHIGURE.Ariadne.Replacement.Pairs,
  SHIGURE.Ariadne.Replacement.relax,
  SHIGURE.Ariadne.Replacement.permitted,
  SHIGURE.Ariadne.Replacement.pair,
  SHIGURE.Ariadne.Replacement.project,
  SHIGURE.Ariadne.Replacement.back,
  SHIGURE.Ariadne.Replacement.back_eq,
  SHIGURE.Ariadne.Replacement.lift,
  SHIGURE.Ariadne.Replacement.lift_map,
  SHIGURE.Ariadne.Replacement.inverse,
  SHIGURE.Ariadne.Replacement.inverse_project,
  SHIGURE.Ariadne.Replacement.project_inverse,
  SHIGURE.Ariadne.Replacement.gluing,
  SHIGURE.Ariadne.Replacement.objects,
  SHIGURE.Ariadne.Replacement.witness,
  SHIGURE.Ariadne.Replacement.forbidden,
  SHIGURE.Ariadne.Replacement.vector_compare,
  SHIGURE.Ariadne.Replacement.vector_detect,
  SHIGURE.Ariadne.Replacement.vector_points,
  SHIGURE.Ariadne.Replacement.Common,
  SHIGURE.Ariadne.Replacement.vector,
  SHIGURE.Ariadne.Replacement.vector_apply,
  SHIGURE.Ariadne.Replacement.local_shift,
  SHIGURE.Ariadne.Replacement.vector_shared,
  SHIGURE.Ariadne.Replacement.vector_inside,
  SHIGURE.Ariadne.Replacement.vector_injective,
  SHIGURE.Ariadne.Replacement.vector_exists,
  SHIGURE.Ariadne.Replacement.wholeCommon,
  SHIGURE.Ariadne.Replacement.incompatible,
  SHIGURE.Ariadne.Replacement.incompatible_over
]

end SHIGURE.AxiomAudit.Part4Replacement

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4Replacement
