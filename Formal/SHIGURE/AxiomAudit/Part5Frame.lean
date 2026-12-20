import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part5.Spectral.FrameBased
import Formal.SHIGURE.Part5.Spectral.FrameChange
import Formal.SHIGURE.Part5.Spectral.FrameComponent
import Formal.SHIGURE.Part5.Spectral.FrameGlobal
import Formal.SHIGURE.Part5.Spectral.FrameGlobalChange
import Formal.SHIGURE.Part5.Spectral.FrameGlue
import Formal.SHIGURE.Part5.Spectral.FrameLocal
import Formal.SHIGURE.Part5.Spectral.FrameLocalChange
import Formal.SHIGURE.Part5.Spectral.FrameMatrix
import Formal.SHIGURE.Part5.Spectral.FramePoint
import Formal.SHIGURE.Part5.Spectral.FrameSwap
import Formal.SHIGURE.Part5.Spectral.FrameTest
import Formal.SHIGURE.Part5.Spectral.FrameUnary

/-! # 構成D.7 の特性多項式とフレーム変更の公理監査 -/

namespace SHIGURE.AxiomAudit.Part5Frame

/-- 監査名前空間内で検査する命題。 -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Diagnostic.Spectral.characteristic_basis,
  SHIGURE.Diagnostic.Spectral.Unary.basedMatrix,
  SHIGURE.Diagnostic.Spectral.Unary.charpoly_basedMatrix,
  SHIGURE.Diagnostic.Spectral.Unary.basedMatrix_change,
  SHIGURE.Diagnostic.Spectral.Unary.based_action,
  SHIGURE.Diagnostic.Spectral.mat_conj,
  SHIGURE.Diagnostic.Spectral.freeChar_conj,
  SHIGURE.Diagnostic.Spectral.mat_pullback,
  SHIGURE.Diagnostic.Spectral.freeChar_pullback,
  SHIGURE.Diagnostic.Spectral.pairing_conj,
  SHIGURE.Diagnostic.Spectral.transported_pairing_eq_entry,
  SHIGURE.Diagnostic.Spectral.pairing_mat_conj,
  SHIGURE.Diagnostic.Spectral.first_entry_swap,
  SHIGURE.Diagnostic.Spectral.not_first_entry_invariant,
  SHIGURE.Diagnostic.Spectral.exists_characteristic,
  SHIGURE.Diagnostic.Spectral.characteristic,
  SHIGURE.Diagnostic.Spectral.characteristic_monic,
  SHIGURE.Diagnostic.Spectral.characteristic_frame,
  SHIGURE.Diagnostic.Spectral.characteristic_map,
  SHIGURE.Diagnostic.Spectral.characteristic_eq_of_iso,
  SHIGURE.Diagnostic.Spectral.characteristic_empty,
  SHIGURE.Diagnostic.Spectral.polynomial_ext_of_openCover,
  SHIGURE.Diagnostic.Spectral.exists_glue_charpoly,
  SHIGURE.Diagnostic.Spectral.inFrame,
  SHIGURE.Diagnostic.Spectral.inFrame_eq,
  SHIGURE.Diagnostic.Spectral.frameChar,
  SHIGURE.Diagnostic.Spectral.frameChar_eq,
  SHIGURE.Diagnostic.Spectral.exists_frame_cover,
  SHIGURE.Diagnostic.Spectral.frameChar_eq_of_frame,
  SHIGURE.Diagnostic.Spectral.frameChar_eq_of_eq,
  SHIGURE.Diagnostic.Spectral.pullbackFrame,
  SHIGURE.Diagnostic.Spectral.inFrame_pullbackFrame,
  SHIGURE.Diagnostic.Spectral.frameChar_map,
  SHIGURE.Diagnostic.Spectral.frameChar_map_eq_of_comm,
  SHIGURE.Diagnostic.Spectral.mat,
  SHIGURE.Diagnostic.Spectral.mat_apply,
  SHIGURE.Diagnostic.Spectral.mat_aut,
  SHIGURE.Diagnostic.Spectral.freeChar,
  SHIGURE.Diagnostic.Spectral.freeChar_eq,
  SHIGURE.Diagnostic.Spectral.freeChar_monic,
  SHIGURE.Diagnostic.Spectral.freeChar_empty,
  SHIGURE.Diagnostic.Spectral.spec_toChartMap,
  SHIGURE.Diagnostic.Spectral.exists_point_frame,
  SHIGURE.Diagnostic.Spectral.pointMatrixIn,
  SHIGURE.Diagnostic.Spectral.characteristic_map_pointMatrixIn,
  SHIGURE.Diagnostic.Spectral.eval_characteristic_eq_zero_iff_hasEigenvalue_in,
  SHIGURE.Diagnostic.Spectral.pointMatrix,
  SHIGURE.Diagnostic.Spectral.eval_characteristic_eq_zero_iff_hasEigenvalue,
  SHIGURE.Diagnostic.Spectral.values_characteristic,
  SHIGURE.Diagnostic.Spectral.freeSecondProjection,
  SHIGURE.Diagnostic.Spectral.mat_freeSecondProjection,
  SHIGURE.Diagnostic.Spectral.first_entry_free_swap,
  SHIGURE.Diagnostic.Spectral.not_first_entry_free_invariant,
  SHIGURE.Diagnostic.Spectral.freeChar_id_one,
  SHIGURE.Diagnostic.Spectral.root_id_one,
  SHIGURE.Diagnostic.Spectral.finite_freeChar,
  SHIGURE.Diagnostic.Spectral.Unary.factor,
  SHIGURE.Diagnostic.Spectral.Unary.factor_monic,
  SHIGURE.Diagnostic.Spectral.Unary.factor_zero_rank,
  SHIGURE.Diagnostic.Spectral.Unary.factor_iso,
  SHIGURE.Diagnostic.Spectral.Unary.factor_map
]

end SHIGURE.AxiomAudit.Part5Frame

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part5Frame
