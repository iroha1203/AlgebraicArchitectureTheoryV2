import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.Ariadne.PieceAction
import Formal.SHIGURE.Part4.Ariadne.PieceComplex
import Formal.SHIGURE.Part4.Ariadne.PieceCoordinates
import Formal.SHIGURE.Part4.Ariadne.PieceData
import Formal.SHIGURE.Part4.Ariadne.PieceDifferential
import Formal.SHIGURE.Part4.Ariadne.PieceExample
import Formal.SHIGURE.Part4.Ariadne.PieceLocality
import Formal.SHIGURE.Part4.Ariadne.PieceNested

/-! # Kernel audit for restriction to closed parts of Construction 11.2 -/

namespace SHIGURE.AxiomAudit.Part4Piece

/-- The Section 11.1 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Ariadne.Closed.adjusted,
  SHIGURE.Ariadne.Closed.adjusted_apply,
  SHIGURE.Ariadne.Closed.adjusted_cut,
  SHIGURE.Ariadne.Closed.adjusted_path,
  SHIGURE.Ariadne.Closed.adjusted_defect_iff,
  SHIGURE.Ariadne.Closed.adjusted_iff,
  SHIGURE.Ariadne.Closed.d1_d0,
  SHIGURE.Ariadne.Closed.d2_d1,
  SHIGURE.Ariadne.Closed.delta,
  SHIGURE.Ariadne.Closed.delta_apply,
  SHIGURE.Ariadne.Closed.delta_spec,
  SHIGURE.Ariadne.Closed.delta_unique,
  SHIGURE.Ariadne.Closed.delta_res,
  SHIGURE.Ariadne.Closed.closed,
  SHIGURE.Ariadne.Piece.Values,
  SHIGURE.Ariadne.Piece.cut,
  SHIGURE.Ariadne.Piece.extend,
  SHIGURE.Ariadne.Piece.cut_apply,
  SHIGURE.Ariadne.Piece.extend_mem,
  SHIGURE.Ariadne.Piece.extend_out,
  SHIGURE.Ariadne.Piece.cut_extend,
  SHIGURE.Ariadne.Piece.cut_surjective,
  SHIGURE.Ariadne.Piece.res,
  SHIGURE.Ariadne.Piece.res_refl,
  SHIGURE.Ariadne.Piece.res_trans,
  SHIGURE.Ariadne.Piece.res_cut,
  SHIGURE.Ariadne.Piece.res_surjective,
  SHIGURE.Ariadne.Closed.C0,
  SHIGURE.Ariadne.Closed.C1,
  SHIGURE.Ariadne.Closed.C2,
  SHIGURE.Ariadne.Closed.C3,
  SHIGURE.Ariadne.Closed.cut0,
  SHIGURE.Ariadne.Closed.cut1,
  SHIGURE.Ariadne.Closed.cut2,
  SHIGURE.Ariadne.Closed.cut3,
  SHIGURE.Ariadne.Closed.d0,
  SHIGURE.Ariadne.Closed.d1,
  SHIGURE.Ariadne.Closed.d2,
  SHIGURE.Ariadne.Piece.localMap,
  SHIGURE.Ariadne.Piece.localMap_cut,
  SHIGURE.Ariadne.Piece.localMap_res,
  SHIGURE.Ariadne.Piece.cut_eq,
  SHIGURE.Ariadne.ReferenceExample.local_equation,
  SHIGURE.Ariadne.ReferenceExample.local_repaired,
  SHIGURE.Ariadne.ReferenceExample.local_unchanged,
  SHIGURE.Ariadne.ReferenceExample.firstLoop,
  SHIGURE.Ariadne.ReferenceExample.discarded,
  SHIGURE.Ariadne.Closed.d0_cut,
  SHIGURE.Ariadne.Closed.T_local,
  SHIGURE.Ariadne.Closed.d1_cut,
  SHIGURE.Ariadne.Closed.weight_local,
  SHIGURE.Ariadne.Closed.total_local,
  SHIGURE.Ariadne.Closed.d2_cut,
  SHIGURE.Ariadne.Closed.Sub.res0,
  SHIGURE.Ariadne.Closed.Sub.res1,
  SHIGURE.Ariadne.Closed.Sub.res2,
  SHIGURE.Ariadne.Closed.Sub.res3,
  SHIGURE.Ariadne.Closed.Sub.res0_surjective,
  SHIGURE.Ariadne.Closed.Sub.res1_surjective,
  SHIGURE.Ariadne.Closed.Sub.res2_surjective,
  SHIGURE.Ariadne.Closed.Sub.res3_surjective,
  SHIGURE.Ariadne.Closed.Sub.res0_trans,
  SHIGURE.Ariadne.Closed.Sub.res1_trans,
  SHIGURE.Ariadne.Closed.Sub.res2_trans,
  SHIGURE.Ariadne.Closed.Sub.res3_trans,
  SHIGURE.Ariadne.Closed.Sub.res0_cut,
  SHIGURE.Ariadne.Closed.Sub.res1_cut,
  SHIGURE.Ariadne.Closed.Sub.res2_cut,
  SHIGURE.Ariadne.Closed.Sub.res3_cut,
  SHIGURE.Ariadne.Closed.Sub.d0_res,
  SHIGURE.Ariadne.Closed.Sub.d1_res,
  SHIGURE.Ariadne.Closed.Sub.d2_res
]

end SHIGURE.AxiomAudit.Part4Piece

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4Piece
