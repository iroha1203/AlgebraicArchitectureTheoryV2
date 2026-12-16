import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.Ariadne.LocalKernelComplex
import Formal.SHIGURE.Part4.Ariadne.LocalKernelData
import Formal.SHIGURE.Part4.Ariadne.LocalKernelDefect
import Formal.SHIGURE.Part4.Ariadne.LocalKernelExample
import Formal.SHIGURE.Part4.Ariadne.LocalKernelNested
import Formal.SHIGURE.Part4.Ariadne.LocalKernelProjection
import Formal.SHIGURE.Part4.Ariadne.LocalKernelRestriction

/-! # Kernel audit for relative complexes on closed pieces in Theorem 11.6 -/

namespace SHIGURE.AxiomAudit.Part4LocalKernel

/-- The Section 11.3 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Ariadne.LocalKernel.d0_cut,
  SHIGURE.Ariadne.LocalKernel.d1_cut,
  SHIGURE.Ariadne.LocalKernel.d2_cut,
  SHIGURE.Ariadne.LocalKernel.terms,
  SHIGURE.Ariadne.LocalKernel.maps,
  SHIGURE.Ariadne.LocalKernel.d1_d0,
  SHIGURE.Ariadne.LocalKernel.d2_d1,
  SHIGURE.Ariadne.LocalKernel.complex,
  SHIGURE.Ariadne.LocalKernel.complex_d,
  SHIGURE.Ariadne.LocalKernel.C0,
  SHIGURE.Ariadne.LocalKernel.cut0,
  SHIGURE.Ariadne.LocalKernel.C1,
  SHIGURE.Ariadne.LocalKernel.cut1,
  SHIGURE.Ariadne.LocalKernel.C2,
  SHIGURE.Ariadne.LocalKernel.cut2,
  SHIGURE.Ariadne.LocalKernel.C3,
  SHIGURE.Ariadne.LocalKernel.cut3,
  SHIGURE.Ariadne.LocalKernel.d0,
  SHIGURE.Ariadne.LocalKernel.d1,
  SHIGURE.Ariadne.LocalKernel.d2,
  SHIGURE.Ariadne.LocalKernel.defect,
  SHIGURE.Ariadne.LocalKernel.defect_val,
  SHIGURE.Ariadne.LocalKernel.fixed_inter,
  SHIGURE.Ariadne.LocalKernel.defect_closed,
  SHIGURE.Ariadne.LocalKernel.res_defect,
  SHIGURE.Ariadne.LocalKernel.adjusted_fixed,
  SHIGURE.Ariadne.LocalKernel.equation_iff,
  SHIGURE.Ariadne.ReferenceExample.face_cancellation,
  SHIGURE.Ariadne.ReferenceExample.face_uncorrected,
  SHIGURE.Ariadne.LocalKernel.res0,
  SHIGURE.Ariadne.LocalKernel.res1,
  SHIGURE.Ariadne.LocalKernel.res2,
  SHIGURE.Ariadne.LocalKernel.res3,
  SHIGURE.Ariadne.LocalKernel.res0_cut,
  SHIGURE.Ariadne.LocalKernel.res1_cut,
  SHIGURE.Ariadne.LocalKernel.res2_cut,
  SHIGURE.Ariadne.LocalKernel.res3_cut,
  SHIGURE.Ariadne.LocalKernel.res0_trans,
  SHIGURE.Ariadne.LocalKernel.res1_trans,
  SHIGURE.Ariadne.LocalKernel.res2_trans,
  SHIGURE.Ariadne.LocalKernel.res3_trans,
  SHIGURE.Ariadne.LocalKernel.d0_res,
  SHIGURE.Ariadne.LocalKernel.d1_res,
  SHIGURE.Ariadne.LocalKernel.d2_res,
  SHIGURE.Ariadne.LocalKernel.ambient,
  SHIGURE.Ariadne.LocalKernel.ambientMaps,
  SHIGURE.Ariadne.LocalKernel.projection,
  SHIGURE.Ariadne.LocalKernel.projection_comm,
  SHIGURE.Ariadne.LocalKernel.toPiece,
  SHIGURE.Ariadne.LocalKernel.toPiece_f,
  SHIGURE.Ariadne.LocalKernel.component,
  SHIGURE.Ariadne.LocalKernel.component_comm,
  SHIGURE.Ariadne.LocalKernel.restriction,
  SHIGURE.Ariadne.LocalKernel.restriction_f,
  SHIGURE.Ariadne.LocalKernel.restriction_id,
  SHIGURE.Ariadne.LocalKernel.restriction_comp,
  SHIGURE.Ariadne.LocalKernel.toPiece_comp
]

end SHIGURE.AxiomAudit.Part4LocalKernel

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4LocalKernel
