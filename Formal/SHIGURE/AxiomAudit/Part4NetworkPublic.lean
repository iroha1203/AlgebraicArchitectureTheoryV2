import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.Ariadne.NetworkPublicBlocks
import Formal.SHIGURE.Part4.Ariadne.NetworkPublicData
import Formal.SHIGURE.Part4.Ariadne.NetworkPublicGlue
import Formal.SHIGURE.Part4.Ariadne.NetworkPublicKernel
import Formal.SHIGURE.Part4.Ariadne.NetworkPublicPrivate
import Formal.SHIGURE.Part4.Ariadne.NetworkPublicRead
import Formal.SHIGURE.Part4.Ariadne.NetworkPublicRelations

/-! # Kernel audit for the two public relations in Example 11.14 -/

namespace SHIGURE.AxiomAudit.Part4NetworkPublic

/-- The Section 11.9 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Ariadne.Network.Hidden,
  SHIGURE.Ariadne.Network.Seen,
  SHIGURE.Ariadne.Network.blocks,
  SHIGURE.Ariadne.Network.left_d,
  SHIGURE.Ariadne.Network.right_d,
  SHIGURE.Ariadne.Network.present,
  SHIGURE.Ariadne.Network.region,
  SHIGURE.Ariadne.Network.regions_cover,
  SHIGURE.Ariadne.Network.common,
  SHIGURE.Ariadne.Network.outside_region,
  SHIGURE.Ariadne.Network.kernelLine,
  SHIGURE.Ariadne.Network.kernel_line_apply,
  SHIGURE.Ariadne.Network.fixed_faces,
  SHIGURE.Ariadne.Network.charts,
  SHIGURE.Ariadne.Network.joined,
  SHIGURE.Ariadne.Network.recoverAll,
  SHIGURE.Ariadne.Network.hidden_support,
  SHIGURE.Ariadne.Network.hiddenVector,
  SHIGURE.Ariadne.Network.hiddenLine,
  SHIGURE.Ariadne.Network.hidden_line_apply,
  SHIGURE.Ariadne.Network.hidden_zero,
  SHIGURE.Ariadne.Network.seen_e,
  SHIGURE.Ariadne.Network.private_zero,
  SHIGURE.Ariadne.Network.seen_iff,
  SHIGURE.Ariadne.Network.LocalEdge,
  SHIGURE.Ariadne.Network.LocalFace,
  SHIGURE.Ariadne.Network.localValue,
  SHIGURE.Ariadne.Network.faceValue,
  SHIGURE.Ariadne.Network.face_injective,
  SHIGURE.Ariadne.Network.local_test,
  SHIGURE.Ariadne.Network.global_values,
  SHIGURE.Ariadne.Network.local_target,
  SHIGURE.Ariadne.Network.first_public,
  SHIGURE.Ariadne.Network.second_public
]

end SHIGURE.AxiomAudit.Part4NetworkPublic

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4NetworkPublic
