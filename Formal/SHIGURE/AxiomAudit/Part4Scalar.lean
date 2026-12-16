import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.Ariadne.ScalarData
import Formal.SHIGURE.Part4.Ariadne.ScalarExample
import Formal.SHIGURE.Part4.Ariadne.ScalarLocal
import Formal.SHIGURE.Part4.Ariadne.ScalarPath
import Formal.SHIGURE.Part4.Ariadne.ScalarPiece
import Formal.SHIGURE.Part4.Ariadne.ScalarScript
import Formal.SHIGURE.Part4.Ariadne.ScalarTest
import Formal.SHIGURE.Part4.Ariadne.SpaceData
import Formal.SHIGURE.Part4.Ariadne.SpaceEquation
import Formal.SHIGURE.Part4.Ariadne.SpaceExample
import Formal.SHIGURE.Part4.Ariadne.SpaceFinite
import Formal.SHIGURE.Part4.Ariadne.SpaceGlobal
import Formal.SHIGURE.Part4.Ariadne.SpaceLocal
import Formal.SHIGURE.Part4.Ariadne.SpaceTerms
import Formal.SHIGURE.Part4.Ariadne.SpaceTest

/-! # Kernel audit for linear transport and relative spaces in Theorem 11.7 -/

namespace SHIGURE.AxiomAudit.Part4Scalar

/-- The Section 11.4 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Ariadne.Scalar.edge,
  SHIGURE.Ariadne.Scalar.rho_smul,
  SHIGURE.Ariadne.Scalar.transport,
  SHIGURE.Ariadne.Scalar.transport_apply,
  SHIGURE.Ariadne.ReferenceExample.scalarLabel,
  SHIGURE.Ariadne.ReferenceExample.scalarModule,
  SHIGURE.Ariadne.ReferenceExample.scalarLine,
  SHIGURE.Ariadne.ReferenceExample.scalar_finite,
  SHIGURE.Ariadne.ReferenceExample.scalar_linear,
  SHIGURE.Ariadne.ReferenceExample.scalar_nonzero,
  SHIGURE.Ariadne.Scalar.localVertex,
  SHIGURE.Ariadne.Scalar.localVertex_apply,
  SHIGURE.Ariadne.Scalar.localEdge,
  SHIGURE.Ariadne.Scalar.localEdge_apply,
  SHIGURE.Ariadne.Scalar.localFace,
  SHIGURE.Ariadne.Scalar.localFace_apply,
  SHIGURE.Ariadne.Scalar.T_smul,
  SHIGURE.Ariadne.Scalar.d0_smul,
  SHIGURE.Ariadne.Scalar.vertex,
  SHIGURE.Ariadne.Scalar.vertex_apply,
  SHIGURE.Ariadne.Scalar.d1_smul,
  SHIGURE.Ariadne.Scalar.differential,
  SHIGURE.Ariadne.Scalar.differential_apply,
  SHIGURE.Ariadne.Scalar.projection,
  SHIGURE.Ariadne.Scalar.extension,
  SHIGURE.Ariadne.Scalar.projection_extension,
  SHIGURE.Ariadne.Scalar.localize,
  SHIGURE.Ariadne.Scalar.localize_apply,
  SHIGURE.Ariadne.Scalar.weight_smul,
  SHIGURE.Ariadne.Scalar.total_smul,
  SHIGURE.Ariadne.Scalar.d2_smul,
  SHIGURE.Ariadne.Scalar.face,
  SHIGURE.Ariadne.Scalar.face_apply,
  SHIGURE.Ariadne.ReferenceExample.scaled_right,
  SHIGURE.Ariadne.ReferenceExample.scalar_face_nonzero,
  SHIGURE.Ariadne.Space.ambient,
  SHIGURE.Ariadne.Space.localSpace,
  SHIGURE.Ariadne.Space.ambient_add,
  SHIGURE.Ariadne.Space.localSpace_add,
  SHIGURE.Ariadne.Space.ambient_finite,
  SHIGURE.Ariadne.Space.localSpace_finite,
  SHIGURE.Ariadne.Space.target,
  SHIGURE.Ariadne.Space.solutions,
  SHIGURE.Ariadne.Space.solutions_apply,
  SHIGURE.Ariadne.Space.move,
  SHIGURE.Ariadne.Space.correction,
  SHIGURE.Ariadne.Space.correction_val,
  SHIGURE.Ariadne.Space.comparisons,
  SHIGURE.Ariadne.Space.comparisons_apply,
  SHIGURE.Ariadne.ReferenceExample.relativeRight,
  SHIGURE.Ariadne.ReferenceExample.relativeRight_label,
  SHIGURE.Ariadne.ReferenceExample.scaled_fixed,
  SHIGURE.Ariadne.ReferenceExample.constant_excluded,
  SHIGURE.Ariadne.Space.global0_finite,
  SHIGURE.Ariadne.Space.local0_finite,
  SHIGURE.Ariadne.Space.global1_finite,
  SHIGURE.Ariadne.Space.local1_finite,
  SHIGURE.Ariadne.Space.global2_finite,
  SHIGURE.Ariadne.Space.local2_finite,
  SHIGURE.Ariadne.Space.global3_finite,
  SHIGURE.Ariadne.Space.local3_finite,
  SHIGURE.Ariadne.Space.globalD0,
  SHIGURE.Ariadne.Space.globalD0_apply,
  SHIGURE.Ariadne.Space.globalD1,
  SHIGURE.Ariadne.Space.globalD1_apply,
  SHIGURE.Ariadne.Space.globalD2,
  SHIGURE.Ariadne.Space.globalD2_apply,
  SHIGURE.Ariadne.Space.globalD1_D0,
  SHIGURE.Ariadne.Space.globalD2_D1,
  SHIGURE.Ariadne.Space.d0,
  SHIGURE.Ariadne.Space.d0_apply,
  SHIGURE.Ariadne.Space.d1,
  SHIGURE.Ariadne.Space.d1_apply,
  SHIGURE.Ariadne.Space.d2,
  SHIGURE.Ariadne.Space.d2_apply,
  SHIGURE.Ariadne.Space.d1_d0,
  SHIGURE.Ariadne.Space.d2_d1,
  SHIGURE.Ariadne.Space.G0,
  SHIGURE.Ariadne.Space.C0,
  SHIGURE.Ariadne.Space.G1,
  SHIGURE.Ariadne.Space.C1,
  SHIGURE.Ariadne.Space.G2,
  SHIGURE.Ariadne.Space.C2,
  SHIGURE.Ariadne.Space.G3,
  SHIGURE.Ariadne.Space.C3,
  SHIGURE.Ariadne.ReferenceExample.fiber_label,
  SHIGURE.Ariadne.ReferenceExample.action_label
]

end SHIGURE.AxiomAudit.Part4Scalar

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4Scalar
