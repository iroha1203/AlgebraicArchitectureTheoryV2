import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickComplex
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickGrading
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickGradingTest
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickOutside
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickShift
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickSpread
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickTensorDiff
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickTensorFaces
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickTensorPath
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickTensorScript
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickTensorTest
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickTensorVertices

/-! # Kernel audit for coefficient extension and grading of the affine deformation complex -/

namespace SHIGURE.AxiomAudit.Part4ThickTensor

/-- The Section 12.4 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.AffineReduction.Core.cellular,
  SHIGURE.AffineReduction.Core.deformation,
  SHIGURE.AffineReduction.Core.stabilizer,
  SHIGURE.AffineReduction.Core.changes,
  SHIGURE.AffineReduction.Core.obstructions,
  SHIGURE.AffineReduction.Core.minusOne,
  SHIGURE.AffineReduction.Core.degreeZero,
  SHIGURE.AffineReduction.Core.degreeOne,
  SHIGURE.AffineReduction.Test.shiftedValue,
  SHIGURE.AffineReduction.Test.positive_sign,
  SHIGURE.AffineReduction.Test.not_negative,
  SHIGURE.AffineReduction.Core.outside,
  SHIGURE.AffineReduction.Core.outside_apply,
  SHIGURE.AffineReduction.Core.withCoeffs,
  SHIGURE.AffineReduction.Core.spread,
  SHIGURE.AffineReduction.Core.spread_pure,
  SHIGURE.AffineReduction.lowerDegrees,
  SHIGURE.AffineReduction.term,
  SHIGURE.AffineReduction.differential,
  SHIGURE.AffineReduction.read_d,
  SHIGURE.AffineReduction.shiftedH,
  SHIGURE.AffineReduction.Core.relativeTensor,
  SHIGURE.AffineReduction.Core.relative_pure,
  SHIGURE.AffineReduction.Core.extend_r0,
  SHIGURE.AffineReduction.Core.extend_r1,
  SHIGURE.AffineReduction.Core.extend_r2,
  SHIGURE.AffineReduction.Core.tensorFaces,
  SHIGURE.AffineReduction.Core.tensorFaces_pure,
  SHIGURE.AffineReduction.Core.tensorTriples,
  SHIGURE.AffineReduction.Core.tensorTriples_pure,
  SHIGURE.AffineReduction.Core.d0_pure,
  SHIGURE.AffineReduction.Core.path_pure,
  SHIGURE.AffineReduction.Core.d1_pure,
  SHIGURE.AffineReduction.Core.carry_pure,
  SHIGURE.AffineReduction.Core.weight_pure,
  SHIGURE.AffineReduction.Core.replay_pure,
  SHIGURE.AffineReduction.Core.d2_pure,
  SHIGURE.AffineReduction.Test.integral,
  SHIGURE.AffineReduction.Test.nontrivial_edge,
  SHIGURE.AffineReduction.Test.killed_edge,
  SHIGURE.AffineReduction.Core.vertex_space,
  SHIGURE.AffineReduction.Core.tensorVertices,
  SHIGURE.AffineReduction.Core.tensorVertices_pure,
  SHIGURE.AffineReduction.Core.tensorEdges,
  SHIGURE.AffineReduction.Core.tensorEdges_pure
]

end SHIGURE.AxiomAudit.Part4ThickTensor

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4ThickTensor
