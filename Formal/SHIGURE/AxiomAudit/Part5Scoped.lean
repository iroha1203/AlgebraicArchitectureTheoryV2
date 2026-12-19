import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part5.Arithmetic.ScopedBases
import Formal.SHIGURE.Part5.Arithmetic.ScopedCriterion
import Formal.SHIGURE.Part5.Arithmetic.ScopedDegree
import Formal.SHIGURE.Part5.Arithmetic.ScopedDifference
import Formal.SHIGURE.Part5.Arithmetic.ScopedDifferential
import Formal.SHIGURE.Part5.Arithmetic.ScopedEdges
import Formal.SHIGURE.Part5.Arithmetic.ScopedForbidden
import Formal.SHIGURE.Part5.Arithmetic.ScopedPath
import Formal.SHIGURE.Part5.Arithmetic.ScopedReident
import Formal.SHIGURE.Part5.Arithmetic.ScopedRemove
import Formal.SHIGURE.Part5.Arithmetic.ScopedRepair
import Formal.SHIGURE.Part5.Arithmetic.ScopedRows
import Formal.SHIGURE.Part5.Arithmetic.ScopedScript
import Formal.SHIGURE.Part5.Arithmetic.ScopedSmith
import Formal.SHIGURE.Part5.Arithmetic.ScopedStandard
import Formal.SHIGURE.Part5.Arithmetic.ScopedTest
import Formal.SHIGURE.Part5.Arithmetic.ScopedTransport
import Formal.SHIGURE.Part5.Arithmetic.ScopedVertexBasis

/-! # 構成16.28 の原始操作と整数修復行列の公理監査 -/

namespace SHIGURE.AxiomAudit.Part5Scoped

/-- 監査名前空間内で検査する命題。 -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Ariadne.Integral.bases,
  SHIGURE.Ariadne.Integral.finite_free,
  SHIGURE.Ariadne.Integral.repair_iff_harmonic_and_residues,
  SHIGURE.Ariadne.Integral.recoverRepair,
  SHIGURE.Ariadne.Integral.recoverRepair_op,
  SHIGURE.Ariadne.Integral.complex,
  SHIGURE.Ariadne.Integral.vertices,
  SHIGURE.Ariadne.Integral.edges,
  SHIGURE.Ariadne.Integral.faces,
  SHIGURE.Ariadne.Integral.triples,
  SHIGURE.Ariadne.Integral.outside,
  SHIGURE.Ariadne.Integral.difference,
  SHIGURE.Ariadne.Integral.edges_difference,
  SHIGURE.Ariadne.Integral.reident_iff,
  SHIGURE.Ariadne.Integral.d0_apply,
  SHIGURE.Ariadne.Integral.d1_apply,
  SHIGURE.Ariadne.Integral.d2_apply,
  SHIGURE.Ariadne.Integral.excluded,
  SHIGURE.Ariadne.Integral.mem_excluded,
  SHIGURE.Ariadne.Integral.C1_eq_ker_cut,
  SHIGURE.Ariadne.Integral.edgeBasis,
  SHIGURE.Ariadne.Integral.edgeBasis_repr,
  SHIGURE.Ariadne.Integral.forbidden,
  SHIGURE.Ariadne.Integral.forbidden_apply,
  SHIGURE.Ariadne.Integral.vertexKernel,
  SHIGURE.Ariadne.Integral.vertexKernel_apply,
  SHIGURE.Ariadne.Integral.pathSum,
  SHIGURE.Ariadne.Integral.pathSum_eq,
  SHIGURE.Ariadne.Integral.vertex_row,
  SHIGURE.Ariadne.Integral.edge_row,
  SHIGURE.Ariadne.Integral.reident_iff_harmonic_and_residues,
  SHIGURE.Ariadne.Integral.remove,
  SHIGURE.Ariadne.Integral.remove_apply,
  SHIGURE.Ariadne.Integral.remainingBasis,
  SHIGURE.Ariadne.Integral.target,
  SHIGURE.Ariadne.Integral.faces_target,
  SHIGURE.Ariadne.Integral.equation_iff,
  SHIGURE.Ariadne.Integral.realize,
  SHIGURE.Ariadne.Integral.realize_op,
  SHIGURE.Ariadne.Integral.repair_iff,
  SHIGURE.Ariadne.Integral.Columns,
  SHIGURE.Ariadne.Integral.Rows,
  SHIGURE.Ariadne.Integral.columnBasis,
  SHIGURE.Ariadne.Integral.rowBasis,
  SHIGURE.Ariadne.Integral.forbiddenMatrix,
  SHIGURE.Ariadne.Integral.stepWeight,
  SHIGURE.Ariadne.Integral.stepWeight_eq,
  SHIGURE.Ariadne.Integral.scriptSum,
  SHIGURE.Ariadne.Integral.scriptSum_eq,
  SHIGURE.Ariadne.Integral.face_row,
  SHIGURE.Ariadne.Integral.map_ker_toMatrix,
  SHIGURE.Ariadne.Integral.smithBasis,
  SHIGURE.Ariadne.Integral.repr_smithBasis,
  SHIGURE.Ariadne.Integral.metric,
  SHIGURE.Ariadne.Integral.modulus_two,
  SHIGURE.Ariadne.Integral.generated_repair_iff,
  SHIGURE.Ariadne.Integral.generated_reident_iff,
  SHIGURE.Ariadne.Integral.exampleTarget,
  SHIGURE.Ariadne.Integral.example_target_test,
  SHIGURE.Ariadne.Integral.example_target_recovered,
  SHIGURE.Ariadne.Integral.rhoMatrix,
  SHIGURE.Ariadne.Integral.rhoInvMatrix,
  SHIGURE.Ariadne.Integral.rhoInvMatrix_mul_rhoMatrix,
  SHIGURE.Ariadne.Integral.rhoMatrix_mul_rhoInvMatrix,
  SHIGURE.Ariadne.Integral.rhoMatrix_mulVec,
  SHIGURE.Ariadne.Integral.rhoMatrix_nil,
  SHIGURE.Ariadne.Integral.rhoMatrix_comp,
  SHIGURE.Ariadne.Integral.vertexBasis,
  SHIGURE.Ariadne.Integral.vertexBasis_repr
]

end SHIGURE.AxiomAudit.Part5Scoped

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part5Scoped
