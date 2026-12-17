import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.Ariadne.AffineBasisData
import Formal.SHIGURE.Part4.Ariadne.AffineBasisExample
import Formal.SHIGURE.Part4.Ariadne.AffineBasisFace
import Formal.SHIGURE.Part4.Ariadne.AffineBasisInverse
import Formal.SHIGURE.Part4.Ariadne.AffineBasisPath
import Formal.SHIGURE.Part4.Ariadne.AffineBasisReplayExample
import Formal.SHIGURE.Part4.Ariadne.AffineBasisScript
import Formal.SHIGURE.Part4.Ariadne.AffineBasisStep
import Formal.SHIGURE.Part4.Ariadne.AffineBasisTable
import Formal.SHIGURE.Part4.Ariadne.AffineBasisUnique
import Formal.SHIGURE.Part4.Ariadne.AffineDiffCoordinates
import Formal.SHIGURE.Part4.Ariadne.AffineDiffEdge
import Formal.SHIGURE.Part4.Ariadne.AffineDiffExample
import Formal.SHIGURE.Part4.Ariadne.AffineDiffFace
import Formal.SHIGURE.Part4.Ariadne.AffineDiffGenerate
import Formal.SHIGURE.Part4.Ariadne.AffineDiffMatrix
import Formal.SHIGURE.Part4.Ariadne.AffineDiffReadback
import Formal.SHIGURE.Part4.Ariadne.AffineDiffRelative
import Formal.SHIGURE.Part4.Ariadne.AffineDiffVertex

/-! # Kernel audit for basis generation and differential matrices in Theorem 11.13 -/

namespace SHIGURE.AxiomAudit.Part4AffineBasis

/-- The Section 11.9 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Ariadne.AffineTower.sample,
  SHIGURE.Ariadne.AffineTower.columns,
  SHIGURE.Ariadne.AffineTower.column_at,
  SHIGURE.Ariadne.AffineTower.columns_sample,
  SHIGURE.Ariadne.AffineTower.regular,
  SHIGURE.Ariadne.AffineTower.realize,
  SHIGURE.Ariadne.AffineTower.realize_sample,
  SHIGURE.Ariadne.AffineTower.translation_test,
  SHIGURE.Ariadne.AffineTower.align_iff_carry_eq,
  SHIGURE.Ariadne.AffineTower.faceDefect,
  SHIGURE.Ariadne.AffineTower.faceDefect_table,
  SHIGURE.Ariadne.AffineTower.fixed_iff_faceDefect_eq_zero,
  SHIGURE.Ariadne.AffineTower.inverseTable,
  SHIGURE.Ariadne.AffineTower.inverseTable_table,
  SHIGURE.Ariadne.AffineTower.table_lift,
  SHIGURE.Ariadne.AffineTower.walk,
  SHIGURE.Ariadne.AffineTower.walk_table,
  SHIGURE.Ariadne.AffineTower.carry,
  SHIGURE.Ariadne.AffineTower.carry_table,
  SHIGURE.Ariadne.AffineTower.carry_label,
  SHIGURE.Ariadne.AffineTower.one_rewrite,
  SHIGURE.Ariadne.AffineTower.replay,
  SHIGURE.Ariadne.AffineTower.replay_table,
  SHIGURE.Ariadne.AffineTower.coherent_iff_replay,
  SHIGURE.Ariadne.AffineTower.replay_iff_closed,
  SHIGURE.Ariadne.AffineTower.offset,
  SHIGURE.Ariadne.AffineTower.suffix_table,
  SHIGURE.Ariadne.AffineTower.reverse_shift,
  SHIGURE.Ariadne.AffineTower.offset_table,
  SHIGURE.Ariadne.AffineTower.domain,
  SHIGURE.Ariadne.AffineTower.table,
  SHIGURE.Ariadne.AffineTower.table_realize,
  SHIGURE.Ariadne.AffineTower.table_mul,
  SHIGURE.Ariadne.AffineTower.table_injective,
  SHIGURE.Ariadne.AffineTower.difference,
  SHIGURE.Ariadne.AffineTower.sample_injective,
  SHIGURE.Ariadne.AffineTower.sample_realize,
  SHIGURE.Ariadne.AffineTower.existsUnique_sample_iff,
  SHIGURE.Ariadne.AffineTower.finiteSampleEquiv,
  SHIGURE.Ariadne.AffineTower.arrays,
  SHIGURE.Ariadne.AffineTower.arrays_apply,
  SHIGURE.Ariadne.AffineTower.diff0,
  SHIGURE.Ariadne.AffineTower.diff1,
  SHIGURE.Ariadne.AffineTower.diff2,
  SHIGURE.Ariadne.AffineTower.diff0_arrays,
  SHIGURE.Ariadne.AffineTower.diff1_arrays,
  SHIGURE.Ariadne.AffineTower.diff2_arrays,
  SHIGURE.Ariadne.AffineTower.correctionTest,
  SHIGURE.Ariadne.AffineTower.correction_labels,
  SHIGURE.Ariadne.AffineTower.edgeTest,
  SHIGURE.Ariadne.AffineTower.edge_labels,
  SHIGURE.Ariadne.AffineTower.edge_test,
  SHIGURE.Ariadne.AffineTower.loop_test,
  SHIGURE.Ariadne.AffineTower.neg_loop,
  SHIGURE.Ariadne.AffineTower.offset_labels,
  SHIGURE.Ariadne.AffineTower.replay_labels,
  SHIGURE.Ariadne.AffineTower.faceTest,
  SHIGURE.Ariadne.AffineTower.face_labels,
  SHIGURE.Ariadne.AffineTower.face_test,
  SHIGURE.Ariadne.AffineTower.vertex_matrix,
  SHIGURE.Ariadne.AffineTower.edge_matrix,
  SHIGURE.Ariadne.AffineTower.face_matrix,
  SHIGURE.Ariadne.AffineTower.cellsBasis,
  SHIGURE.Ariadne.AffineTower.tests,
  SHIGURE.Ariadne.AffineTower.tests_eq,
  SHIGURE.Ariadne.AffineTower.tests_toLin,
  SHIGURE.Ariadne.AffineTower.read_vertex,
  SHIGURE.Ariadne.AffineTower.read_edge,
  SHIGURE.Ariadne.AffineTower.read_face,
  SHIGURE.Ariadne.AffineTower.arrays_fixed_iff,
  SHIGURE.Ariadne.AffineTower.diff0_relative,
  SHIGURE.Ariadne.AffineTower.diff1_relative,
  SHIGURE.Ariadne.AffineTower.diff2_relative,
  SHIGURE.Ariadne.AffineTower.diff0_fixed,
  SHIGURE.Ariadne.AffineTower.diff1_fixed,
  SHIGURE.Ariadne.AffineTower.diff2_fixed,
  SHIGURE.Ariadne.AffineTower.vertexTest,
  SHIGURE.Ariadne.AffineTower.vertex_labels,
  SHIGURE.Ariadne.AffineTower.vertex_test
]

end SHIGURE.AxiomAudit.Part4AffineBasis

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4AffineBasis
