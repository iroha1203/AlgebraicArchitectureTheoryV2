import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part5.Arithmetic.PrimitiveAction
import Formal.SHIGURE.Part5.Arithmetic.PrimitiveActual
import Formal.SHIGURE.Part5.Arithmetic.PrimitiveApplication
import Formal.SHIGURE.Part5.Arithmetic.PrimitiveBase
import Formal.SHIGURE.Part5.Arithmetic.PrimitiveComparison
import Formal.SHIGURE.Part5.Arithmetic.PrimitiveCoordinates
import Formal.SHIGURE.Part5.Arithmetic.PrimitiveFinite
import Formal.SHIGURE.Part5.Arithmetic.PrimitiveFixed
import Formal.SHIGURE.Part5.Arithmetic.PrimitiveIdentity
import Formal.SHIGURE.Part5.Arithmetic.PrimitiveMap
import Formal.SHIGURE.Part5.Arithmetic.PrimitiveNative
import Formal.SHIGURE.Part5.Arithmetic.PrimitiveScript
import Formal.SHIGURE.Part5.Arithmetic.PrimitiveTarget
import Formal.SHIGURE.Part5.Arithmetic.PrimitiveTest
import Formal.SHIGURE.Part5.Arithmetic.PrimitiveVertex

/-! # 定理16.29 の原始比較による零性反映の公理監査 -/

namespace SHIGURE.AxiomAudit.Part5PrimitiveReflection

/-- 監査名前空間内で検査する命題。 -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Ariadne.Integral.sendSolutions,
  SHIGURE.Ariadne.Integral.sendRepairs,
  SHIGURE.Ariadne.Integral.solve_edge,
  SHIGURE.Ariadne.Integral.solve_vertex,
  SHIGURE.Ariadne.Integral.compareRepairs,
  SHIGURE.Ariadne.Integral.compareRepairs_op,
  SHIGURE.Ariadne.Integral.compareRepairs_arrow,
  SHIGURE.Ariadne.Integral.generatedDouble,
  SHIGURE.Ariadne.Integral.induced_double,
  SHIGURE.Ariadne.Integral.induced_reflection_test,
  SHIGURE.Ariadne.Integral.base_path,
  SHIGURE.Ariadne.Integral.base_edge,
  SHIGURE.Ariadne.Integral.base_defect,
  SHIGURE.Ariadne.Integral.base_adjusted,
  SHIGURE.Ariadne.Integral.sendTerm,
  SHIGURE.Ariadne.Integral.sendTerm_square,
  SHIGURE.Ariadne.Integral.induced,
  SHIGURE.Ariadne.Integral.induced_vertices,
  SHIGURE.Ariadne.Integral.induced_edges,
  SHIGURE.Ariadne.Integral.induced_faces,
  SHIGURE.Ariadne.Integral.inducedMap,
  SHIGURE.Ariadne.Integral.induced_reflects_iff_range,
  SHIGURE.Ariadne.Integral.induced_reflects_iff_checks,
  SHIGURE.Ariadne.Integral.atEnds_mem_ker_cut,
  SHIGURE.Ariadne.Integral.sendOne,
  SHIGURE.Ariadne.Integral.sendOne_val,
  SHIGURE.Ariadne.Integral.sendTwo,
  SHIGURE.Ariadne.Integral.sendTwo_val,
  SHIGURE.Ariadne.Integral.sendThree,
  SHIGURE.Ariadne.Integral.sendThree_val,
  SHIGURE.Ariadne.Integral.induced_app,
  SHIGURE.Ariadne.Integral.induced_eq,
  SHIGURE.Ariadne.Integral.atEnds,
  SHIGURE.Ariadne.Integral.atEnds_apply,
  SHIGURE.Ariadne.Integral.send_rho,
  SHIGURE.Ariadne.Integral.send_pathSum,
  SHIGURE.Ariadne.Integral.inducedMap_eq,
  SHIGURE.Ariadne.Integral.native_target,
  SHIGURE.Ariadne.Integral.native_repair,
  SHIGURE.Ariadne.Integral.native_translation,
  SHIGURE.Ariadne.Integral.send_weight,
  SHIGURE.Ariadne.Integral.send_scriptSum,
  SHIGURE.Ariadne.Integral.send_d2,
  SHIGURE.Ariadne.Integral.induced_target,
  SHIGURE.Ariadne.Integral.repair_iff_of_reflects,
  SHIGURE.Ariadne.Integral.double_path,
  SHIGURE.Ariadne.Integral.zero_edge,
  SHIGURE.Ariadne.Integral.defect_test,
  SHIGURE.Ariadne.Integral.send_d0,
  SHIGURE.Ariadne.Integral.send_d1,
  SHIGURE.Ariadne.Integral.sendZero,
  SHIGURE.Ariadne.Integral.sendZero_val
]

end SHIGURE.AxiomAudit.Part5PrimitiveReflection

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part5PrimitiveReflection
