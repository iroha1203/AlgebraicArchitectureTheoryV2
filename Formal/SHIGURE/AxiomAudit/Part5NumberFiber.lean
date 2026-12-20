import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part5.Numbering.NumberComponents
import Formal.SHIGURE.Part5.Numbering.NumberDetect
import Formal.SHIGURE.Part5.Numbering.NumberEqual
import Formal.SHIGURE.Part5.Numbering.NumberFiber
import Formal.SHIGURE.Part5.Numbering.NumberLift
import Formal.SHIGURE.Part5.Numbering.NumberPoint
import Formal.SHIGURE.Part5.Numbering.NumberSingle
import Formal.SHIGURE.Part5.Numbering.NumberTest

/-! # 命題D.9 の幾何点と連結成分の公理監査 -/

namespace SHIGURE.AxiomAudit.Part5NumberFiber

/-- 監査名前空間内で検査する命題。 -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Diagnostic.Numbering.image_nonempty_clopen,
  SHIGURE.Diagnostic.Numbering.finite_clopens,
  SHIGURE.Diagnostic.Numbering.isClopen_connectedComponent,
  SHIGURE.Diagnostic.Numbering.image_connectedComponent,
  SHIGURE.Diagnostic.Numbering.finite_connectedComponents,
  SHIGURE.Diagnostic.Numbering.exists_mem_clopen,
  SHIGURE.Diagnostic.Numbering.clopen_subset,
  SHIGURE.Diagnostic.Numbering.clopen_univ,
  SHIGURE.Diagnostic.Numbering.eqLocus,
  SHIGURE.Diagnostic.Numbering.isClopen_eqLocus,
  SHIGURE.Diagnostic.Numbering.range_subset_eqLocus_iff,
  SHIGURE.Diagnostic.Numbering.point_mem_eqLocus_iff,
  SHIGURE.Diagnostic.Numbering.eq_of_point_eq,
  SHIGURE.Diagnostic.Numbering.evaluate_injective,
  SHIGURE.Diagnostic.Numbering.Fiber,
  SHIGURE.Diagnostic.Numbering.Section,
  SHIGURE.Diagnostic.Numbering.evaluate,
  SHIGURE.Diagnostic.Numbering.push,
  SHIGURE.Diagnostic.Numbering.evaluate_val,
  SHIGURE.Diagnostic.Numbering.push_val,
  SHIGURE.Diagnostic.Numbering.fiberEquiv,
  SHIGURE.Diagnostic.Numbering.fiberEquiv_snd,
  SHIGURE.Diagnostic.Numbering.lift_point,
  SHIGURE.Diagnostic.Numbering.nonempty_iff,
  SHIGURE.Diagnostic.Numbering.nonempty_of_surjective,
  SHIGURE.Diagnostic.Numbering.finite_pullback,
  SHIGURE.Diagnostic.Numbering.discrete_pullback,
  SHIGURE.Diagnostic.Numbering.points,
  SHIGURE.Diagnostic.Numbering.points_snd,
  SHIGURE.Diagnostic.Numbering.finite_fiber,
  SHIGURE.Diagnostic.Numbering.mono_of_subsingleton,
  SHIGURE.Diagnostic.Numbering.isIso_of_singleton,
  SHIGURE.Diagnostic.Numbering.identity_test,
  SHIGURE.Diagnostic.Numbering.empty_test
]

end SHIGURE.AxiomAudit.Part5NumberFiber

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part5NumberFiber
