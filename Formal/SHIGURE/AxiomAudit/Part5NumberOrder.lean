import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part5.Numbering.NumberAction
import Formal.SHIGURE.Part5.Numbering.NumberGraph
import Formal.SHIGURE.Part5.Numbering.NumberMove
import Formal.SHIGURE.Part5.Numbering.NumberOpen
import Formal.SHIGURE.Part5.Numbering.NumberOrder
import Formal.SHIGURE.Part5.Numbering.NumberPower
import Formal.SHIGURE.Part5.Numbering.NumberTorsor
import Formal.SHIGURE.Part5.Numbering.NumberTuple
import Formal.SHIGURE.Part5.Numbering.NumberTupleTest

/-! # 命題D.9 の番号付けと対称群 torsorの公理監査 -/

namespace SHIGURE.AxiomAudit.Part5NumberOrder

/-- 監査名前空間内で検査する命題。 -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Diagnostic.Numbering.rename,
  SHIGURE.Diagnostic.Numbering.rename_forget,
  SHIGURE.Diagnostic.Numbering.rename_entry,
  SHIGURE.Diagnostic.Numbering.rename_mul,
  SHIGURE.Diagnostic.Numbering.rename_one,
  SHIGURE.Diagnostic.Numbering.renameIso,
  SHIGURE.Diagnostic.Numbering.renameIso_hom,
  SHIGURE.Diagnostic.Numbering.renameIso_inv,
  SHIGURE.Diagnostic.Numbering.graph,
  SHIGURE.Diagnostic.Numbering.graph_fst,
  SHIGURE.Diagnostic.Numbering.graph_snd,
  SHIGURE.Diagnostic.Numbering.graph_open,
  SHIGURE.Diagnostic.Numbering.graph_closed,
  SHIGURE.Diagnostic.Numbering.point_mem_graph_iff,
  SHIGURE.Diagnostic.Numbering.clopen_partition,
  SHIGURE.Diagnostic.Numbering.graph_partition,
  SHIGURE.Diagnostic.Numbering.act,
  SHIGURE.Diagnostic.Numbering.entries_act,
  SHIGURE.Diagnostic.Numbering.shifts,
  SHIGURE.Diagnostic.Numbering.shifts_apply,
  SHIGURE.Diagnostic.Numbering.collision,
  SHIGURE.Diagnostic.Numbering.distinct,
  SHIGURE.Diagnostic.Numbering.mem_distinct,
  SHIGURE.Diagnostic.Numbering.point_mem_distinct,
  SHIGURE.Diagnostic.Numbering.isClopen_distinct,
  SHIGURE.Diagnostic.Numbering.locus,
  SHIGURE.Diagnostic.Numbering.range_locus,
  SHIGURE.Diagnostic.Numbering.closed_locus,
  SHIGURE.Diagnostic.Numbering.tuples,
  SHIGURE.Diagnostic.Numbering.forget,
  SHIGURE.Diagnostic.Numbering.entry,
  SHIGURE.Diagnostic.Numbering.entry_comp,
  SHIGURE.Diagnostic.Numbering.enumerate,
  SHIGURE.Diagnostic.Numbering.entries_bijective,
  SHIGURE.Diagnostic.Numbering.orders,
  SHIGURE.Diagnostic.Numbering.orders_apply,
  SHIGURE.Diagnostic.Numbering.surjective_forget,
  SHIGURE.Diagnostic.Numbering.power,
  SHIGURE.Diagnostic.Numbering.projection,
  SHIGURE.Diagnostic.Numbering.coordinate,
  SHIGURE.Diagnostic.Numbering.coordinate_projection,
  SHIGURE.Diagnostic.Numbering.isFinite_projection,
  SHIGURE.Diagnostic.Numbering.etale_projection,
  SHIGURE.Diagnostic.Numbering.lift,
  SHIGURE.Diagnostic.Numbering.lift_projection,
  SHIGURE.Diagnostic.Numbering.lift_coordinate,
  SHIGURE.Diagnostic.Numbering.hom_ext,
  SHIGURE.Diagnostic.Numbering.split,
  SHIGURE.Diagnostic.Numbering.torsor,
  SHIGURE.Diagnostic.Numbering.entries,
  SHIGURE.Diagnostic.Numbering.entries_injective,
  SHIGURE.Diagnostic.Numbering.tuple,
  SHIGURE.Diagnostic.Numbering.entries_tuple,
  SHIGURE.Diagnostic.Numbering.tuple_ext,
  SHIGURE.Diagnostic.Numbering.entries_ext,
  SHIGURE.Diagnostic.Numbering.tuple_test
]

end SHIGURE.AxiomAudit.Part5NumberOrder

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part5NumberOrder
