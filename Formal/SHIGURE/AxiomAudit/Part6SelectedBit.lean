import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part6.RepairObservation.Selected.Adaptive
import Formal.SHIGURE.Part6.RepairObservation.Selected.Costs
import Formal.SHIGURE.Part6.RepairObservation.Selected.Examples
import Formal.SHIGURE.Part6.RepairObservation.Selected.Law
import Formal.SHIGURE.Part6.RepairObservation.Selected.Minimum
import Formal.SHIGURE.Part6.RepairObservation.Selected.Primitive
import Formal.SHIGURE.Part6.RepairObservation.Selected.Queries
import Formal.SHIGURE.Part6.RepairObservation.Selected.Static
import Formal.SHIGURE.Part6.RepairObservation.Selected.Weight
import Formal.SHIGURE.Part6.RepairObservation.Selected.Weighted

/-! # Kernel audit for the primitive selected bit and its optimal costs -/

namespace SHIGURE.AxiomAudit.Part6SelectedBit

/-- Proposition 21.16. Exact adaptive and nonadaptive query counts. -/
theorem check_selected {m : ℕ} (hm : 2 ≤ m) :
    Query.Decision.adaptiveCount (Query.Selected.read (m := m)) Query.Selected.valid = 2 ∧
    Query.Decision.staticCount (Query.Selected.read (m := m)) Query.Selected.valid = ↑(m + 1) :=
  ⟨Query.Selected.adaptive_eq hm, Query.Selected.static_eq hm⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Query.Selected.strategy,
  SHIGURE.Query.Selected.strategy_runs,
  SHIGURE.Query.Selected.correct_strategy,
  SHIGURE.Query.Selected.execute_strategy,
  SHIGURE.Query.Selected.run_forces,
  SHIGURE.Query.Selected.run_length,
  SHIGURE.Query.Selected.adaptive_eq,
  SHIGURE.Query.Selected.schedule_nodup,
  SHIGURE.Query.Selected.schedule_toFinset,
  SHIGURE.Query.Selected.schedule_charge,
  SHIGURE.Query.Selected.static_cost,
  SHIGURE.Query.Selected.weighted_gap,
  SHIGURE.Query.Selected.Examples.first,
  SHIGURE.Query.Selected.Examples.second,
  SHIGURE.Query.Selected.Examples.repair_pair,
  SHIGURE.Query.Selected.Examples.validity_pair,
  SHIGURE.Query.Selected.Examples.adaptive_pair,
  SHIGURE.Query.Selected.Examples.static_pair,
  SHIGURE.Query.Selected.Examples.two_bits,
  SHIGURE.Query.Selected.Examples.one_bit,
  SHIGURE.Query.Selected.selectorTerm,
  SHIGURE.Query.Selected.selectedTerm,
  SHIGURE.Query.Selected.zeroTerm,
  SHIGURE.Query.Selected.equation,
  SHIGURE.Query.Selected.theory,
  SHIGURE.Query.Selected.selectedTerm_value,
  SHIGURE.Query.Selected.equation_iff,
  SHIGURE.Query.Selected.theory_iff,
  SHIGURE.Query.Selected.Repairs,
  SHIGURE.Query.Selected.subsingletonRepairs,
  SHIGURE.Query.Selected.repairs_iff,
  SHIGURE.Query.Selected.empty_repairs_iff,
  SHIGURE.Query.Selected.exact_worst_count,
  SHIGURE.Query.Selected.attained,
  SHIGURE.Query.Selected.query_counts,
  SHIGURE.Query.Selected.different_second_query,
  SHIGURE.Query.Selected.Bit,
  SHIGURE.Query.Selected.Input,
  SHIGURE.Query.Selected.SortName,
  SHIGURE.Query.Selected.Symbol,
  SHIGURE.Query.Selected.signature,
  SHIGURE.Query.Selected.noPartial,
  SHIGURE.Query.Selected.operations,
  SHIGURE.Query.Selected.realize,
  SHIGURE.Query.Selected.selector,
  SHIGURE.Query.Selected.named,
  SHIGURE.Query.Selected.lookup,
  SHIGURE.Query.Selected.realize_input,
  SHIGURE.Query.Selected.realizes_all,
  SHIGURE.Query.Selected.Question,
  SHIGURE.Query.Selected.Reply,
  SHIGURE.Query.Selected.read,
  SHIGURE.Query.Selected.read_index,
  SHIGURE.Query.Selected.read_bit,
  SHIGURE.Query.Selected.valid,
  SHIGURE.Query.Selected.valid_iff,
  SHIGURE.Query.Selected.zeroTest,
  SHIGURE.Query.Selected.valid_decide,
  SHIGURE.Query.Selected.base,
  SHIGURE.Query.Selected.changedBit,
  SHIGURE.Query.Selected.changedIndex,
  SHIGURE.Query.Selected.exists_other,
  SHIGURE.Query.Selected.forced_pair,
  SHIGURE.Query.Selected.observe_injective,
  SHIGURE.Query.Selected.selects_iff_all,
  SHIGURE.Query.Selected.selects_finset_iff,
  SHIGURE.Query.Selected.schedule,
  SHIGURE.Query.Selected.testBit,
  SHIGURE.Query.Selected.finish,
  SHIGURE.Query.Selected.finish_record,
  SHIGURE.Query.Selected.correct_schedule,
  SHIGURE.Query.Selected.schedule_length,
  SHIGURE.Query.Selected.card_questions,
  SHIGURE.Query.Selected.static_eq,
  SHIGURE.Query.Selected.charge,
  SHIGURE.Query.Selected.peak,
  SHIGURE.Query.Selected.le_peak,
  SHIGURE.Query.Selected.peak_attained,
  SHIGURE.Query.Selected.peak_lt_sum,
  SHIGURE.Query.Selected.pair_price,
  SHIGURE.Query.Selected.run_price,
  SHIGURE.Query.Selected.full_price,
  SHIGURE.Query.Selected.strategy_cost_le,
  SHIGURE.Query.Selected.cost_forced,
  SHIGURE.Query.Selected.strategy_cost,
  SHIGURE.Query.Selected.adaptive_cost
]

end SHIGURE.AxiomAudit.Part6SelectedBit

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part6SelectedBit
