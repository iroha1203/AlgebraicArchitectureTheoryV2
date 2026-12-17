import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.Ariadne.DemandCriterion
import Formal.SHIGURE.Part4.Ariadne.DemandData
import Formal.SHIGURE.Part4.Ariadne.DemandEquation
import Formal.SHIGURE.Part4.Ariadne.DemandExample
import Formal.SHIGURE.Part4.Ariadne.DemandMaps
import Formal.SHIGURE.Part4.Ariadne.DemandPreimage
import Formal.SHIGURE.Part4.Ariadne.DemandSplit
import Formal.SHIGURE.Part4.Ariadne.DemandSupport

/-! # Kernel audit for the obstruction space of Theorem 11.8 -/

namespace SHIGURE.AxiomAudit.Part4Demand

/-- The Section 11.5 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Ariadne.Demand.available_eq,
  SHIGURE.Ariadne.Demand.repair_iff,
  SHIGURE.Ariadne.Demand.scope,
  SHIGURE.Ariadne.Demand.mem_scope,
  SHIGURE.Ariadne.Demand.slot,
  SHIGURE.Ariadne.Demand.slot_self,
  SHIGURE.Ariadne.Demand.slot_other,
  SHIGURE.Ariadne.Demand.equation,
  SHIGURE.Ariadne.Demand.projected,
  SHIGURE.Ariadne.ReferenceExample.demand_notMem_empty,
  SHIGURE.Ariadne.ReferenceExample.demand_ne_zero,
  SHIGURE.Ariadne.ReferenceExample.demand_mem_univ,
  SHIGURE.Ariadne.ReferenceExample.rightAlways,
  SHIGURE.Ariadne.ReferenceExample.demand_always,
  SHIGURE.Ariadne.Demand.D,
  SHIGURE.Ariadne.Demand.contribution,
  SHIGURE.Ariadne.Demand.O,
  SHIGURE.Ariadne.Demand.project,
  SHIGURE.Ariadne.Demand.demand,
  SHIGURE.Ariadne.Demand.B,
  SHIGURE.Ariadne.Demand.available,
  SHIGURE.Ariadne.Demand.image,
  SHIGURE.Ariadne.Demand.ker_project,
  SHIGURE.Ariadne.Demand.project_mem_iff,
  SHIGURE.Ariadne.Demand.read,
  SHIGURE.Ariadne.Demand.insertAll,
  SHIGURE.Ariadne.Demand.read_insertAll,
  SHIGURE.Ariadne.Demand.rest,
  SHIGURE.Ariadne.Demand.always_le,
  SHIGURE.Ariadne.Demand.slot_mem,
  SHIGURE.Ariadne.Demand.repair_image
]

end SHIGURE.AxiomAudit.Part4Demand

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4Demand
