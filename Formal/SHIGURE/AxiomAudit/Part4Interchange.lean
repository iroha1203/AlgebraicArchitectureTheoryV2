import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.DoubleDescent.InterchangeConditions
import Formal.SHIGURE.Part4.DoubleDescent.InterchangeDouble
import Formal.SHIGURE.Part4.DoubleDescent.InterchangeExample
import Formal.SHIGURE.Part4.DoubleDescent.InterchangeGrid
import Formal.SHIGURE.Part4.DoubleDescent.InterchangeIterate
import Formal.SHIGURE.Part4.DoubleDescent.InterchangeOrders
import Formal.SHIGURE.Part4.DoubleDescent.InterchangePack
import Formal.SHIGURE.Part4.DoubleDescent.InterchangeTranspose
import Formal.SHIGURE.Part4.DoubleDescent.InterchangeUnitExample

/-! # Kernel audit for the two orders of transition data in Theorem 10.6 -/

namespace SHIGURE.AxiomAudit.Part4Interchange

/-- The Section 10.3 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Transition.Grid.both,
  SHIGURE.Transition.Grid.Checked,
  SHIGURE.Transition.Grid.Rows,
  SHIGURE.Transition.Grid.read,
  SHIGURE.Transition.Grid.remaining,
  SHIGURE.Transition.Grid.Iterated,
  SHIGURE.Transition.Grid.pack,
  SHIGURE.Transition.Grid.unpack,
  SHIGURE.Transition.Grid.pack_unpack,
  SHIGURE.Transition.Grid.unpack_pack,
  SHIGURE.Transition.Grid.Double,
  SHIGURE.Transition.Grid.Map,
  SHIGURE.Transition.Grid.map_ext,
  SHIGURE.Transition.Grid.category,
  SHIGURE.Transition.Grid.horizontal,
  SHIGURE.Transition.Grid.vertical,
  SHIGURE.Transition.Grid.lift,
  SHIGURE.Transition.Grid.lift_hom,
  SHIGURE.Transition.Grid.Example.labels,
  SHIGURE.Transition.Grid.Example.compare,
  SHIGURE.Transition.Grid.Example.contrast,
  SHIGURE.Transition.Grid,
  SHIGURE.Transition.Grid.transpose,
  SHIGURE.Transition.Grid.transpose_transpose,
  SHIGURE.Transition.Grid.Mixed,
  SHIGURE.Transition.Grid.mixed_iff,
  SHIGURE.Transition.Grid.iterate,
  SHIGURE.Transition.Grid.iterate_obj,
  SHIGURE.Transition.Grid.iterate_iso,
  SHIGURE.Transition.Grid.iterate_map,
  SHIGURE.Transition.Grid.iterate_isEquivalence,
  SHIGURE.Transition.Grid.switchAxes,
  SHIGURE.Transition.Grid.switchEquivalence,
  SHIGURE.Transition.Grid.second,
  SHIGURE.Transition.Grid.exchange,
  SHIGURE.Transition.Grid.exchange_obj,
  SHIGURE.Transition.Grid.exchange_map,
  SHIGURE.Transition.Grid.group,
  SHIGURE.Transition.Grid.group_map,
  SHIGURE.Transition.Grid.ungroup,
  SHIGURE.Transition.Grid.ungroup_map,
  SHIGURE.Transition.Grid.first,
  SHIGURE.Transition.Grid.mixed_transpose,
  SHIGURE.Transition.Grid.mixed_iff_transpose,
  SHIGURE.Transition.Grid.swap,
  SHIGURE.Transition.Grid.swap_obj,
  SHIGURE.Transition.Grid.swap_θ,
  SHIGURE.Transition.Grid.swap_η,
  SHIGURE.Transition.Grid.swap_map_app,
  SHIGURE.Transition.Grid.swap_horizontal,
  SHIGURE.Transition.Grid.swap_vertical,
  SHIGURE.Transition.Grid.swap_comp_swap,
  SHIGURE.Transition.Grid.swap_isEquivalence,
  SHIGURE.Transition.Grid.UnitExample.diagonal,
  SHIGURE.Transition.Grid.UnitExample.unit,
  SHIGURE.Transition.Grid.UnitExample.pair,
  SHIGURE.Transition.Grid.UnitExample.row,
  SHIGURE.Transition.Grid.UnitExample.distinguish,
  SHIGURE.Transition.Grid.UnitExample.chart,
  SHIGURE.Transition.Grid.UnitExample.collapse,
  SHIGURE.Transition.Grid.UnitExample.preserves
]

end SHIGURE.AxiomAudit.Part4Interchange

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4Interchange
