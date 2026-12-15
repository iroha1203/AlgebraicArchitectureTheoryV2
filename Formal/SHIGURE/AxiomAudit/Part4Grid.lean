import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.HomologicalFoundations.GridAlternating
import Formal.SHIGURE.Part4.HomologicalFoundations.GridBasic
import Formal.SHIGURE.Part4.HomologicalFoundations.GridCompare
import Formal.SHIGURE.Part4.HomologicalFoundations.GridComparisonD
import Formal.SHIGURE.Part4.HomologicalFoundations.GridExact
import Formal.SHIGURE.Part4.HomologicalFoundations.GridExamples
import Formal.SHIGURE.Part4.HomologicalFoundations.GridIso
import Formal.SHIGURE.Part4.HomologicalFoundations.GridMap
import Formal.SHIGURE.Part4.HomologicalFoundations.GridResolution
import Formal.SHIGURE.Part4.HomologicalFoundations.GridShort
import Formal.SHIGURE.Part4.HomologicalFoundations.GridSingle
import Formal.SHIGURE.Part4.HomologicalFoundations.GridTotal

/-! # Kernel audit for the short exact sequence of total complexes in C.1 -/

namespace SHIGURE.AxiomAudit.Part4Grid

/-- The C.1 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Transitivity.Grid.alternating,
  SHIGURE.Transitivity.Grid.alternating_obj_cell,
  SHIGURE.Transitivity.Grid.alternating_map_f_f,
  SHIGURE.Transitivity.Grid.alternating_obj_h,
  SHIGURE.Transitivity.Grid.alternating_obj_v,
  SHIGURE.Transitivity.Grid,
  SHIGURE.Transitivity.Grid.cell,
  SHIGURE.Transitivity.Grid.h,
  SHIGURE.Transitivity.Grid.v,
  SHIGURE.Transitivity.Grid.hh,
  SHIGURE.Transitivity.Grid.vv,
  SHIGURE.Transitivity.Grid.hv,
  SHIGURE.Transitivity.Grid.diagonal,
  SHIGURE.Transitivity.Grid.singleLinear,
  SHIGURE.Transitivity.Grid.compare,
  SHIGURE.Transitivity.Grid.ι_compare,
  SHIGURE.Transitivity.Grid.collect,
  SHIGURE.Transitivity.Grid.collect_apply,
  SHIGURE.Transitivity.Grid.collect_single,
  SHIGURE.Transitivity.Grid.coordinate,
  SHIGURE.Transitivity.Grid.collect_compare_apply,
  SHIGURE.Transitivity.Grid.compareIso,
  SHIGURE.Transitivity.Grid.compare_horizontal,
  SHIGURE.Transitivity.Grid.compare_vertical,
  SHIGURE.Transitivity.Grid.onDiagonal_injective,
  SHIGURE.Transitivity.Grid.diagonal_lift,
  SHIGURE.Transitivity.Grid.onDiagonal_surjective,
  SHIGURE.Transitivity.Grid.onDiagonal_exact,
  SHIGURE.Transitivity.Grid.total_separates,
  SHIGURE.Transitivity.total_projection_separates,
  SHIGURE.Transitivity.Grid.compare_d,
  SHIGURE.Transitivity.Grid.totalIso,
  SHIGURE.Transitivity.Grid.totalIso_ι,
  SHIGURE.Transitivity.Grid.component,
  SHIGURE.Transitivity.Grid.component_h,
  SHIGURE.Transitivity.Grid.component_v,
  SHIGURE.Transitivity.Grid.onDiagonal,
  SHIGURE.Transitivity.Grid.onDiagonal_apply,
  SHIGURE.Transitivity.Grid.onDiagonal_d,
  SHIGURE.Transitivity.Grid.totalMap,
  SHIGURE.Transitivity.Grid.totalMap_f,
  SHIGURE.Transitivity.Grid.totalFunctor,
  SHIGURE.Transitivity.alternating_exact,
  SHIGURE.Transitivity.totalSequence,
  SHIGURE.Transitivity.totalSequence_shortExact,
  SHIGURE.Transitivity.Grid.totalMap_zero,
  SHIGURE.Transitivity.Grid.sequence,
  SHIGURE.Transitivity.Grid.sequence_shortExact,
  SHIGURE.Transitivity.Grid.single,
  SHIGURE.Transitivity.Grid.single_same,
  SHIGURE.Transitivity.Grid.single_other,
  SHIGURE.Transitivity.Grid.onDiagonal_single,
  SHIGURE.Transitivity.Grid.differential,
  SHIGURE.Transitivity.Grid.differential_apply,
  SHIGURE.Transitivity.Grid.differential_sq,
  SHIGURE.Transitivity.Grid.total,
  SHIGURE.Transitivity.Grid.total_d
]

end SHIGURE.AxiomAudit.Part4Grid

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4Grid
