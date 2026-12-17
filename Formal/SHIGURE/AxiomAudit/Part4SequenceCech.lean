import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.DeformationsObstructions.SequenceCechIso
import Formal.SHIGURE.Part4.DeformationsObstructions.SequenceCechResult
import Formal.SHIGURE.Part4.DeformationsObstructions.SequenceCechTest
import Formal.SHIGURE.Part4.DeformationsObstructions.SequenceCechValue
import Formal.SHIGURE.Part4.DeformationsObstructions.SequenceChoices
import Formal.SHIGURE.Part4.DeformationsObstructions.SequenceCochain
import Formal.SHIGURE.Part4.DeformationsObstructions.SequenceCochainTest
import Formal.SHIGURE.Part4.DeformationsObstructions.SequenceCode
import Formal.SHIGURE.Part4.DeformationsObstructions.SequenceDiagram
import Formal.SHIGURE.Part4.DeformationsObstructions.SequenceDiagramTest
import Formal.SHIGURE.Part4.DeformationsObstructions.SequenceExact
import Formal.SHIGURE.Part4.DeformationsObstructions.SequenceGlobal
import Formal.SHIGURE.Part4.DeformationsObstructions.SequenceGlue
import Formal.SHIGURE.Part4.DeformationsObstructions.SequenceImage
import Formal.SHIGURE.Part4.DeformationsObstructions.SequenceIntegral
import Formal.SHIGURE.Part4.DeformationsObstructions.SequenceNames
import Formal.SHIGURE.Part4.DeformationsObstructions.SequencePrimitive
import Formal.SHIGURE.Part4.DeformationsObstructions.SequenceRegion
import Formal.SHIGURE.Part4.DeformationsObstructions.SequenceRegionEq
import Formal.SHIGURE.Part4.DeformationsObstructions.SequenceStrict

/-! # Kernel audit for the Čech class in Example 12.8 -/

namespace SHIGURE.AxiomAudit.Part4SequenceCech

/-- The Section 12.4 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Alternating.evaluate_bijective,
  SHIGURE.Alternating.cechIso,
  SHIGURE.Alternating.cech_class,
  SHIGURE.Alternating.specified_value,
  SHIGURE.Alternating.specified_ne,
  SHIGURE.Alternating.specified_order,
  SHIGURE.Alternating.incompatible,
  SHIGURE.Alternating.Test.triple_zero,
  SHIGURE.Alternating.Test.twice_ne,
  SHIGURE.Alternating.Test.no_solution,
  SHIGURE.Alternating.class_iff,
  SHIGURE.Alternating.evaluate,
  SHIGURE.Alternating.evaluate_class,
  SHIGURE.Alternating.evaluate_add,
  SHIGURE.Alternating.choices,
  SHIGURE.Alternating.actual_gap,
  SHIGURE.Alternating.unique_edge,
  SHIGURE.Alternating.closed,
  SHIGURE.Alternating.onEdge,
  SHIGURE.Alternating.readEdge,
  SHIGURE.Alternating.read_apply,
  SHIGURE.Alternating.Test.zero_projects,
  SHIGURE.Alternating.Test.nonzero_projects,
  SHIGURE.Alternating.contains_three,
  SHIGURE.Alternating.contains_two,
  SHIGURE.Alternating.code,
  SHIGURE.Alternating.codeNeZero,
  SHIGURE.Alternating.code_dvd,
  SHIGURE.Alternating.Coord,
  SHIGURE.Alternating.coeff,
  SHIGURE.Alternating.solutions,
  SHIGURE.Alternating.local_exists,
  SHIGURE.Alternating.lifts,
  SHIGURE.Alternating.Test.available,
  SHIGURE.Alternating.Test.mismatch,
  SHIGURE.Alternating.exact_iff,
  SHIGURE.Alternating.globalCut,
  SHIGURE.Alternating.global_nat,
  SHIGURE.Alternating.castAt,
  SHIGURE.Alternating.cast_injective,
  SHIGURE.Alternating.reflect,
  SHIGURE.Alternating.faces,
  SHIGURE.Alternating.common,
  SHIGURE.Alternating.glue_entry,
  SHIGURE.Alternating.later_zero,
  SHIGURE.Alternating.dyadic_value,
  SHIGURE.Alternating.integral,
  SHIGURE.Alternating.code_first,
  SHIGURE.Alternating.code_second,
  SHIGURE.Alternating.code_edge,
  SHIGURE.Alternating.realizes,
  SHIGURE.Alternating.U,
  SHIGURE.Alternating.whole_eq,
  SHIGURE.Alternating.edge,
  SHIGURE.Alternating.intersection,
  SHIGURE.Alternating.bottom,
  SHIGURE.Alternating.inhabited,
  SHIGURE.Alternating.domain_code,
  SHIGURE.Alternating.coord_localization,
  SHIGURE.Alternating.recover_integral,
  SHIGURE.Alternating.strict,
  SHIGURE.Alternating.global_iff
]

end SHIGURE.AxiomAudit.Part4SequenceCech

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4SequenceCech
