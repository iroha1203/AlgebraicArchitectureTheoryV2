import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.DoubleDescent.StrictMatchingAssembly
import Formal.SHIGURE.Part4.DoubleDescent.StrictMatchingData
import Formal.SHIGURE.Part4.DoubleDescent.StrictMatchingDetection
import Formal.SHIGURE.Part4.DoubleDescent.StrictMatchingEndpoints
import Formal.SHIGURE.Part4.DoubleDescent.StrictMatchingExample
import Formal.SHIGURE.Part4.DoubleDescent.StrictMatchingPin
import Formal.SHIGURE.Part4.DoubleDescent.SumObservationCorrections
import Formal.SHIGURE.Part4.DoubleDescent.SumObservationCover
import Formal.SHIGURE.Part4.DoubleDescent.SumObservationData
import Formal.SHIGURE.Part4.DoubleDescent.SumObservationExample
import Formal.SHIGURE.Part4.DoubleDescent.SumObservationNative
import Formal.SHIGURE.Part4.DoubleDescent.SumObservationRestriction
import Formal.SHIGURE.Part4.DoubleDescent.SumObservationSupports

/-! # Kernel audit for strict matching in Section 10.5 -/

namespace SHIGURE.AxiomAudit.Part4StrictMatching

/-- The Section 10.5 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.StrictMatching.transfer,
  SHIGURE.StrictMatching.fixed_union,
  SHIGURE.StrictMatching.strict_union,
  SHIGURE.StrictMatching.Native,
  SHIGURE.StrictMatching.Tests,
  SHIGURE.StrictMatching.fixed,
  SHIGURE.StrictMatching.fixedMap,
  SHIGURE.StrictMatching.cut,
  SHIGURE.StrictMatching.cut_map,
  SHIGURE.StrictMatching.fixed_iff,
  SHIGURE.StrictMatching.fixedMap_iff,
  SHIGURE.StrictMatching.glue_piece,
  SHIGURE.StrictMatching.unique_object,
  SHIGURE.StrictMatching.glue_piece_heq,
  SHIGURE.StrictMatching.unique_glue_map,
  SHIGURE.StrictMatching.Example.original,
  SHIGURE.StrictMatching.Example.arrow,
  SHIGURE.StrictMatching.Example.prescribed,
  SHIGURE.StrictMatching.Example.contrast,
  SHIGURE.StrictMatching.Example.assemble,
  SHIGURE.StrictMatching.scopes,
  SHIGURE.StrictMatching.pin,
  SHIGURE.StrictMatching.pin_iff,
  SHIGURE.StrictMatching.pin_map_iff,
  SHIGURE.SumObservation.preserve_iff,
  SHIGURE.SumObservation.quantity_iff,
  SHIGURE.SumObservation.lost,
  SHIGURE.SumObservation.inputSupport,
  SHIGURE.SumObservation.jointSupport,
  SHIGURE.SumObservation.sorts_of_quantity,
  SHIGURE.SumObservation.together_inputs_iff,
  SHIGURE.SumObservation.together_joint_iff,
  SHIGURE.SumObservation.together_inputs_of_quantity,
  SHIGURE.SumObservation.splitPiece,
  SHIGURE.SumObservation.inputsOnly,
  SHIGURE.SumObservation.splitCover,
  SHIGURE.SumObservation.inputs_in_union,
  SHIGURE.SumObservation.not_together_split,
  SHIGURE.SumObservation.quantity_omitted,
  SHIGURE.SumObservation.observe,
  SHIGURE.SumObservation.translate,
  SHIGURE.SumObservation.preserve_iff_central,
  SHIGURE.SumObservation.projections_iff,
  SHIGURE.SumObservation.Example.contrast,
  SHIGURE.SumObservation.Name,
  SHIGURE.SumObservation.signature,
  SHIGURE.SumObservation.presentation,
  SHIGURE.SumObservation.state,
  SHIGURE.SumObservation.joint,
  SHIGURE.SumObservation.first,
  SHIGURE.SumObservation.second,
  SHIGURE.SumObservation.pair,
  SHIGURE.SumObservation.read_pair,
  SHIGURE.SumObservation.pair_read,
  SHIGURE.SumObservation.required,
  SHIGURE.SumObservation.can_read,
  SHIGURE.SumObservation.can_read_iff,
  SHIGURE.SumObservation.positions,
  SHIGURE.SumObservation.reader_iff,
  SHIGURE.SumObservation.no_split_reader,
  SHIGURE.SumObservation.read_on_piece,
  SHIGURE.SumObservation.retained_reader
]

end SHIGURE.AxiomAudit.Part4StrictMatching

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4StrictMatching
