import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part6.OccurrenceIdentity.Aliases
import Formal.SHIGURE.Part6.OccurrenceIdentity.AttributeSearch
import Formal.SHIGURE.Part6.OccurrenceIdentity.FiberCardinality
import Formal.SHIGURE.Part6.OccurrenceIdentity.FiberLabels
import Formal.SHIGURE.Part6.OccurrenceIdentity.FiniteCapacity
import Formal.SHIGURE.Part6.OccurrenceIdentity.FourCodes
import Formal.SHIGURE.Part6.OccurrenceIdentity.FourMinima
import Formal.SHIGURE.Part6.OccurrenceIdentity.FourOccurrences
import Formal.SHIGURE.Part6.OccurrenceIdentity.InitialSearch
import Formal.SHIGURE.Part6.OccurrenceIdentity.JointTradeoff
import Formal.SHIGURE.Part6.OccurrenceIdentity.OptimalAttributes
import Formal.SHIGURE.Part6.OccurrenceIdentity.OptimalTuples
import Formal.SHIGURE.Part6.OccurrenceIdentity.ProductReadings
import Formal.SHIGURE.Part6.OccurrenceIdentity.TradeoffSearch
import Formal.SHIGURE.Part6.OccurrenceIdentity.Undominated

/-! # Kernel audit for minimal auxiliary attributes (§§17.3–17.4) -/

namespace SHIGURE.AxiomAudit.Part6AuxiliaryAttributes

/-- The request in Example 17.12 rules out every sound family preserving the initial reading. -/
theorem check_request :
    ¬ ∃ θ, (Occurrence.FourOccurrences.records true).vocabulary.Sound
      (Occurrence.FourOccurrences.records true).system θ ∧
      θ ≤ fun s => Setoid.ker (Occurrence.FourOccurrences.initial s) :=
  Occurrence.FourOccurrences.no_sound_preserving_initial

#shigure_assert_standard_axioms_of [
  SHIGURE.Occurrence.Aliases.Kind,
  SHIGURE.Occurrence.Aliases.sig,
  SHIGURE.Occurrence.Aliases.model,
  SHIGURE.Occurrence.Aliases.records,
  SHIGURE.Occurrence.Aliases.alias_rows,
  SHIGURE.Occurrence.Aliases.outputs_related,
  SHIGURE.Occurrence.Aliases.measure,
  SHIGURE.Occurrence.Aliases.measure_agreement,
  SHIGURE.Occurrence.Aliases.aliases_sound,
  SHIGURE.Occurrence.Aliases.separated_of_preserves_quantity,
  SHIGURE.Occurrence.Aliases.transformation,
  SHIGURE.Occurrence.Aliases.separated_of_le_agreement,
  SHIGURE.Occurrence.Aliases.name,
  SHIGURE.Occurrence.Aliases.tag,
  SHIGURE.Occurrence.Aliases.attribute_ne,
  SHIGURE.Occurrence.Aliases.name_fails,
  SHIGURE.Occurrence.Aliases.tagged_injective,
  SHIGURE.Occurrence.Aliases.tagged_sound,
  SHIGURE.Occurrence.Aliases.tagged_separates,
  SHIGURE.Occurrence.Enumeration.sizes,
  SHIGURE.Occurrence.Enumeration.codes,
  SHIGURE.Occurrence.Enumeration.sizes_eq,
  SHIGURE.Occurrence.Enumeration.compareSizes,
  SHIGURE.Occurrence.Enumeration.codes_sound,
  SHIGURE.Occurrence.Enumeration.minimalFamilies,
  SHIGURE.Occurrence.Enumeration.mem_minimalFamilies,
  SHIGURE.Occurrence.Enumeration.exists_minimal_le,
  SHIGURE.Occurrence.Enumeration.cheapest,
  SHIGURE.Occurrence.Enumeration.mem_cheapest,
  SHIGURE.Occurrence.Enumeration.exists_cheapest,
  SHIGURE.Occurrence.FiberClasses,
  SHIGURE.Occurrence.capacity,
  SHIGURE.Occurrence.capacity_empty,
  SHIGURE.Occurrence.fiber_le_capacity,
  SHIGURE.Occurrence.capacity_le,
  SHIGURE.Occurrence.fiberEmbedding,
  SHIGURE.Occurrence.attributeCode,
  SHIGURE.Occurrence.code_in_fiber,
  SHIGURE.Occurrence.joint_attributeCode,
  SHIGURE.Occurrence.joint_attributeCode_eq,
  SHIGURE.Occurrence.fiberReps,
  SHIGURE.Occurrence.fiberIndex,
  SHIGURE.Occurrence.reading_of_mem_fiberReps,
  SHIGURE.Occurrence.fiberReps_get_reading,
  SHIGURE.Occurrence.fiberReps_get_injective,
  SHIGURE.Occurrence.exists_mem_fiberReps,
  SHIGURE.Occurrence.fiberIndex_lt,
  SHIGURE.Occurrence.fiberIndex_eq_get_iff,
  SHIGURE.Occurrence.fiberIndex_eq_iff,
  SHIGURE.Occurrence.finiteCapacity,
  SHIGURE.Occurrence.length_le_finiteCapacity,
  SHIGURE.Occurrence.finiteCode,
  SHIGURE.Occurrence.joint_finiteCode,
  SHIGURE.Occurrence.length_le_fiber,
  SHIGURE.Occurrence.finiteCapacity_le,
  SHIGURE.Occurrence.finiteCapacity_eq,
  SHIGURE.Occurrence.FourOccurrences.table,
  SHIGURE.Occurrence.FourOccurrences.computed_sizes,
  SHIGURE.Occurrence.FourOccurrences.computed_codes,
  SHIGURE.Occurrence.FourOccurrences.capacity_eq_two,
  SHIGURE.Occurrence.FourOccurrences.evaluation_minimum,
  SHIGURE.Occurrence.FourOccurrences.injective_on_zero,
  SHIGURE.Occurrence.FourOccurrences.three_le_of_sound,
  SHIGURE.Occurrence.FourOccurrences.sound_minimum_three,
  SHIGURE.Occurrence.FourOccurrences.request_le_intersection,
  SHIGURE.Occurrence.FourOccurrences.closure_a_c,
  SHIGURE.Occurrence.FourOccurrences.no_sound_preserving_initial,
  SHIGURE.Occurrence.FourOccurrences.Point,
  SHIGURE.Occurrence.FourOccurrences.states,
  SHIGURE.Occurrence.FourOccurrences.records,
  SHIGURE.Occurrence.FourOccurrences.initial,
  SHIGURE.Occurrence.FourOccurrences.two,
  SHIGURE.Occurrence.FourOccurrences.three,
  SHIGURE.Occurrence.FourOccurrences.invariant,
  SHIGURE.Occurrence.FourOccurrences.agreement_iff,
  SHIGURE.Occurrence.FourOccurrences.separates,
  SHIGURE.Occurrence.FourOccurrences.not_constant,
  SHIGURE.Occurrence.FourOccurrences.three_injective,
  SHIGURE.Occurrence.FourOccurrences.sound,
  SHIGURE.Occurrence.FourOccurrences.not_two,
  SHIGURE.Occurrence.Enumeration.initialMismatch,
  SHIGURE.Occurrence.Enumeration.initialMismatch_none_iff,
  SHIGURE.Occurrence.Enumeration.initialMismatch_some,
  SHIGURE.Occurrence.Enumeration.eligible,
  SHIGURE.Occurrence.Enumeration.mem_eligible,
  SHIGURE.Occurrence.Enumeration.eligible_iff,
  SHIGURE.Occurrence.Enumeration.eligible_empty_iff,
  SHIGURE.Occurrence.Enumeration.initialReport,
  SHIGURE.Occurrence.Enumeration.mem_initialReport,
  SHIGURE.Occurrence.Enumeration.initialReport_none_iff,
  SHIGURE.Occurrence.Enumeration.initialReport_some,
  SHIGURE.Occurrence.Enumeration.no_eligible_iff,
  SHIGURE.Occurrence.Enumeration.no_soundProduct_iff,
  SHIGURE.Occurrence.JointTradeoff.signature,
  SHIGURE.Occurrence.JointTradeoff.records,
  SHIGURE.Occurrence.JointTradeoff.vocabulary,
  SHIGURE.Occurrence.JointTradeoff.initial,
  SHIGURE.Occurrence.JointTradeoff.soundProduct_iff,
  SHIGURE.Occurrence.JointTradeoff.exists_soundProduct_one_two,
  SHIGURE.Occurrence.JointTradeoff.individual_minimum,
  SHIGURE.Occurrence.JointTradeoff.not_joint_minimum,
  SHIGURE.Occurrence.Vocabulary.Separates.lower,
  SHIGURE.Occurrence.separating_minimum,
  SHIGURE.Occurrence.realized_lower,
  SHIGURE.Occurrence.sound_minimum,
  SHIGURE.Occurrence.soundProduct_iff_realizable,
  SHIGURE.Occurrence.Enumeration.realizes_sizes,
  SHIGURE.Occurrence.Enumeration.minimal_below,
  SHIGURE.Occurrence.Enumeration.minimal_global,
  SHIGURE.Occurrence.Enumeration.sizes_complete,
  SHIGURE.Occurrence.Enumeration.cheapest_global,
  SHIGURE.Occurrence.joint,
  SHIGURE.Occurrence.joint_iff,
  SHIGURE.Occurrence.products,
  SHIGURE.Occurrence.products_iff,
  SHIGURE.Occurrence.Vocabulary.Separates,
  SHIGURE.Occurrence.Vocabulary.SoundProduct,
  SHIGURE.Occurrence.Vocabulary.separates_iff,
  SHIGURE.Occurrence.Vocabulary.soundProduct_iff,
  SHIGURE.Occurrence.Vocabulary.SoundProduct.bounds,
  SHIGURE.Occurrence.Vocabulary.SoundProduct.separates,
  SHIGURE.Occurrence.JointTradeoff.enumeration,
  SHIGURE.Occurrence.JointTradeoff.inspection,
  SHIGURE.Occurrence.JointTradeoff.collapse,
  SHIGURE.Occurrence.JointTradeoff.sizes_collapse,
  SHIGURE.Occurrence.JointTradeoff.collapse_eligible,
  SHIGURE.Occurrence.JointTradeoff.collapse_mem_minimalFamilies,
  SHIGURE.Occurrence.JointTradeoff.mem_cheapest_iff_sizes,
  SHIGURE.Occurrence.JointTradeoff.collapse_mem_cheapest_iff,
  SHIGURE.Occurrence.undominated,
  SHIGURE.Occurrence.mem_undominated,
  SHIGURE.Occurrence.mem_undominated_iff_minimalFor,
  SHIGURE.Occurrence.exists_undominated_le,
  SHIGURE.Occurrence.exists_undominated
]

end SHIGURE.AxiomAudit.Part6AuxiliaryAttributes

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part6AuxiliaryAttributes
