import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part6.ObservationSufficiency.Connections.Action
import Formal.SHIGURE.Part6.ObservationSufficiency.Connections.Admission
import Formal.SHIGURE.Part6.ObservationSufficiency.Connections.Cocycles
import Formal.SHIGURE.Part6.ObservationSufficiency.Connections.Coherence
import Formal.SHIGURE.Part6.ObservationSufficiency.Connections.Comparison
import Formal.SHIGURE.Part6.ObservationSufficiency.Connections.Descent
import Formal.SHIGURE.Part6.ObservationSufficiency.Connections.Evaluation
import Formal.SHIGURE.Part6.ObservationSufficiency.Connections.Examples
import Formal.SHIGURE.Part6.ObservationSufficiency.Connections.FiberComparison
import Formal.SHIGURE.Part6.ObservationSufficiency.Connections.Fixed
import Formal.SHIGURE.Part6.ObservationSufficiency.Connections.FixedClass
import Formal.SHIGURE.Part6.ObservationSufficiency.Connections.Gluing
import Formal.SHIGURE.Part6.ObservationSufficiency.Connections.Lifts
import Formal.SHIGURE.Part6.ObservationSufficiency.Connections.MarkedChoice
import Formal.SHIGURE.Part6.ObservationSufficiency.Connections.Markings
import Formal.SHIGURE.Part6.ObservationSufficiency.Connections.Periods
import Formal.SHIGURE.Part6.ObservationSufficiency.Connections.Plane
import Formal.SHIGURE.Part6.ObservationSufficiency.Connections.Restriction
import Formal.SHIGURE.Part6.ObservationSufficiency.Connections.Section
import Formal.SHIGURE.Part6.ObservationSufficiency.Connections.Sections
import Formal.SHIGURE.Part6.ObservationSufficiency.Connections.Solutions
import Formal.SHIGURE.Part6.ObservationSufficiency.Connections.Splitting
import Formal.SHIGURE.Part6.ObservationSufficiency.Connections.Stabilizer
import Formal.SHIGURE.Part6.ObservationSufficiency.Connections.Torsor

/-! # Kernel audit for descent, sections, admissible lifts and periods -/

namespace SHIGURE.AxiomAudit.Part6SolutionConnections

/-- Section 20.5. All pointwise lifts can exist without a coherent lifting. -/
theorem check_lifts :
    Nonempty (SolutionFamily.Lifts.Choice Transport.Lifting.Four.reduce ⊤ ⊤) ∧
      ¬ ∃ s : SolutionFamily.Lifts.Choice Transport.Lifting.Four.reduce ⊤ ⊤,
        SolutionFamily.Lifts.Coherent s :=
  ⟨⟨SolutionFamily.Lifts.Examples.pointwise⟩, SolutionFamily.Lifts.Examples.no_coherent⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.SolutionFamily.Lifts.enlarge,
  SHIGURE.SolutionFamily.Lifts.enlarge_local,
  SHIGURE.SolutionFamily.Lifts.failure,
  SHIGURE.SolutionFamily.Lifts.effective_enlarge,
  SHIGURE.SolutionFamily.Lifts.enlarge_localValues_pair,
  SHIGURE.SolutionFamily.admitted,
  SHIGURE.SolutionFamily.admittedGluing,
  SHIGURE.SolutionFamily.admittedStrict,
  SHIGURE.SolutionFamily.assembled,
  SHIGURE.SolutionFamily.admitted_map,
  SHIGURE.SolutionFamily.Sections.restrict,
  SHIGURE.SolutionFamily.Sections.restrict_fst,
  SHIGURE.SolutionFamily.Sections.restrictIso,
  SHIGURE.SolutionFamily.Sections.restrictIso_fst,
  SHIGURE.SolutionFamily.Sections.overlap,
  SHIGURE.SolutionFamily.Sections.overlap_apply,
  SHIGURE.SolutionFamily.Sections.cocycle_iff,
  SHIGURE.SolutionFamily.Lifts.asSection,
  SHIGURE.SolutionFamily.Lifts.composite,
  SHIGURE.SolutionFamily.Lifts.defect_difference,
  SHIGURE.SolutionFamily.Lifts.defect_iff,
  SHIGURE.SolutionFamily.Lifts.splitting_iff,
  SHIGURE.SolutionFamily.Declarations.contexts,
  SHIGURE.SolutionFamily.Declarations.pieces,
  SHIGURE.SolutionFamily.Declarations.cocycle,
  SHIGURE.SolutionFamily.Declarations.overlap,
  SHIGURE.SolutionFamily.Declarations.gluing,
  SHIGURE.SolutionFamily.Declarations.gluing_piece,
  SHIGURE.SolutionFamily.Declarations.gluing_map,
  SHIGURE.SolutionFamily.Restriction,
  SHIGURE.SolutionFamily.Restriction.records,
  SHIGURE.SolutionFamily.Restriction.models,
  SHIGURE.SolutionFamily.Restriction.endpoint,
  SHIGURE.SolutionFamily.Restriction.mark,
  SHIGURE.SolutionFamily.Restriction.values,
  SHIGURE.SolutionFamily.Restriction.allowed,
  SHIGURE.SolutionFamily.Restriction.read,
  SHIGURE.SolutionFamily.Restriction.marked,
  SHIGURE.SolutionFamily.Restriction.square,
  SHIGURE.SolutionFamily.Restriction.solutions,
  SHIGURE.SolutionFamily.Restriction.solutions_obj,
  SHIGURE.SolutionFamily.Restriction.solutions_map,
  SHIGURE.SolutionFamily.Restriction.LocalValues,
  SHIGURE.SolutionFamily.Restriction.valueEquiv,
  SHIGURE.SolutionFamily.Restriction.value_test,
  SHIGURE.SolutionFamily.Restriction.localValues_iff,
  SHIGURE.SolutionFamily.Restriction.effective,
  SHIGURE.SolutionFamily.Restriction.gluing,
  SHIGURE.SolutionFamily.Restriction.comparisons,
  SHIGURE.SolutionFamily.Lifts.Examples.product,
  SHIGURE.SolutionFamily.Lifts.Examples.product_coherent,
  SHIGURE.SolutionFamily.Lifts.Examples.productFunctor,
  SHIGURE.SolutionFamily.Lifts.Examples.pointwise,
  SHIGURE.SolutionFamily.Lifts.Examples.no_coherent,
  SHIGURE.SolutionFamily.Lifts.Examples.no_functor,
  SHIGURE.SolutionFamily.Lifts.Examples.visible,
  SHIGURE.SolutionFamily.Lifts.Examples.empty,
  SHIGURE.SolutionFamily.Sections.compareFiber,
  SHIGURE.SolutionFamily.Sections.compareFiber_fst,
  SHIGURE.SolutionFamily.Sections.compareFiber_iso,
  SHIGURE.SolutionFamily.Sections.compareFiber_map,
  SHIGURE.SolutionFamily.Sections.preimage_condition,
  SHIGURE.SolutionFamily.Sections.compareFiber_equivalence,
  SHIGURE.SolutionFamily.FixedDescent.restrict,
  SHIGURE.SolutionFamily.FixedDescent.fixed_mark,
  SHIGURE.SolutionFamily.FixedDescent.effective,
  SHIGURE.SolutionFamily.FixedDescent.square,
  SHIGURE.SolutionFamily.FixedDescent.comparison,
  SHIGURE.SolutionFamily.Sections.single_splits,
  SHIGURE.SolutionFamily.Sections.single_connected,
  SHIGURE.SolutionFamily.Sections.four_fixed,
  SHIGURE.SolutionFamily.Sections.four_no_section,
  SHIGURE.SolutionFamily.Restriction.strictGluing,
  SHIGURE.SolutionFamily.Restriction.twoGluing,
  SHIGURE.SolutionFamily.Restriction.glue,
  SHIGURE.SolutionFamily.Restriction.glue_comparison,
  SHIGURE.SolutionFamily.Restriction.byOrder,
  SHIGURE.SolutionFamily.Restriction.byOrder_record,
  SHIGURE.SolutionFamily.Restriction.exchange,
  SHIGURE.SolutionFamily.Restriction.exchange_fixed,
  SHIGURE.SolutionFamily.Lifts.endpoint,
  SHIGURE.SolutionFamily.Lifts.input,
  SHIGURE.SolutionFamily.Lifts.admissible,
  SHIGURE.SolutionFamily.Lifts.evaluation,
  SHIGURE.SolutionFamily.Lifts.Solution,
  SHIGURE.SolutionFamily.Lifts.readLift,
  SHIGURE.SolutionFamily.Lifts.realize,
  SHIGURE.SolutionFamily.Lifts.lifts,
  SHIGURE.SolutionFamily.Lifts.strictLifts,
  SHIGURE.SolutionFamily.Lifts.nonempty_iff,
  SHIGURE.SolutionFamily.Evaluation.compareSections,
  SHIGURE.SolutionFamily.Evaluation.compareSections_obj,
  SHIGURE.SolutionFamily.Evaluation.chosen_base,
  SHIGURE.SolutionFamily.Evaluation.chosenIso,
  SHIGURE.SolutionFamily.Evaluation.chosenIso_hom,
  SHIGURE.SolutionFamily.Evaluation.chosen_comp,
  SHIGURE.SolutionFamily.FixedDescent.restriction,
  SHIGURE.SolutionFamily.FixedDescent.gluing,
  SHIGURE.SolutionFamily.FixedDescent.gluing_marks,
  SHIGURE.SolutionFamily.FixedDescent.gluing_map,
  SHIGURE.Query.Periods.probe,
  SHIGURE.Query.Periods.probe_apply,
  SHIGURE.Query.Periods.probe_natural,
  SHIGURE.Query.Periods.classes,
  SHIGURE.Query.Periods.reading,
  SHIGURE.Query.Periods.reading_apply,
  SHIGURE.Query.Periods.readingOfClasses,
  SHIGURE.Query.Periods.readingOfClasses_apply,
  SHIGURE.Query.Periods.readings,
  SHIGURE.Query.Periods.readings_apply,
  SHIGURE.Query.Periods.sufficient_iff_span,
  SHIGURE.Query.Periods.sufficient_of_comparison,
  SHIGURE.Query.Periods.first_insufficient,
  SHIGURE.Query.Periods.both_sufficient,
  SHIGURE.SolutionFamily.Evaluation.along,
  SHIGURE.SolutionFamily.Evaluation.along_solutions,
  SHIGURE.SolutionFamily.Evaluation.alongComparison,
  SHIGURE.SolutionFamily.Evaluation.along_localValues,
  SHIGURE.SolutionFamily.Evaluation.transport_effective,
  SHIGURE.SolutionFamily.Lifts.Choice,
  SHIGURE.SolutionFamily.Lifts.change,
  SHIGURE.SolutionFamily.Lifts.Coherent,
  SHIGURE.SolutionFamily.Lifts.Coherent.one,
  SHIGURE.SolutionFamily.Lifts.choice_ext,
  SHIGURE.SolutionFamily.Lifts.change_rightInverse,
  SHIGURE.SolutionFamily.Lifts.chooseFrom,
  SHIGURE.SolutionFamily.Lifts.choices_iff,
  SHIGURE.SolutionFamily.Lifts.HomSection,
  SHIGURE.SolutionFamily.Lifts.sections,
  SHIGURE.SolutionFamily.Lifts.coherent_iff,
  SHIGURE.SolutionFamily.Sections.Over,
  SHIGURE.SolutionFamily.Sections.diagramIso,
  SHIGURE.SolutionFamily.Sections.transport,
  SHIGURE.SolutionFamily.Sections.transport_obj,
  SHIGURE.SolutionFamily.Sections.transport_identification,
  SHIGURE.SolutionFamily.Sections.transport_map,
  SHIGURE.SolutionFamily.Sections.equivalence,
  SHIGURE.SolutionFamily.Sections.equivalence_functor,
  SHIGURE.SolutionFamily.Sections.nonempty_iff,
  SHIGURE.SolutionFamily.Primitive.gluing,
  SHIGURE.SolutionFamily.Primitive.restrict_record,
  SHIGURE.SolutionFamily.Primitive.restrict_comparison,
  SHIGURE.SolutionFamily.Lifts.FunctorSection,
  SHIGURE.SolutionFamily.Lifts.functorSections,
  SHIGURE.SolutionFamily.Lifts.functorial,
  SHIGURE.SolutionFamily.Lifts.functorial_map,
  SHIGURE.SolutionFamily.Lifts.functorial_symm_change,
  SHIGURE.SolutionFamily.Sections.projectedAut,
  SHIGURE.SolutionFamily.Sections.projectedAut_hom,
  SHIGURE.SolutionFamily.Sections.splits_aut,
  SHIGURE.SolutionFamily.Sections.projectedAut_surjective,
  SHIGURE.SolutionFamily.Lifts.orbit,
  SHIGURE.SolutionFamily.Lifts.lifts_orbit,
  SHIGURE.SolutionFamily.Lifts.orbit_record,
  SHIGURE.SolutionFamily.Lifts.orbit_one,
  SHIGURE.SolutionFamily.Lifts.orbit_mul,
  SHIGURE.SolutionFamily.Lifts.action,
  SHIGURE.SolutionFamily.Lifts.torsor,
  SHIGURE.SolutionFamily.Lifts.changes_orbit,
  SHIGURE.SolutionFamily.Lifts.difference,
  SHIGURE.SolutionFamily.Lifts.difference_val,
  SHIGURE.SolutionFamily.Lifts.orbit_difference,
  SHIGURE.SolutionFamily.Lifts.difference_mul
]

end SHIGURE.AxiomAudit.Part6SolutionConnections

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part6SolutionConnections
