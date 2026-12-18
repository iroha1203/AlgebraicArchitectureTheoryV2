import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part6.PartialPresentations.AffineRestriction
import Formal.SHIGURE.Part6.PartialPresentations.BoundedFormula
import Formal.SHIGURE.Part6.PartialPresentations.BoundedLaw
import Formal.SHIGURE.Part6.PartialPresentations.ComputedRestrictions
import Formal.SHIGURE.Part6.PartialPresentations.CoverageExamples
import Formal.SHIGURE.Part6.PartialPresentations.CoveredRanges
import Formal.SHIGURE.Part6.PartialPresentations.ExternalWitness
import Formal.SHIGURE.Part6.PartialPresentations.FullSubstructure
import Formal.SHIGURE.Part6.PartialPresentations.FullTerms
import Formal.SHIGURE.Part6.PartialPresentations.LiftDecision
import Formal.SHIGURE.Part6.PartialPresentations.LiftExamples
import Formal.SHIGURE.Part6.PartialPresentations.LocalCoverage
import Formal.SHIGURE.Part6.PartialPresentations.RepairDirections
import Formal.SHIGURE.Part6.PartialPresentations.RepairExamples
import Formal.SHIGURE.Part6.PartialPresentations.RepairUniqueness
import Formal.SHIGURE.Part6.PartialPresentations.RestrictionRepairFiber
import Formal.SHIGURE.Part6.PartialPresentations.RestrictionTests
import Formal.SHIGURE.Part6.PartialPresentations.UniqueSolution

/-! # Kernel audit for full embeddings and restriction of repairs (§18.4–18.5) -/

namespace SHIGURE.AxiomAudit.Part6Coverage

/-- The enlarged structure satisfies the existential Law of Example 18.15. -/
theorem check_external : Observation.ExternalWitness.law.Holds Observation.ExternalWitness.large :=
  Observation.ExternalWitness.holds

#shigure_assert_standard_axioms_of [
  SHIGURE.Observation.Repair.solutions,
  SHIGURE.Observation.Repair.mem_solutions,
  SHIGURE.Observation.Repair.restriction,
  SHIGURE.Observation.Repair.mem_range_iff,
  SHIGURE.Observation.Repair.lifts,
  SHIGURE.Observation.Repair.mem_lifts,
  SHIGURE.Observation.Repair.image_fiber,
  SHIGURE.Observation.Bounds,
  SHIGURE.Observation.bounded,
  SHIGURE.Observation.allBounds,
  SHIGURE.Observation.bounded_all,
  SHIGURE.Observation.bounded_ex,
  SHIGURE.Observation.FullEmbedding.Covers,
  SHIGURE.Observation.FullEmbedding.covers_ex,
  SHIGURE.Observation.FullEmbedding.bounded_iff,
  SHIGURE.Observation.boundedLaw,
  SHIGURE.Observation.boundedLaw_all,
  SHIGURE.Observation.FullEmbedding.boundedLaw_iff,
  SHIGURE.Observation.Repair.imagePoint,
  SHIGURE.Observation.Repair.imagePoint_none_iff,
  SHIGURE.Observation.Repair.imagePoint_some,
  SHIGURE.Observation.Repair.lift_parameters,
  SHIGURE.Observation.Repair.common_kernel_iff,
  SHIGURE.Observation.Repair.singleton_image_iff,
  SHIGURE.Observation.Repair.decideImageSingleton,
  SHIGURE.Observation.ExternalWitness.no_reverse,
  SHIGURE.Observation.ExternalWitness.existential_conclusion,
  SHIGURE.Observation.ExternalWitness.pairLaw,
  SHIGURE.Observation.ExternalWitness.diagonal_failure,
  SHIGURE.Observation.ExternalWitness.singleton_covered,
  SHIGURE.Observation.ExternalWitness.restricted_fails,
  SHIGURE.Observation.ExternalWitness.no_full_witness_range,
  SHIGURE.Observation.FullEmbedding.Covered.empty,
  SHIGURE.Observation.FullEmbedding.Covered.image_eq,
  SHIGURE.Observation.FullEmbedding.Covered.mem_iff,
  SHIGURE.Observation.FullEmbedding.Covered.lift,
  SHIGURE.Observation.FullEmbedding.product_image_eq,
  SHIGURE.Observation.ExternalWitness.sig,
  SHIGURE.Observation.ExternalWitness.small,
  SHIGURE.Observation.ExternalWitness.large,
  SHIGURE.Observation.ExternalWitness.inclusion,
  SHIGURE.Observation.ExternalWitness.edge,
  SHIGURE.Observation.ExternalWitness.law,
  SHIGURE.Observation.ExternalWitness.fails,
  SHIGURE.Observation.ExternalWitness.holds,
  SHIGURE.Observation.ExternalWitness.ref,
  SHIGURE.Observation.ExternalWitness.covered,
  SHIGURE.Observation.ExternalWitness.uncovered,
  SHIGURE.Observation.FullEmbedding,
  SHIGURE.Observation.FullEmbedding.relation_iff,
  SHIGURE.Observation.FullEmbedding.domain_iff,
  SHIGURE.Observation.FullEmbedding.graph_lift,
  SHIGURE.Observation.FullEmbedding.graph_iff,
  SHIGURE.Observation.FullEmbedding.atom_iff,
  SHIGURE.Observation.QuantifierFree,
  SHIGURE.Observation.QuantifierFree.conj_iff,
  SHIGURE.Observation.QuantifierFree.disj_iff,
  SHIGURE.Observation.QuantifierFree.not_ex,
  SHIGURE.Observation.FullEmbedding.evaluates_lift,
  SHIGURE.Observation.FullEmbedding.evaluates_iff,
  SHIGURE.Observation.FullEmbedding.mem_domain_iff,
  SHIGURE.Observation.FullEmbedding.holds_defined_iff,
  SHIGURE.Observation.FullEmbedding.holds_map,
  SHIGURE.Observation.FullEmbedding.holds_termEq_iff,
  SHIGURE.Observation.FullEmbedding.holds_termRel_iff,
  SHIGURE.Observation.FullEmbedding.holds_termDomain_iff,
  SHIGURE.Observation.FullEmbedding.holds_termGraph_iff,
  SHIGURE.Observation.FullEmbedding.holds_iff_of_quantifierFree,
  SHIGURE.Observation.FullEmbedding.counterexample_map,
  SHIGURE.Observation.Repair.stacked,
  SHIGURE.Observation.Repair.stacked_iff,
  SHIGURE.Observation.Repair.findLift,
  SHIGURE.Observation.Repair.findLift_some,
  SHIGURE.Observation.Repair.findLift_none_iff,
  SHIGURE.Observation.Repair.decideRange,
  SHIGURE.Observation.Repair.decideLift,
  SHIGURE.Observation.Repair.unique_iff_singletons,
  SHIGURE.Observation.Repair.decideSingletons,
  SHIGURE.Observation.Repair.invisible_integer,
  SHIGURE.Observation.Repair.visible_integer,
  SHIGURE.Observation.Repair.wrong_target,
  SHIGURE.Observation.Reference,
  SHIGURE.Observation.Reference.tuple,
  SHIGURE.Observation.Reference.map_tuple,
  SHIGURE.Observation.Reference.fiber,
  SHIGURE.Observation.Reference.mem_fiber,
  SHIGURE.Observation.FullEmbedding.Local,
  SHIGURE.Observation.FullEmbedding.mem_fiber_iff,
  SHIGURE.Observation.FullEmbedding.local_iff,
  SHIGURE.Observation.FullEmbedding.Covered,
  SHIGURE.Observation.Repair.range_restriction_eq,
  SHIGURE.Observation.Repair.mem_lifts_iff_sub_mem,
  SHIGURE.Observation.Repair.lifts_eq,
  SHIGURE.Observation.Repair.image2_sub_lifts_eq,
  SHIGURE.Observation.Repair.LocalZero,
  SHIGURE.Observation.Repair.forget,
  SHIGURE.Observation.Repair.local_singleton,
  SHIGURE.Observation.Repair.no_lift,
  SHIGURE.Observation.Repair.freeRepair,
  SHIGURE.Observation.Repair.two_lifts,
  SHIGURE.Observation.Repair.one_lift,
  SHIGURE.Observation.Repair.lost_unique,
  SHIGURE.Observation.Repair.restrict_subsingleton,
  SHIGURE.Observation.Repair.free_nonempty_iff,
  SHIGURE.Observation.Repair.free_not_subsingleton,
  SHIGURE.Observation.Repair.sigmaFiberEquiv,
  SHIGURE.Observation.Repair.sigmaFiberEquiv_apply,
  SHIGURE.Observation.Repair.unique_iff_range_and_fiber_singleton,
  SHIGURE.Observation.Repair.restrict_nonempty,
  SHIGURE.Observation.Repair.fiber,
  SHIGURE.Observation.Repair.mem_fiber,
  SHIGURE.Observation.Repair.fiber_nonempty_iff,
  SHIGURE.Observation.Repair.local_of_global,
  SHIGURE.Observation.Repair.tests,
  SHIGURE.Observation.Repair.tests_spec,
  SHIGURE.Observation.Repair.integerTests,
  SHIGURE.Observation.Repair.integerTests_eq,
  SHIGURE.Observation.Repair.fieldTests,
  SHIGURE.Observation.Repair.fieldTests_eq,
  SHIGURE.Smith.Form.existsUnique_iff,
  SHIGURE.Smith.Form.decideUnique
]

end SHIGURE.AxiomAudit.Part6Coverage

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part6Coverage
