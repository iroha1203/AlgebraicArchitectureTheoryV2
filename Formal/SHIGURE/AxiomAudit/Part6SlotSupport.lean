import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part6.PartialPresentations.AffineSlotExamples
import Formal.SHIGURE.Part6.PartialPresentations.AffineSlots
import Formal.SHIGURE.Part6.PartialPresentations.HierarchyExamples
import Formal.SHIGURE.Part6.PartialPresentations.KernelInclusion
import Formal.SHIGURE.Part6.PartialPresentations.SlotExamples
import Formal.SHIGURE.Part6.PartialPresentations.SlotSearch
import Formal.SHIGURE.Part6.PartialPresentations.SlotSupport
import Formal.SHIGURE.Part6.PartialPresentations.SlotTable
import Formal.SHIGURE.Part6.PartialPresentations.SlotTransversal
import Formal.SHIGURE.Part6.PartialPresentations.SolutionExamples
import Formal.SHIGURE.Part6.PartialPresentations.SolutionHierarchy
import Formal.SHIGURE.Part6.PartialPresentations.SolutionQuantification
import Formal.SHIGURE.Part6.PartialPresentations.SubsetSearch

/-! # Kernel audit for local solutions and sufficient slots (§18.3) -/

namespace SHIGURE.AxiomAudit.Part6SlotSupport

/-- Even full observation can leave the operation table undetermined. -/
theorem check_no_solution : Observation.CoreExample.searchOutput false = none :=
  Observation.CoreExample.no_solution

#shigure_assert_standard_axioms_of [
  SHIGURE.Observation.AffineExample.line,
  SHIGURE.Observation.AffineExample.line_mem,
  SHIGURE.Observation.AffineExample.atValue,
  SHIGURE.Observation.AffineExample.coordinates,
  SHIGURE.Observation.AffineExample.reading,
  SHIGURE.Observation.AffineExample.translated,
  SHIGURE.Observation.AffineExample.decideReading,
  SHIGURE.Observation.AffineExample.constant_minimum,
  SHIGURE.Observation.AffineExample.needs_observation,
  SHIGURE.Observation.AffineExample.no_zero_row_reading,
  SHIGURE.Observation.Affine.LinearSlots,
  SHIGURE.Observation.Affine.output,
  SHIGURE.Observation.Affine.output_eq_iff,
  SHIGURE.Observation.Affine.LinearSlots.selected,
  SHIGURE.Observation.Affine.LinearSlots.agree_iff,
  SHIGURE.Observation.Affine.LinearSlots.sufficient_iff_kernel,
  SHIGURE.Observation.Affine.LinearSlots.decideSufficient,
  SHIGURE.Observation.SolutionExamples.iInter_output,
  SHIGURE.Observation.SolutionExamples.twoChoices,
  SHIGURE.Observation.SolutionExamples.twoChoices_solutions,
  SHIGURE.Observation.SolutionExamples.twoChoices_common,
  SHIGURE.Observation.SolutionExamples.twoChoices_example,
  SHIGURE.Observation.SolutionExamples.varying_common,
  SHIGURE.Observation.SolutionExamples.overlap,
  SHIGURE.Observation.SolutionExamples.overlap_solutions,
  SHIGURE.Observation.SolutionExamples.overlap_common,
  SHIGURE.Observation.SolutionExamples.overlap_example,
  SHIGURE.Smith.kernel_inclusion_iff,
  SHIGURE.Smith.decideKernelInclusion,
  SHIGURE.Observation.CoreExample.freePoint,
  SHIGURE.Observation.CoreExample.readOutput,
  SHIGURE.Observation.CoreExample.testOutput,
  SHIGURE.Observation.CoreExample.searchOutput,
  SHIGURE.Observation.CoreExample.minimum_singleton,
  SHIGURE.Observation.CoreExample.no_solution,
  SHIGURE.Observation.minimumSlots,
  SHIGURE.Observation.minimumSlots_some,
  SHIGURE.Observation.minimumSlots_none_iff,
  SHIGURE.Observation.Hits,
  SHIGURE.Observation.hits_iff,
  SHIGURE.Observation.observe,
  SHIGURE.Observation.observe_eq_iff,
  SHIGURE.Observation.Sufficient,
  SHIGURE.Observation.sufficient_iff,
  SHIGURE.Observation.differences,
  SHIGURE.Observation.mem_differences,
  SHIGURE.Observation.Presentation.completions,
  SHIGURE.Observation.Family.completions,
  SHIGURE.Observation.sufficient_iff_forall_mem,
  SHIGURE.Observation.Family.decideSufficient,
  SHIGURE.Observation.hits_univ_iff,
  SHIGURE.Observation.sufficient_iff_hits,
  SHIGURE.Observation.sufficient_iff_existsUnique_factor,
  SHIGURE.Observation.minimal_sufficient_iff_minimal_hits,
  SHIGURE.Observation.minimal_sufficient_iff_eq_empty_of_constant,
  SHIGURE.Observation.empty_mem_differences_iff_not_sufficient_univ,
  SHIGURE.Observation.SolutionExamples.point,
  SHIGURE.Observation.SolutionExamples.output,
  SHIGURE.Observation.SolutionExamples.output_eq,
  SHIGURE.Observation.SolutionExamples.all_sufficient,
  SHIGURE.Observation.SolutionExamples.empty_insufficient,
  SHIGURE.Observation.SolutionExamples.varying,
  SHIGURE.Observation.SolutionExamples.varying_solutions,
  SHIGURE.Observation.SolutionExamples.varying_example,
  SHIGURE.Observation.SolutionExamples.fixed_global,
  SHIGURE.Observation.SolutionExamples.excluded,
  SHIGURE.Observation.Problem.Global.locallyUnique,
  SHIGURE.Observation.Problem.LocallyUnique.everywhere,
  SHIGURE.Observation.Problem.mem_iInter_solutions_iff,
  SHIGURE.Observation.Problem.commonUnique_iff_iInter_eq_singleton,
  SHIGURE.Observation.Problem.Global.commonUnique,
  SHIGURE.Observation.Problem.global_iff_locallyUnique_and_commonUnique,
  SHIGURE.Observation.Problem,
  SHIGURE.Observation.Problem.solutions,
  SHIGURE.Observation.Problem.mem_solutions,
  SHIGURE.Observation.Problem.Everywhere,
  SHIGURE.Observation.Problem.LocallyUnique,
  SHIGURE.Observation.Problem.Global,
  SHIGURE.Observation.Problem.CommonUnique,
  SHIGURE.Observation.Problem.everywhere_iff,
  SHIGURE.Observation.Problem.locallyUnique_iff,
  SHIGURE.Observation.Problem.global_iff,
  SHIGURE.Observation.Problem.commonUnique_iff,
  SHIGURE.Observation.Enumeration.represents,
  SHIGURE.Observation.Enumeration.passing,
  SHIGURE.Observation.Enumeration.mem_passing,
  SHIGURE.Observation.Enumeration.smallest,
  SHIGURE.Observation.Enumeration.smallest_none_iff,
  SHIGURE.Observation.Enumeration.smallest_some
]

end SHIGURE.AxiomAudit.Part6SlotSupport

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part6SlotSupport
