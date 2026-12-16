import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.Ariadne.BlocksActual
import Formal.SHIGURE.Part4.Ariadne.BlocksColumns
import Formal.SHIGURE.Part4.Ariadne.BlocksData
import Formal.SHIGURE.Part4.Ariadne.BlocksExample
import Formal.SHIGURE.Part4.Ariadne.BlocksFinite
import Formal.SHIGURE.Part4.Ariadne.BlocksSection
import Formal.SHIGURE.Part4.Ariadne.BlocksSplit
import Formal.SHIGURE.Part4.Ariadne.BlocksTest
import Formal.SHIGURE.Part4.Ariadne.PartitionCoverTest
import Formal.SHIGURE.Part4.Ariadne.PartitionData
import Formal.SHIGURE.Part4.Ariadne.PartitionEquivalence
import Formal.SHIGURE.Part4.Ariadne.PartitionExample
import Formal.SHIGURE.Part4.Ariadne.PartitionFinite
import Formal.SHIGURE.Part4.Ariadne.PartitionMask
import Formal.SHIGURE.Part4.Ariadne.PartitionRegion
import Formal.SHIGURE.Part4.Ariadne.PartitionTest
import Formal.SHIGURE.Part4.Ariadne.PartitionValues

/-! # Kernel audit for edge supports and column sections in Theorem 11.7 -/

namespace SHIGURE.AxiomAudit.Part4Partition

/-- The Section 11.4 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Ariadne.Blocks.actual,
  SHIGURE.Ariadne.Blocks.actual_equation,
  SHIGURE.Ariadne.Blocks.actual_solution,
  SHIGURE.Ariadne.Blocks.actual_vertex,
  SHIGURE.Ariadne.Blocks.span_range,
  SHIGURE.Ariadne.Blocks.columns,
  SHIGURE.Ariadne.Blocks.System,
  SHIGURE.Ariadne.Blocks.System.equation,
  SHIGURE.Ariadne.Blocks.System.equation_apply,
  SHIGURE.Ariadne.ReferenceExample.loopSystem,
  SHIGURE.Ariadne.ReferenceExample.loop_difference,
  SHIGURE.Ariadne.ReferenceExample.loop_private,
  SHIGURE.Ariadne.Blocks.finiteColumns,
  SHIGURE.Ariadne.Blocks.finiteSection,
  SHIGURE.Ariadne.Blocks.finite_right,
  SHIGURE.Ariadne.Blocks.Section,
  SHIGURE.Ariadne.Blocks.section_from_columns,
  SHIGURE.Ariadne.Blocks.fromBasis,
  SHIGURE.Ariadne.Blocks.fromBasis_spec,
  SHIGURE.Ariadne.Blocks.sum_parts,
  SHIGURE.Ariadne.Blocks.ofSplit,
  SHIGURE.Ariadne.Blocks.ofSplit_equation,
  SHIGURE.Ariadne.Blocks.ofSplit_vertex,
  SHIGURE.Ariadne.ReferenceExample.loopSection,
  SHIGURE.Ariadne.ReferenceExample.loop_test,
  SHIGURE.Ariadne.ReferenceExample.single_cover_values,
  SHIGURE.Ariadne.ReferenceExample.double_cover_values,
  SHIGURE.Ariadne.Partition.internalEdges,
  SHIGURE.Ariadne.Partition.publicEdges,
  SHIGURE.Ariadne.Partition.classified,
  SHIGURE.Ariadne.Partition.exclusive,
  SHIGURE.Ariadne.Partition.supported,
  SHIGURE.Ariadne.Partition.Private,
  SHIGURE.Ariadne.Partition.Public,
  SHIGURE.Ariadne.Partition.sum_masks,
  SHIGURE.Ariadne.Partition.masks_sum,
  SHIGURE.Ariadne.Partition.split,
  SHIGURE.Ariadne.Partition.split_symm,
  SHIGURE.Ariadne.ReferenceExample.mixed,
  SHIGURE.Ariadne.ReferenceExample.loopName,
  SHIGURE.Ariadne.ReferenceExample.mixed_split,
  SHIGURE.Ariadne.ReferenceExample.mixed_shared,
  SHIGURE.Ariadne.ReferenceExample.fixed_omitted,
  SHIGURE.Ariadne.Partition.private_finite,
  SHIGURE.Ariadne.Partition.public_finite,
  SHIGURE.Ariadne.Partition.mask,
  SHIGURE.Ariadne.Partition.mask_mem,
  SHIGURE.Ariadne.Partition.mask_out,
  SHIGURE.Ariadne.Partition.region,
  SHIGURE.Ariadne.Partition.external,
  SHIGURE.Ariadne.Partition.mem_region_edges_iff,
  SHIGURE.Ariadne.Partition.mem_external_iff,
  SHIGURE.Ariadne.Partition.mem_shared_iff,
  SHIGURE.Ariadne.Partition.mem_external_singleton_iff,
  SHIGURE.Ariadne.Partition.mem_overlap_iff,
  SHIGURE.Ariadne.Partition.region_sub,
  SHIGURE.Ariadne.Partition.public_then_internal,
  SHIGURE.Ariadne.Partition.candidate_stays_public,
  SHIGURE.Ariadne.ReferenceExample.twoValues,
  SHIGURE.Ariadne.ReferenceExample.split_labels,
  SHIGURE.Ariadne.ReferenceExample.shared_label,
  SHIGURE.Ariadne.Partition.private_value,
  SHIGURE.Ariadne.Partition.candidate_value,
  SHIGURE.Ariadne.Partition.private_zero_shared,
  SHIGURE.Ariadne.Partition.shared_value,
  SHIGURE.Ariadne.Partition.join_candidate,
  SHIGURE.Ariadne.Partition.forbidden_iff
]

end SHIGURE.AxiomAudit.Part4Partition

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4Partition
