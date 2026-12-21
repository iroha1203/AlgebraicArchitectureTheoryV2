import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part7.LocalReconstruction.PartialChange
import Formal.SHIGURE.Part7.LocalReconstruction.PartialTables
import Formal.SHIGURE.Part7.LocalReconstruction.SubmoduleChange
import Formal.SHIGURE.Part7.LocalReconstruction.SubmoduleCoherence
import Formal.SHIGURE.Part7.LocalReconstruction.SubmoduleComparison
import Formal.SHIGURE.Part7.LocalReconstruction.SubmoduleExamples
import Formal.SHIGURE.Part7.LocalReconstruction.SubmoduleFlat
import Formal.SHIGURE.Part7.LocalReconstruction.SubmoduleTables
import Formal.SHIGURE.Part7.LocalReconstruction.SubmoduleTower
import Formal.SHIGURE.Part7.LocalReconstruction.TensorSubmoduleChange

/-! # Kernel audit for submodule domains, partial linear operations and scalar extension (Theorem 22.2a) -/

namespace SHIGURE.AxiomAudit.Part7Submodules

open Reconstruction.DomainExamples

/-- The very same reduction preserves a split inclusion and destroys the even subgroup. -/
theorem check_two_domains :
    projection.domain.Split ∧ ¬ doubles.Split ∧
      projection.domain.Admits (ZMod 2) ∧ ¬ doubles.Admits (ZMod 2) :=
  extension_tests

#shigure_assert_standard_axioms_of [
  SHIGURE.Reconstruction.PartialTables.output,
  SHIGURE.Reconstruction.PartialTables.change,
  SHIGURE.Reconstruction.PartialTables.change_iff,
  SHIGURE.Reconstruction.PartialTables.value_change,
  SHIGURE.Reconstruction.PartialTables.change_unit,
  SHIGURE.Reconstruction.PartialTables.Preserves.output,
  SHIGURE.Reconstruction.PartialTables.Preserves.change,
  SHIGURE.Reconstruction.PartialTables.read,
  SHIGURE.Reconstruction.PartialTables.exists_value,
  SHIGURE.Reconstruction.PartialTables.value,
  SHIGURE.Reconstruction.PartialTables.graph_iff,
  SHIGURE.Reconstruction.PartialTables.zero_tests,
  SHIGURE.Reconstruction.PartialTables.graph_value,
  SHIGURE.Reconstruction.PartialTables.ext,
  SHIGURE.Reconstruction.PartialTables.value_read,
  SHIGURE.Reconstruction.PartialTables.read_value,
  SHIGURE.Reconstruction.PartialTables.equiv,
  SHIGURE.Reconstruction.DomainTables.Admits,
  SHIGURE.Reconstruction.DomainTables.Split,
  SHIGURE.Reconstruction.DomainTables.embed,
  SHIGURE.Reconstruction.DomainTables.change,
  SHIGURE.Reconstruction.DomainTables.domainEquiv,
  SHIGURE.Reconstruction.DomainTables.transport,
  SHIGURE.Reconstruction.DomainTables.change_iff,
  SHIGURE.Reconstruction.DomainTables.embed_tmul,
  SHIGURE.Reconstruction.DomainTables.domainEquiv_val,
  SHIGURE.Reconstruction.DomainTables.transport_apply,
  SHIGURE.Reconstruction.DomainTables.transport_id,
  SHIGURE.Reconstruction.DomainTables.transport_comp,
  SHIGURE.Reconstruction.DomainTables.Sends.embed,
  SHIGURE.Reconstruction.DomainTables.Sends.change,
  SHIGURE.Reconstruction.DomainTables.unit_natural,
  SHIGURE.Reconstruction.DomainTables.tower_natural,
  SHIGURE.Reconstruction.DomainTables.tower_tmul,
  SHIGURE.Reconstruction.DomainTables.unit_first,
  SHIGURE.Reconstruction.DomainTables.unit_second,
  SHIGURE.Reconstruction.DomainTables.tower_three,
  SHIGURE.Reconstruction.DomainTables.Sends,
  SHIGURE.Reconstruction.DomainTables.Sends.factor,
  SHIGURE.Reconstruction.DomainTables.allScalars,
  SHIGURE.Reconstruction.DomainTables.sends_tests,
  SHIGURE.Reconstruction.DomainTables.sends_iff_inclusion,
  SHIGURE.Reconstruction.DomainTables.sends_iff,
  SHIGURE.Reconstruction.DomainTables.sends_id,
  SHIGURE.Reconstruction.DomainTables.Sends.comp,
  SHIGURE.Reconstruction.PartialTables.Preserves,
  SHIGURE.Reconstruction.PartialTables.preservation_tests,
  SHIGURE.Reconstruction.PartialTables.Preserves.sends,
  SHIGURE.Reconstruction.PartialTables.Preserves.value,
  SHIGURE.Reconstruction.PartialTables.preserves_iff,
  SHIGURE.Reconstruction.PartialTables.preserves_id,
  SHIGURE.Reconstruction.PartialTables.Preserves.comp,
  SHIGURE.Reconstruction.DomainExamples.axis,
  SHIGURE.Reconstruction.DomainExamples.projection,
  SHIGURE.Reconstruction.DomainExamples.accepts,
  SHIGURE.Reconstruction.DomainExamples.rejects,
  SHIGURE.Reconstruction.DomainExamples.retract,
  SHIGURE.Reconstruction.DomainExamples.split_survives,
  SHIGURE.Reconstruction.DomainExamples.doubles,
  SHIGURE.Reconstruction.DomainExamples.doubleEquiv,
  SHIGURE.Reconstruction.DomainExamples.halves,
  SHIGURE.Reconstruction.DomainExamples.halves_test,
  SHIGURE.Reconstruction.DomainExamples.lost,
  SHIGURE.Reconstruction.DomainExamples.no_halves_on_image,
  SHIGURE.Reconstruction.DomainExamples.extension_tests,
  SHIGURE.Reconstruction.DomainTables.retract,
  SHIGURE.Reconstruction.DomainTables.admits_flat,
  SHIGURE.Reconstruction.DomainTables.Split.admits,
  SHIGURE.Reconstruction.DomainTables.universal_iff,
  SHIGURE.Reconstruction.DomainTables.Split.change,
  SHIGURE.Reconstruction.DomainTables.admits_unit,
  SHIGURE.Reconstruction.DomainTables.read,
  SHIGURE.Reconstruction.DomainTables.native,
  SHIGURE.Reconstruction.DomainTables.member_iff,
  SHIGURE.Reconstruction.DomainTables.inclusion_iff,
  SHIGURE.Reconstruction.DomainTables.zeroTable,
  SHIGURE.Reconstruction.DomainTables.zero_tests,
  SHIGURE.Reconstruction.DomainTables.ext,
  SHIGURE.Reconstruction.DomainTables.native_read,
  SHIGURE.Reconstruction.DomainTables.read_native,
  SHIGURE.Reconstruction.DomainTables.equiv,
  SHIGURE.Reconstruction.DomainTables.unit,
  SHIGURE.Reconstruction.DomainTables.collapse,
  SHIGURE.Reconstruction.DomainTables.collapse_tmul,
  SHIGURE.Reconstruction.DomainTables.tower,
  SHIGURE.Reconstruction.DomainTables.unit_apply,
  SHIGURE.Reconstruction.DomainTables.tower_apply,
  SHIGURE.Reconstruction.DomainTables.collapse_natural,
  SHIGURE.Reconstruction.DomainTables.collapse_input,
  SHIGURE.Reconstruction.DomainTables.change_admits_iff,
  SHIGURE.Reconstruction.DomainTables.unit_member,
  SHIGURE.Reconstruction.DomainTables.tower_embed,
  SHIGURE.Reconstruction.DomainTables.tower_member,
  SHIGURE.Reconstruction.PartialTables.unit_graph,
  SHIGURE.Reconstruction.PartialTables.tower_output,
  SHIGURE.Reconstruction.PartialTables.tower_graph,
  SHIGURE.Reconstruction.TensorDomains.relation,
  SHIGURE.Reconstruction.TensorDomains.operation,
  SHIGURE.Reconstruction.TensorDomains.native_relation,
  SHIGURE.Reconstruction.TensorDomains.native_operation,
  SHIGURE.Reconstruction.TensorDomains.tuple,
  SHIGURE.Reconstruction.TensorDomains.transport,
  SHIGURE.Reconstruction.TensorDomains.unit,
  SHIGURE.Reconstruction.TensorDomains.output_unit,
  SHIGURE.Reconstruction.TensorDomains.tower,
  SHIGURE.Reconstruction.TensorDomains.output_tower
]

end SHIGURE.AxiomAudit.Part7Submodules

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part7Submodules
