import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.DoubleDescent.TensorDomainsArrows
import Formal.SHIGURE.Part4.DoubleDescent.TensorDomainsConstruction
import Formal.SHIGURE.Part4.DoubleDescent.TensorDomainsExample
import Formal.SHIGURE.Part4.DoubleDescent.TensorDomainsMaps
import Formal.SHIGURE.Part4.DoubleDescent.TensorDomainsObjects
import Formal.SHIGURE.Part4.DoubleDescent.TensorDomainsPrimitiveMaps
import Formal.SHIGURE.Part4.DoubleDescent.TensorDomainsRead
import Formal.SHIGURE.Part4.DoubleDescent.TensorDomainsRebuild
import Formal.SHIGURE.Part4.DoubleDescent.TensorDomainsSignature
import Formal.SHIGURE.Part4.DoubleDescent.TensorDomainsUnary

/-! # Kernel audit for tensor relations and partial domains in Setting 10.1 -/

namespace SHIGURE.AxiomAudit.Part4TensorDomains

/-- The Setting 10.1 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.TensorDomains.domain_square,
  SHIGURE.TensorDomains.read,
  SHIGURE.TensorDomains.read_injective,
  SHIGURE.TensorDomains.family,
  SHIGURE.TensorDomains.present,
  SHIGURE.TensorDomains.present_frame,
  SHIGURE.TensorDomains.present_embed,
  SHIGURE.TensorDomains.present_value,
  SHIGURE.TensorDomains.present_valid,
  SHIGURE.TensorDomains.ofDomains,
  SHIGURE.TensorDomains.Example.sig,
  SHIGURE.TensorDomains.Example.base,
  SHIGURE.TensorDomains.Example.candidate,
  SHIGURE.TensorDomains.Example.contrast,
  SHIGURE.TensorDomains.Example.read_value,
  SHIGURE.TensorDomains.Example.full,
  SHIGURE.TensorDomains.Example.full_inclusion,
  SHIGURE.TensorDomains.Example.collapse,
  SHIGURE.TensorDomains.Example.collapse_not_iso,
  SHIGURE.TensorDomains.ambientMap,
  SHIGURE.TensorDomains.ambientMap_comm,
  SHIGURE.TensorDomains.maps,
  SHIGURE.TensorDomains.extend,
  SHIGURE.TensorDomains.read_extend,
  SHIGURE.TensorDomains.homEquiv,
  SHIGURE.TensorDomains.homEquiv_onSort,
  SHIGURE.TensorDomains.inclusion_to_ambient,
  SHIGURE.TensorDomains.ofDomains_carrier,
  SHIGURE.TensorDomains.original_ofDomains_total,
  SHIGURE.TensorDomains.original_ofDomains_quantity,
  SHIGURE.TensorDomains.original_ofDomains,
  SHIGURE.TensorDomains.ofDomains_domain,
  SHIGURE.TensorDomains.ofDomains_inclusion,
  SHIGURE.TensorDomains.ofDomains_value,
  SHIGURE.TensorDomains.total_iff,
  SHIGURE.TensorDomains.quantity_iff,
  SHIGURE.TensorDomains.frame_iff,
  SHIGURE.TensorDomains.originalMap,
  SHIGURE.TensorDomains.originalMap_onSort,
  SHIGURE.TensorDomains.original,
  SHIGURE.TensorDomains.LinearArrow,
  SHIGURE.TensorDomains.LinearArrow.ext,
  SHIGURE.TensorDomains.rebuild,
  SHIGURE.TensorDomains.rebuildSortIso,
  SHIGURE.TensorDomains.rebuildIso,
  SHIGURE.TensorDomains.rebuildIso_hom_onSort,
  SHIGURE.TensorDomains.rebuildIso_inv_onSort,
  SHIGURE.TensorDomains.Slot,
  SHIGURE.TensorDomains.inputs,
  SHIGURE.TensorDomains.Sorts,
  SHIGURE.TensorDomains.Symbols,
  SHIGURE.TensorDomains.expanded,
  SHIGURE.TensorDomains.Presentation,
  SHIGURE.TensorDomains.carrier,
  SHIGURE.TensorDomains.ambient,
  SHIGURE.TensorDomains.domain,
  SHIGURE.TensorDomains.frame,
  SHIGURE.TensorDomains.embed,
  SHIGURE.TensorDomains.value,
  SHIGURE.TensorDomains.valid,
  SHIGURE.TensorDomains.Model,
  SHIGURE.TensorDomains.inclusion,
  SHIGURE.TensorDomains.inclusion_mono,
  SHIGURE.TensorDomains.embed_iff,
  SHIGURE.TensorDomains.value_iff
]

end SHIGURE.AxiomAudit.Part4TensorDomains

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4TensorDomains
