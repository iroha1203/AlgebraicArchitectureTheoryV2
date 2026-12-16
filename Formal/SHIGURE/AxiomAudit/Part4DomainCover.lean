import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.DoubleDescent.DomainCoverComparison
import Formal.SHIGURE.Part4.DoubleDescent.DomainCoverExample
import Formal.SHIGURE.Part4.DoubleDescent.DomainCoverInputs
import Formal.SHIGURE.Part4.DoubleDescent.DomainCoverInverses
import Formal.SHIGURE.Part4.DoubleDescent.DomainCoverIso
import Formal.SHIGURE.Part4.DoubleDescent.DomainCoverMaps
import Formal.SHIGURE.Part4.DoubleDescent.DomainCoverRestriction
import Formal.SHIGURE.Part4.DoubleDescent.DomainCoverUnary
import Formal.SHIGURE.Part4.DoubleDescent.DomainCoverValid

/-! # Kernel audit for descent of relations and partial operations in Theorem 10.3 -/

namespace SHIGURE.AxiomAudit.Part4DomainCover

/-- The Theorem 10.3 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.DomainCover.localValid,
  SHIGURE.DomainCover.Data,
  SHIGURE.DomainCover.localValid_of_iso,
  SHIGURE.DomainCover.comparison,
  SHIGURE.DomainCover.isEquivalence,
  SHIGURE.DomainCover.zariski,
  SHIGURE.DomainCover.assembled,
  SHIGURE.DomainCover.assemblyIso,
  SHIGURE.DomainCover.assembled_iff,
  SHIGURE.DomainCover.global,
  SHIGURE.DomainCover.effective,
  SHIGURE.DomainCover.Example.local_contrast,
  SHIGURE.DomainCover.Example.collapse_local,
  SHIGURE.DomainCover.Example.comparison_contrast,
  SHIGURE.DomainCover.Example.recovered_collapse,
  SHIGURE.DomainCover.inputsIso,
  SHIGURE.DomainCover.inputsIso_frame,
  SHIGURE.DomainCover.isIso_iff,
  SHIGURE.DomainCover.globalMap_isIso_iff,
  SHIGURE.DomainCover.inverse_app,
  SHIGURE.DomainCover.total_isIso_of_iso,
  SHIGURE.DomainCover.total_mono_of_iso,
  SHIGURE.DomainCover.valid_of_iso,
  SHIGURE.DomainCover.piece,
  SHIGURE.DomainCover.evaluate,
  SHIGURE.DomainCover.evaluate_obj,
  SHIGURE.DomainCover.comparison_map,
  SHIGURE.DomainCover.chart,
  SHIGURE.DomainCover.globalMap,
  SHIGURE.DomainCover.globalMap_square,
  SHIGURE.DomainCover.globalMap_app,
  SHIGURE.DomainCover.pull_inclusion,
  SHIGURE.DomainCover.pull_value,
  SHIGURE.DomainCover.pull_mono,
  SHIGURE.DomainCover.domainIso,
  SHIGURE.DomainCover.domainIso_embed,
  SHIGURE.DomainCover.domainIso_value,
  SHIGURE.DomainCover.identify,
  SHIGURE.DomainCover.includeDomain,
  SHIGURE.DomainCover.valid_iff,
  SHIGURE.DomainCover.total_mono,
  SHIGURE.DomainCover.total_epi,
  SHIGURE.DomainCover.valid_pullback,
  SHIGURE.DomainCover.pull,
  SHIGURE.DomainCover.pull_map,
  SHIGURE.DomainCover.valid_iff_cover
]

end SHIGURE.AxiomAudit.Part4DomainCover

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4DomainCover
