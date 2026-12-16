import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.DoubleDescent.TensorCoverAssembly
import Formal.SHIGURE.Part4.DoubleDescent.TensorCoverCarriers
import Formal.SHIGURE.Part4.DoubleDescent.TensorCoverEffective
import Formal.SHIGURE.Part4.DoubleDescent.TensorCoverEquivalence
import Formal.SHIGURE.Part4.DoubleDescent.TensorCoverExample
import Formal.SHIGURE.Part4.DoubleDescent.TensorCoverMaps
import Formal.SHIGURE.Part4.DoubleDescent.TensorCoverModels
import Formal.SHIGURE.Part4.DoubleDescent.TensorCoverOperations
import Formal.SHIGURE.Part4.DoubleDescent.TensorCoverRecoveryExample

/-! # Kernel audit for quasi-coherent tensor descent in Theorem 10.3 -/

namespace SHIGURE.AxiomAudit.Part4TensorCover

/-- The Theorem 10.3 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.TensorCover.carrier,
  SHIGURE.TensorCover.carrier_qc,
  SHIGURE.TensorCover.carrierComparisonIso,
  SHIGURE.TensorCover.carrierIso,
  SHIGURE.TensorCover.carrierIso_comm,
  SHIGURE.TensorCover.carrierFunctor,
  SHIGURE.TensorCover.carrierData,
  SHIGURE.TensorCover.localCarrier,
  SHIGURE.TensorCover.transition,
  SHIGURE.TensorCover.tensor_canonical_hom_carrier,
  SHIGURE.TensorCover.global,
  SHIGURE.TensorCover.chart,
  SHIGURE.TensorCover.chart_onSort,
  SHIGURE.TensorCover.chart_comm,
  SHIGURE.TensorCover.effective,
  SHIGURE.TensorCover.isEquivalence,
  SHIGURE.TensorCover.pairwise,
  SHIGURE.TensorCover.zariski,
  SHIGURE.TensorCover.recover,
  SHIGURE.TensorCover.recover_app,
  SHIGURE.TensorCover.recover_isIso,
  SHIGURE.TensorCover.inverse_app,
  SHIGURE.TensorCover.Example.sig,
  SHIGURE.TensorCover.Example.chart,
  SHIGURE.TensorCover.Example.collapse,
  SHIGURE.TensorCover.Example.idempotent,
  SHIGURE.TensorCover.Example.contrast,
  SHIGURE.TensorCover.carrierStrong,
  SHIGURE.TensorCover.fullyFaithful,
  SHIGURE.TensorCover.models,
  SHIGURE.TensorCover.Tests,
  SHIGURE.TensorCover.comparison,
  SHIGURE.TensorCover.comparison_map,
  SHIGURE.TensorCover.gluedStructure,
  SHIGURE.TensorCover.gluedStructure_carrier,
  SHIGURE.TensorCover.gluedStructureIso,
  SHIGURE.TensorCover.gluedStructureIso_hom_onSort,
  SHIGURE.TensorCover.gluedStructureIso_inv_onSort,
  SHIGURE.TensorCover.Example.recover_collapse,
  SHIGURE.TensorCover.Example.recovered_nonunit
]

end SHIGURE.AxiomAudit.Part4TensorCover

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4TensorCover
