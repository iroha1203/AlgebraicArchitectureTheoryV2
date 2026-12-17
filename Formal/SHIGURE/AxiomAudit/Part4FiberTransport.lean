import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.Ariadne.FiberContractAfter
import Formal.SHIGURE.Part4.Ariadne.FiberContractApply
import Formal.SHIGURE.Part4.Ariadne.FiberContractComposite
import Formal.SHIGURE.Part4.Ariadne.FiberContractData
import Formal.SHIGURE.Part4.Ariadne.FiberSquareArrows
import Formal.SHIGURE.Part4.Ariadne.FiberSquareData
import Formal.SHIGURE.Part4.Ariadne.FiberSquareEquivalence
import Formal.SHIGURE.Part4.Ariadne.FiberSquareObjects
import Formal.SHIGURE.Part4.Ariadne.FiberTowerNative
import Formal.SHIGURE.Part4.Ariadne.FiberTowerRaised
import Formal.SHIGURE.Part4.Ariadne.FiberTowerRead
import Formal.SHIGURE.Part4.Ariadne.FiberTowerResults
import Formal.SHIGURE.Part4.Ariadne.FiberTransferClasses
import Formal.SHIGURE.Part4.Ariadne.FiberTransferData
import Formal.SHIGURE.Part4.Ariadne.FiberTransferGroups
import Formal.SHIGURE.Part4.Ariadne.FiberTransferTorsor

/-! # Kernel audit for transport of the conclusions of Theorems 11.21 and 11.22 -/

namespace SHIGURE.AxiomAudit.Part4FiberTransport

/-- The Section 11.10 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Ariadne.TowerMap.Preserves.after_defect,
  SHIGURE.Ariadne.TowerMap.Preserves.after_square,
  SHIGURE.Ariadne.Subdivision.Factor.contractReading,
  SHIGURE.Ariadne.Subdivision.Factor.contract_equivalence,
  SHIGURE.Ariadne.TowerMap.Preserves.afterReading,
  SHIGURE.Ariadne.TowerMap.Preserves.after_equivalence,
  SHIGURE.Ariadne.Subdivision.Factor.contract_defect,
  SHIGURE.Ariadne.Subdivision.Factor.contract_read_square,
  SHIGURE.Ariadne.Endpoint.map_bijective,
  SHIGURE.Ariadne.Endpoint.coordinates,
  SHIGURE.Ariadne.Endpoint.point,
  SHIGURE.Ariadne.Endpoint.triangle,
  SHIGURE.Ariadne.Endpoint.transport,
  SHIGURE.Ariadne.Endpoint.equivalence,
  SHIGURE.Ariadne.Endpoint.identifications,
  SHIGURE.Ariadne.Endpoint.objects,
  SHIGURE.Ariadne.Endpoint.object_bijective,
  SHIGURE.Ariadne.TowerMap.Preserves.nativeReading,
  SHIGURE.Ariadne.TowerMap.Preserves.native_source,
  SHIGURE.Ariadne.TowerMap.Preserves.native_target,
  SHIGURE.Ariadne.TowerMap.raised_read_bijective,
  SHIGURE.Ariadne.TowerMap.Preserves.raisedReading,
  SHIGURE.Ariadne.TowerMap.Preserves.raised_source,
  SHIGURE.Ariadne.TowerMap.Preserves.target_value,
  SHIGURE.Ariadne.TowerMap.Preserves.target_label,
  SHIGURE.Ariadne.Recovery.reading_source,
  SHIGURE.Ariadne.Recovery.reading_target,
  SHIGURE.Ariadne.Recovery.reading_label,
  SHIGURE.Ariadne.Recovery.Reading.identification,
  SHIGURE.Ariadne.TowerMap.Preserves.recover_iff,
  SHIGURE.Ariadne.TowerMap.Preserves.fiberTorsor,
  SHIGURE.Ariadne.TowerMap.Preserves.fiberAut,
  SHIGURE.Ariadne.Recovery.Reading.classes,
  SHIGURE.Ariadne.Recovery.Reading.classes_apply,
  SHIGURE.Ariadne.Recovery.Reading,
  SHIGURE.Ariadne.Recovery.reading,
  SHIGURE.Ariadne.Recovery.Reading.transfer,
  SHIGURE.Ariadne.Recovery.Reading.bijective,
  SHIGURE.Ariadne.Recovery.Reading.equivalence,
  SHIGURE.Ariadne.Recovery.Reading.nonempty_iff,
  SHIGURE.Ariadne.Recovery.Reading.automorphisms,
  SHIGURE.Ariadne.Recovery.Reading.automorphisms_apply,
  SHIGURE.Ariadne.Recovery.Reading.torsor,
  SHIGURE.Ariadne.Recovery.Reading.action
]

end SHIGURE.AxiomAudit.Part4FiberTransport

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4FiberTransport
