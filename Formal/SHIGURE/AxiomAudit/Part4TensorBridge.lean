import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.DoubleDescent.TensorBridgeDomain
import Formal.SHIGURE.Part4.DoubleDescent.TensorBridgeEquivalence
import Formal.SHIGURE.Part4.DoubleDescent.TensorBridgeExample
import Formal.SHIGURE.Part4.DoubleDescent.TensorBridgeMaps
import Formal.SHIGURE.Part4.DoubleDescent.TensorBridgeRead
import Formal.SHIGURE.Part4.DoubleDescent.TensorBridgeTotal
import Formal.SHIGURE.Part4.DoubleDescent.TensorBridgeWrite
import Formal.SHIGURE.Part4.DoubleDescent.TensorBridgeWriteRound

/-! # Kernel audit for comparing the tensor presentations of Theorem 10.3 -/

namespace SHIGURE.AxiomAudit.Part4TensorBridge

/-- The Section 10.1 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.TensorBridge.partial_iff,
  SHIGURE.TensorBridge.relation_iff,
  SHIGURE.TensorBridge.fields,
  SHIGURE.TensorBridge.fields_isEquivalence,
  SHIGURE.TensorBridge.realizeIso,
  SHIGURE.TensorBridge.fromWhole,
  SHIGURE.TensorBridge.fromWhole_map,
  SHIGURE.TensorBridge.fromWhole_isEquivalence,
  SHIGURE.TensorBridge.Example.context,
  SHIGURE.TensorBridge.Example.base,
  SHIGURE.TensorBridge.Example.model,
  SHIGURE.TensorBridge.Example.read_value,
  SHIGURE.TensorBridge.Example.contrast,
  SHIGURE.TensorBridge.Example.round,
  SHIGURE.TensorBridge.Example.collapse,
  SHIGURE.TensorBridge.Example.collapse_square,
  SHIGURE.TensorBridge.Example.collapse_not_isIso,
  SHIGURE.TensorBridge.maps,
  SHIGURE.TensorBridge.readLinear,
  SHIGURE.TensorBridge.writeLinear,
  SHIGURE.TensorBridge.linearEquiv,
  SHIGURE.TensorBridge.homEquiv,
  SHIGURE.TensorBridge.LocalData,
  SHIGURE.TensorBridge.Whole,
  SHIGURE.TensorBridge.atInputs,
  SHIGURE.TensorBridge.natural,
  SHIGURE.TensorBridge.totalIso,
  SHIGURE.TensorBridge.quantityIso,
  SHIGURE.TensorBridge.relationIso,
  SHIGURE.TensorBridge.partialIso,
  SHIGURE.TensorBridge.domain,
  SHIGURE.TensorBridge.onDomain,
  SHIGURE.TensorBridge.decompose,
  SHIGURE.TensorBridge.total_iff,
  SHIGURE.TensorBridge.quantity_iff,
  SHIGURE.TensorBridge.carriers,
  SHIGURE.TensorBridge.underlying,
  SHIGURE.TensorBridge.localDomain,
  SHIGURE.TensorBridge.embedding,
  SHIGURE.TensorBridge.embedding_mono,
  SHIGURE.TensorBridge.realize,
  SHIGURE.TensorBridge.realize_total,
  SHIGURE.TensorBridge.realize_quantity,
  SHIGURE.TensorBridge.realize_inclusion,
  SHIGURE.TensorBridge.realize_value,
  SHIGURE.TensorBridge.decompose_realize
]

end SHIGURE.AxiomAudit.Part4TensorBridge

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4TensorBridge
