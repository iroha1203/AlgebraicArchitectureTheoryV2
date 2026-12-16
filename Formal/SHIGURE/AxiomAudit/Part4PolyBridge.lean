import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.DoubleDescent.PolyBridgeCollapse
import Formal.SHIGURE.Part4.DoubleDescent.PolyBridgeEquivalence
import Formal.SHIGURE.Part4.DoubleDescent.PolyBridgeExample
import Formal.SHIGURE.Part4.DoubleDescent.PolyBridgeInputs
import Formal.SHIGURE.Part4.DoubleDescent.PolyBridgeMaps
import Formal.SHIGURE.Part4.DoubleDescent.PolyBridgeRead
import Formal.SHIGURE.Part4.DoubleDescent.PolyBridgeSquare
import Formal.SHIGURE.Part4.DoubleDescent.PolyBridgeTests
import Formal.SHIGURE.Part4.DoubleDescent.PolyBridgeWrite

/-! # Kernel audit for polynomial coefficient and declaration categories in Theorem 10.3 -/

namespace SHIGURE.AxiomAudit.Part4PolyBridge

/-- The Section 10.1 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.PolyBridge.Example.model,
  SHIGURE.PolyBridge.Example.identify,
  SHIGURE.PolyBridge.Example.lifted,
  SHIGURE.PolyBridge.Example.recovered_collapse,
  SHIGURE.PolyBridge.realize_decompose,
  SHIGURE.PolyBridge.fields,
  SHIGURE.PolyBridge.fields_isEquivalence,
  SHIGURE.PolyBridge.fromWhole,
  SHIGURE.PolyBridge.fromWhole_map,
  SHIGURE.PolyBridge.fromWhole_isEquivalence,
  SHIGURE.PolyBridge.Example.read,
  SHIGURE.PolyBridge.Example.contrast,
  SHIGURE.PolyBridge.Example.repeated,
  SHIGURE.PolyBridge.positions,
  SHIGURE.PolyBridge.atInputs,
  SHIGURE.PolyBridge.natural,
  SHIGURE.PolyBridge.maps,
  SHIGURE.PolyBridge.readHom,
  SHIGURE.PolyBridge.writeHom,
  SHIGURE.PolyBridge.homEquiv,
  SHIGURE.PolyBridge.noRelations,
  SHIGURE.PolyBridge.noPartial,
  SHIGURE.PolyBridge.bounds,
  SHIGURE.PolyBridge.theory,
  SHIGURE.PolyBridge.Whole,
  SHIGURE.PolyBridge.LocalData,
  SHIGURE.PolyBridge.readValue,
  SHIGURE.PolyBridge.bundle,
  SHIGURE.PolyBridge.totalIso,
  SHIGURE.PolyBridge.quantityIso,
  SHIGURE.PolyBridge.decompose,
  SHIGURE.PolyBridge.readValue_app,
  SHIGURE.PolyBridge.readValue_twice,
  SHIGURE.PolyBridge.square_iff,
  SHIGURE.PolyBridge.total_iff,
  SHIGURE.PolyBridge.quantity_iff,
  SHIGURE.PolyBridge.carriers,
  SHIGURE.PolyBridge.writeTotal,
  SHIGURE.PolyBridge.writeQuantity,
  SHIGURE.PolyBridge.realize,
  SHIGURE.PolyBridge.decompose_realize_total,
  SHIGURE.PolyBridge.decompose_realize_quantity,
  SHIGURE.PolyBridge.decompose_realize
]

end SHIGURE.AxiomAudit.Part4PolyBridge

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4PolyBridge
