import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.DoubleDescent.SheafBridgeEquivalence
import Formal.SHIGURE.Part4.DoubleDescent.SheafBridgeExample
import Formal.SHIGURE.Part4.DoubleDescent.SheafBridgeMaps
import Formal.SHIGURE.Part4.DoubleDescent.SheafBridgeNames
import Formal.SHIGURE.Part4.DoubleDescent.SheafBridgePartial
import Formal.SHIGURE.Part4.DoubleDescent.SheafBridgeRound
import Formal.SHIGURE.Part4.DoubleDescent.SheafBridgeSquares
import Formal.SHIGURE.Part4.DoubleDescent.SheafBridgeStructure
import Formal.SHIGURE.Part4.DoubleDescent.SheafBridgeTests
import Formal.SHIGURE.Part4.DoubleDescent.SheafBridgeTuple
import Formal.SHIGURE.Part4.DoubleDescent.SheafBridgeValue

/-! # Kernel audit for the Chapter 4 sheaf presentation in Theorem 10.3 -/

namespace SHIGURE.AxiomAudit.Part4SheafBridge

/-- The Theorem 10.3 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.SheafBridge.interpretation,
  SHIGURE.SheafBridge.isEquivalence,
  SHIGURE.SheafBridge.fromWhole,
  SHIGURE.SheafBridge.fromWhole_isEquivalence,
  SHIGURE.SheafBridge.comparisonIso,
  SHIGURE.SheafBridge.Example.pair,
  SHIGURE.SheafBridge.Example.contrast,
  SHIGURE.SheafBridge.partial_test,
  SHIGURE.SheafBridge.onMaps,
  SHIGURE.SheafBridge.readMap,
  SHIGURE.SheafBridge.homEquiv,
  SHIGURE.SheafBridge.includeSort,
  SHIGURE.SheafBridge.include_context,
  SHIGURE.SheafBridge.include_arity,
  SHIGURE.SheafBridge.inclusion,
  SHIGURE.SheafBridge.Pass,
  SHIGURE.SheafBridge.Pass.comp,
  SHIGURE.SheafBridge.partial_iff,
  SHIGURE.SheafBridge.decompose,
  SHIGURE.SheafBridge.preimage_hom_inv,
  SHIGURE.SheafBridge.movePartial_symm_cancel,
  SHIGURE.SheafBridge.realize_decompose,
  SHIGURE.SheafBridge.inverse_square,
  SHIGURE.SheafBridge.arrow_iff,
  SHIGURE.SheafBridge.predicate_iff,
  SHIGURE.SheafBridge.retained,
  SHIGURE.SheafBridge.LocalData,
  SHIGURE.SheafBridge.Whole,
  SHIGURE.SheafBridge.fullPartial,
  SHIGURE.SheafBridge.realize,
  SHIGURE.SheafBridge.total_iff,
  SHIGURE.SheafBridge.quantity_iff,
  SHIGURE.SheafBridge.relation_iff,
  SHIGURE.SheafBridge.tupleIso,
  SHIGURE.SheafBridge.atInputs,
  SHIGURE.SheafBridge.natural,
  SHIGURE.SheafBridge.Example.pass_contrast
]

end SHIGURE.AxiomAudit.Part4SheafBridge

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4SheafBridge
