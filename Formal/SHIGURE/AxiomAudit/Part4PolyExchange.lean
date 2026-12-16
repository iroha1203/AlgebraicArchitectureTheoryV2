import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.DoubleDescent.PolyExchangeCanonical
import Formal.SHIGURE.Part4.DoubleDescent.PolyExchangeCoherence
import Formal.SHIGURE.Part4.DoubleDescent.PolyExchangeExample
import Formal.SHIGURE.Part4.DoubleDescent.PolyExchangeFields
import Formal.SHIGURE.Part4.DoubleDescent.PolyExchangeInputs
import Formal.SHIGURE.Part4.DoubleDescent.PolyExchangeMaps
import Formal.SHIGURE.Part4.DoubleDescent.PolyExchangeRestriction
import Formal.SHIGURE.Part4.DoubleDescent.PolyExchangeValues

/-! # Kernel audit for polynomial restriction exchange in Theorem 10.6 -/

namespace SHIGURE.AxiomAudit.Part4PolyExchange

/-- The Section 10.3 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.PolyBridge.exchangeAt_eq,
  SHIGURE.PolyBridge.exchangeAt_pullbackId,
  SHIGURE.PolyBridge.exchangeAt_pullbackComp,
  SHIGURE.PolyBridge.Example.exchange_collapse,
  SHIGURE.PolyBridge.pull_total,
  SHIGURE.PolyBridge.pull_quantity,
  SHIGURE.PolyBridge.atInputs_pull,
  SHIGURE.PolyBridge.exchangeAt,
  SHIGURE.PolyBridge.exchangeAt_hom,
  SHIGURE.PolyBridge.exchangeAt_inv,
  SHIGURE.PolyBridge.exchange,
  SHIGURE.PolyBridge.pulled_total,
  SHIGURE.PolyBridge.pulled_quantity,
  SHIGURE.PolyBridge.reduct_pull,
  SHIGURE.PolyBridge.pullOperation,
  SHIGURE.PolyBridge.read_pull
]

end SHIGURE.AxiomAudit.Part4PolyExchange

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4PolyExchange
