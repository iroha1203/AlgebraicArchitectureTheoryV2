import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.DoubleDescent.TensorExchangeApplications
import Formal.SHIGURE.Part4.DoubleDescent.TensorExchangeDiagram
import Formal.SHIGURE.Part4.DoubleDescent.TensorExchangeExample
import Formal.SHIGURE.Part4.DoubleDescent.TensorExchangeNames
import Formal.SHIGURE.Part4.DoubleDescent.TensorExchangePieces
import Formal.SHIGURE.Part4.DoubleDescent.TensorExchangeValidity

/-! # Kernel audit for expanded tensor comparisons in Definition 10.4 -/

namespace SHIGURE.AxiomAudit.Part4TensorExchange

/-- The Section 10.2 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.TensorDomains.coefficient_tests,
  SHIGURE.TensorDomains.coefficient_exchange,
  SHIGURE.TensorDomains.diagramCut,
  SHIGURE.TensorDomains.Example.retained_contrast,
  SHIGURE.TensorDomains.Example.relation_piece,
  SHIGURE.TensorDomains.slotMap,
  SHIGURE.TensorDomains.sortMap,
  SHIGURE.TensorDomains.symbolMap,
  SHIGURE.TensorDomains.inputs_map,
  SHIGURE.TensorDomains.expandedNames,
  SHIGURE.TensorDomains.slot_covered,
  SHIGURE.TensorDomains.sort_covered,
  SHIGURE.TensorDomains.pieces,
  SHIGURE.TensorDomains.pieces_faithful,
  SHIGURE.TensorDomains.valid_iff_pieces,
  SHIGURE.TensorDomains.retain,
  SHIGURE.TensorDomains.valid_retain_iff,
  SHIGURE.TensorDomains.valid_retain
]

end SHIGURE.AxiomAudit.Part4TensorExchange

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4TensorExchange
