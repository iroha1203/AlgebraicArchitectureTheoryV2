import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.DoubleDescent.RealizedLocalChange
import Formal.SHIGURE.Part4.DoubleDescent.RealizedLocalCompletion
import Formal.SHIGURE.Part4.DoubleDescent.RealizedLocalConditional
import Formal.SHIGURE.Part4.DoubleDescent.RealizedLocalCopy
import Formal.SHIGURE.Part4.DoubleDescent.RealizedLocalEndpoint
import Formal.SHIGURE.Part4.DoubleDescent.RealizedLocalExample
import Formal.SHIGURE.Part4.DoubleDescent.RealizedLocalExchange
import Formal.SHIGURE.Part4.DoubleDescent.RealizedLocalInput
import Formal.SHIGURE.Part4.DoubleDescent.RealizedLocalLaw
import Formal.SHIGURE.Part4.DoubleDescent.RealizedLocalPolynomial
import Formal.SHIGURE.Part4.DoubleDescent.RealizedLocalSheaf
import Formal.SHIGURE.Part4.DoubleDescent.RealizedLocalTensor
import Formal.SHIGURE.Part4.DoubleDescent.RealizedLocalUnit
import Formal.SHIGURE.Part4.DoubleDescent.RealizedLocalUnits

/-! # Kernel audit for realization instances of Theorem 10.8 -/

namespace SHIGURE.AxiomAudit.Part4RealizedLocal

/-- The Section 10.4 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.RealizedLocal.Input.changes,
  SHIGURE.RealizedLocal.Input.changeXi,
  SHIGURE.RealizedLocal.Input.completion_vertex,
  SHIGURE.RealizedLocal.Input.completion_fixed,
  SHIGURE.RealizedLocal.effective,
  SHIGURE.SheafGrid.copyPrimitiveInput,
  SHIGURE.SheafGrid.copyPrimitiveInput_xi,
  SHIGURE.SheafGrid.copyPrimitiveInput_forget_xi,
  SHIGURE.SheafGrid.copyPrimitiveUnits,
  SHIGURE.RealizedLocal.endpoint,
  SHIGURE.RealizedLocal.square,
  SHIGURE.RealizedLocal.marked,
  SHIGURE.RealizedLocal.Example.data,
  SHIGURE.RealizedLocal.Example.withSection,
  SHIGURE.RealizedLocal.Example.contrast,
  SHIGURE.RealizedLocal.Input.record_vertex,
  SHIGURE.RealizedLocal.Input.value_vertex,
  SHIGURE.RealizedLocal.Input,
  SHIGURE.RealizedLocal.Input.records,
  SHIGURE.RealizedLocal.Input.xi,
  SHIGURE.RealizedLocal.Input.completions,
  SHIGURE.RealizedLocal.Input.lawful,
  SHIGURE.RealizedLocal.Input.lawful_xi,
  SHIGURE.PolyGrid.primitiveInput,
  SHIGURE.PolyGrid.primitiveInput_xi,
  SHIGURE.PolyGrid.primitiveUnits,
  SHIGURE.SheafGrid.primitiveInput,
  SHIGURE.SheafGrid.primitiveInput_xi,
  SHIGURE.SheafGrid.primitiveUnits,
  SHIGURE.TensorGrid.primitiveInput,
  SHIGURE.TensorGrid.primitiveInput_xi,
  SHIGURE.TensorGrid.primitiveUnits,
  SHIGURE.RealizedLocal.unit_iff,
  SHIGURE.RealizedLocal.unit_fppf,
  SHIGURE.RealizedLocal.unit_open,
  SHIGURE.RealizedLocal.Input.units,
  SHIGURE.RealizedLocal.Input.units_xi,
  SHIGURE.RealizedLocal.Input.units_local
]

end SHIGURE.AxiomAudit.Part4RealizedLocal

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4RealizedLocal
