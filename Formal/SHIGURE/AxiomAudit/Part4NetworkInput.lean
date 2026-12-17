import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.Ariadne.NetworkInputData
import Formal.SHIGURE.Part4.Ariadne.NetworkInputLayout
import Formal.SHIGURE.Part4.Ariadne.NetworkInputOperations
import Formal.SHIGURE.Part4.Ariadne.NetworkInputRecovery
import Formal.SHIGURE.Part4.Ariadne.NetworkInputWords

/-! # Kernel audit for the six loops of Example 11.14 -/

namespace SHIGURE.AxiomAudit.Part4NetworkInput

/-- The Section 11.9 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Ariadne.Network.Name,
  SHIGURE.Ariadne.Network.p,
  SHIGURE.Ariadne.Network.loop,
  SHIGURE.Ariadne.Network.name,
  SHIGURE.Ariadne.Network.loop_name,
  SHIGURE.Ariadne.Network.cells,
  SHIGURE.Ariadne.Network.finite_cells,
  SHIGURE.Ariadne.Network.fixed,
  SHIGURE.Ariadne.Network.design,
  SHIGURE.Ariadne.Network.always,
  SHIGURE.Ariadne.Network.b,
  SHIGURE.Ariadne.Network.c,
  SHIGURE.Ariadne.Network.distinct,
  SHIGURE.Ariadne.Network.candidates,
  SHIGURE.Ariadne.Network.scopes,
  SHIGURE.Ariadne.Network.F,
  SHIGURE.Ariadne.Network.ops,
  SHIGURE.Ariadne.Network.aligned,
  SHIGURE.Ariadne.Network.diagram,
  SHIGURE.Ariadne.Network.unchanged,
  SHIGURE.Ariadne.Network.compare_id,
  SHIGURE.Ariadne.Network.law,
  SHIGURE.Ariadne.Network.coherent,
  SHIGURE.Ariadne.Network.actual_corrected,
  SHIGURE.Ariadne.Network.read_values,
  SHIGURE.Ariadne.Network.all_values,
  SHIGURE.Ariadne.Network.change_input,
  SHIGURE.Ariadne.Network.values,
  SHIGURE.Ariadne.Network.corrected,
  SHIGURE.Ariadne.Network.first_word,
  SHIGURE.Ariadne.Network.reflected_word,
  SHIGURE.Ariadne.Network.straight_word,
  SHIGURE.Ariadne.Network.inputs
]

end SHIGURE.AxiomAudit.Part4NetworkInput

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4NetworkInput
