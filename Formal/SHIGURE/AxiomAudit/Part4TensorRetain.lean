import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.DoubleDescent.TensorRetainComparison
import Formal.SHIGURE.Part4.DoubleDescent.TensorRetainComposite
import Formal.SHIGURE.Part4.DoubleDescent.TensorRetainDomains
import Formal.SHIGURE.Part4.DoubleDescent.TensorRetainExample
import Formal.SHIGURE.Part4.DoubleDescent.TensorRetainFields
import Formal.SHIGURE.Part4.DoubleDescent.TensorRetainFrames
import Formal.SHIGURE.Part4.DoubleDescent.TensorRetainInputs
import Formal.SHIGURE.Part4.DoubleDescent.TensorRetainPrimitive
import Formal.SHIGURE.Part4.DoubleDescent.TensorRetainRead
import Formal.SHIGURE.Part4.DoubleDescent.TensorRetainRebuilt
import Formal.SHIGURE.Part4.DoubleDescent.TensorRetainTotal
import Formal.SHIGURE.Part4.DoubleDescent.TensorRetainUnary

/-! # Kernel audit for retained tensor declarations in Definition 10.4 -/

namespace SHIGURE.AxiomAudit.Part4TensorRetain

/-- The Section 10.2 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.TensorBridge.retainedContext,
  SHIGURE.TensorBridge.retained_equiv,
  SHIGURE.TensorBridge.retained_map,
  SHIGURE.TensorBridge.retained_edge,
  SHIGURE.TensorBridge.three_inputs,
  SHIGURE.TensorBridge.operation_shape,
  SHIGURE.TensorBridge.keep_inclusion,
  SHIGURE.TensorBridge.Example.value_contrast,
  SHIGURE.TensorBridge.Example.retained_collapse,
  SHIGURE.TensorBridge.keep_fields,
  SHIGURE.TensorBridge.keep_relation_frame,
  SHIGURE.TensorBridge.keep_partial_frame,
  SHIGURE.TensorBridge.atInputs_comp,
  SHIGURE.TensorBridge.primitive_path,
  SHIGURE.TensorBridge.decompose_keep,
  SHIGURE.TensorBridge.keep_rebuilt,
  SHIGURE.TensorBridge.rebuiltIso,
  SHIGURE.TensorBridge.rebuilt_fixed,
  SHIGURE.TensorBridge.keep,
  SHIGURE.TensorBridge.keep_total,
  SHIGURE.TensorBridge.keep_quantity,
  SHIGURE.TensorBridge.keep_embed,
  SHIGURE.TensorBridge.keep_value
]

end SHIGURE.AxiomAudit.Part4TensorRetain

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4TensorRetain
