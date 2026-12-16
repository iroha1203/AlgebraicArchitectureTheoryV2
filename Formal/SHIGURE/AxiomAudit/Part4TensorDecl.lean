import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.DoubleDescent.TensorDeclChange
import Formal.SHIGURE.Part4.DoubleDescent.TensorDeclExample
import Formal.SHIGURE.Part4.DoubleDescent.TensorDeclFactor
import Formal.SHIGURE.Part4.DoubleDescent.TensorDeclField
import Formal.SHIGURE.Part4.DoubleDescent.TensorDeclRelationExample
import Formal.SHIGURE.Part4.DoubleDescent.TensorDeclRules

/-! # Kernel audit for tensor fields on declaration covers in Theorem 10.3 -/

namespace SHIGURE.AxiomAudit.Part4TensorDecl

/-- The Section 10.1 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.TensorDecl.guardedChange,
  SHIGURE.TensorDecl.Example.presentation,
  SHIGURE.TensorDecl.Example.symbol,
  SHIGURE.TensorDecl.Example.profile,
  SHIGURE.TensorDecl.Example.unit,
  SHIGURE.TensorDecl.Example.labels,
  SHIGURE.TensorDecl.Example.marked,
  SHIGURE.TensorDecl.Example.contrast,
  SHIGURE.TensorDecl.Example.data,
  SHIGURE.TensorDecl.Example.collapse,
  SHIGURE.TensorDecl.Example.recovered,
  SHIGURE.TensorDecl.factor,
  SHIGURE.TensorDecl.factor_incl,
  SHIGURE.TensorDecl.factor_value,
  SHIGURE.TensorDecl.factor_unique,
  SHIGURE.TensorDecl.factor_id,
  SHIGURE.TensorDecl.factor_comp,
  SHIGURE.TensorDecl.relation_value_unique,
  SHIGURE.TensorDecl.relation_pres_iff,
  SHIGURE.TensorDecl.QC,
  SHIGURE.TensorDecl.PartialValue,
  SHIGURE.TensorDecl.inputs,
  SHIGURE.TensorDecl.output,
  SHIGURE.TensorDecl.raise,
  SHIGURE.TensorDecl.raiseChange,
  SHIGURE.TensorDecl.total,
  SHIGURE.TensorDecl.guarded,
  SHIGURE.TensorDecl.partialOp,
  SHIGURE.TensorDecl.relation,
  SHIGURE.TensorDecl.Example.predicate,
  SHIGURE.TensorDecl.Example.carriers,
  SHIGURE.TensorDecl.Example.top,
  SHIGURE.TensorDecl.Example.bottom,
  SHIGURE.TensorDecl.Example.relation_contrast,
  SHIGURE.TensorDecl.rules,
  SHIGURE.TensorDecl.transport,
  SHIGURE.TensorDecl.isEquivalence
]

end SHIGURE.AxiomAudit.Part4TensorDecl

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4TensorDecl
