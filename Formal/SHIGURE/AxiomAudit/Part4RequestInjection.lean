import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.DeformationsObstructions.RequestAmbient
import Formal.SHIGURE.Part4.DeformationsObstructions.RequestBlock
import Formal.SHIGURE.Part4.DeformationsObstructions.RequestColumn
import Formal.SHIGURE.Part4.DeformationsObstructions.RequestEvaluation
import Formal.SHIGURE.Part4.DeformationsObstructions.RequestGenerators
import Formal.SHIGURE.Part4.DeformationsObstructions.RequestInjection
import Formal.SHIGURE.Part4.DeformationsObstructions.RequestLine
import Formal.SHIGURE.Part4.DeformationsObstructions.RequestQuotient
import Formal.SHIGURE.Part4.DeformationsObstructions.RequestRange
import Formal.SHIGURE.Part4.DeformationsObstructions.RequestRedundant
import Formal.SHIGURE.Part4.DeformationsObstructions.RequestSpecified
import Formal.SHIGURE.Part4.DeformationsObstructions.RequestTransport

/-! # Kernel audit for the injection on obstruction classes in Proposition 12.20 -/

namespace SHIGURE.AxiomAudit.Part4RequestInjection

/-- The Proposition 12.20 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Request.ambient,
  SHIGURE.Request.residual,
  SHIGURE.Request.frame,
  SHIGURE.Request.apply_frame,
  SHIGURE.Request.entry,
  SHIGURE.Request.representative,
  SHIGURE.Request.column,
  SHIGURE.Request.relation,
  SHIGURE.Request.generated,
  SHIGURE.Request.Dual,
  SHIGURE.Request.evaluate,
  SHIGURE.Request.evaluate_apply,
  SHIGURE.Request.injective,
  SHIGURE.Request.detect,
  SHIGURE.Request.identify,
  SHIGURE.Request.identify_apply,
  SHIGURE.Request.injection,
  SHIGURE.Request.injection_apply,
  SHIGURE.Request.faithful,
  SHIGURE.Request.Coefficient.extension,
  SHIGURE.Request.Coefficient.nil,
  SHIGURE.Request.Coefficient.put,
  SHIGURE.Request.Coefficient.put_value,
  SHIGURE.Request.Coefficient.put_bijective,
  SHIGURE.Request.Coefficient.put_smul,
  SHIGURE.Request.columnClass,
  SHIGURE.Request.embed,
  SHIGURE.Request.embed_apply,
  SHIGURE.Request.embed_injective,
  SHIGURE.Request.embed_surjective_iff,
  SHIGURE.Request.evaluated,
  SHIGURE.Request.image,
  SHIGURE.Request.Test.twice,
  SHIGURE.Request.Test.solution,
  SHIGURE.Request.Test.not_onto,
  SHIGURE.Request.Test.strict,
  SHIGURE.Request.Test.compared,
  SHIGURE.Request.identify_specified,
  SHIGURE.Request.injection_specified,
  SHIGURE.Request.Coefficient.jet_add,
  SHIGURE.Request.Coefficient.put_add,
  SHIGURE.Request.Coefficient.line,
  SHIGURE.Request.Coefficient.line_apply
]

end SHIGURE.AxiomAudit.Part4RequestInjection

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4RequestInjection
