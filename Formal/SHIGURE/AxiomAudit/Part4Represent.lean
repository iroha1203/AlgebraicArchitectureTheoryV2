import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.Ariadne.RepresentAffine
import Formal.SHIGURE.Part4.Ariadne.RepresentData
import Formal.SHIGURE.Part4.Ariadne.RepresentExample
import Formal.SHIGURE.Part4.Ariadne.RepresentHidden
import Formal.SHIGURE.Part4.Ariadne.RepresentInput
import Formal.SHIGURE.Part4.Ariadne.RepresentReference
import Formal.SHIGURE.Part4.Ariadne.RepresentRestore

/-! # Kernel audit for finite basis and reference changes in Theorem 11.7 -/

namespace SHIGURE.AxiomAudit.Part4Represent

/-- The Section 11.4 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Ariadne.Represent.to_reference,
  SHIGURE.Ariadne.Represent.to_reference_label,
  SHIGURE.Ariadne.Represent.synth,
  SHIGURE.Ariadne.Represent.analyze,
  SHIGURE.Ariadne.Represent.transform,
  SHIGURE.Ariadne.Represent.inverse,
  SHIGURE.Ariadne.Represent.synth_repr,
  SHIGURE.Ariadne.Represent.transform_apply,
  SHIGURE.Ariadne.ReferenceExample.public_algorithm,
  SHIGURE.Ariadne.Represent.hidden_coefficients,
  SHIGURE.Ariadne.Represent.hidden_label,
  SHIGURE.Ariadne.Represent.all_hidden_coefficients,
  SHIGURE.Ariadne.Represent.all_hidden_labels,
  SHIGURE.Ariadne.Represent.kernel,
  SHIGURE.Ariadne.Represent.edge,
  SHIGURE.Ariadne.Represent.vertex,
  SHIGURE.Ariadne.Represent.shift,
  SHIGURE.Ariadne.Represent.shifted,
  SHIGURE.Ariadne.Represent.unchanged,
  SHIGURE.Ariadne.Represent.from_reference,
  SHIGURE.Ariadne.Represent.from_reference_label
]

end SHIGURE.AxiomAudit.Part4Represent

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4Represent
