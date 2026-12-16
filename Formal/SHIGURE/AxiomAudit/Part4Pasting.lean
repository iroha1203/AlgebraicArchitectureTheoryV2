import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.Ariadne.PastingClosure
import Formal.SHIGURE.Part4.Ariadne.PastingComposition
import Formal.SHIGURE.Part4.Ariadne.PastingDifferential
import Formal.SHIGURE.Part4.Ariadne.PastingExample
import Formal.SHIGURE.Part4.Ariadne.PastingNegative
import Formal.SHIGURE.Part4.Ariadne.PastingPositive
import Formal.SHIGURE.Part4.Ariadne.PastingScript
import Formal.SHIGURE.Part4.Ariadne.PastingStep
import Formal.SHIGURE.Part4.Ariadne.PastingSuffix

/-! # Kernel audit for three-cell coherence and the cocycle identity of Lemma 11.3 -/

namespace SHIGURE.AxiomAudit.Part4Pasting

/-- The Section 11.1 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Ariadne.Frame.paste_eq_iff,
  SHIGURE.Ariadne.Frame.coherent_iff,
  SHIGURE.Ariadne.Frame.closed,
  SHIGURE.Ariadne.Frame.paste_central,
  SHIGURE.Ariadne.Frame.paste_comp,
  SHIGURE.Ariadne.Frame.total_comp,
  SHIGURE.Ariadne.Selection.C2,
  SHIGURE.Ariadne.Selection.C3,
  SHIGURE.Ariadne.Frame.weight_add,
  SHIGURE.Ariadne.Frame.sum,
  SHIGURE.Ariadne.Frame.sum_apply,
  SHIGURE.Ariadne.Selection.d2,
  SHIGURE.Ariadne.Selection.d2_apply,
  SHIGURE.Ariadne.ReferenceExample.round_trip,
  SHIGURE.Ariadne.ReferenceExample.closed_nonzero,
  SHIGURE.Ariadne.ReferenceExample.reflexive,
  SHIGURE.Ariadne.ReferenceExample.single,
  SHIGURE.Ariadne.ReferenceExample.single_isFinite,
  SHIGURE.Ariadne.ReferenceExample.test,
  SHIGURE.Ariadne.ReferenceExample.suffix_arrow,
  SHIGURE.Ariadne.ReferenceExample.coherent_single,
  SHIGURE.Ariadne.ReferenceExample.not_closed,
  SHIGURE.Ariadne.Frame.negative,
  SHIGURE.Ariadne.Frame.move_spec,
  SHIGURE.Ariadne.Frame.positive,
  SHIGURE.Ariadne.Frame.paste,
  SHIGURE.Ariadne.Frame.total,
  SHIGURE.Ariadne.Frame.paste_spec,
  SHIGURE.Ariadne.Frame.Coherent,
  SHIGURE.Ariadne.Frame.move,
  SHIGURE.Ariadne.Frame.weight,
  SHIGURE.Ariadne.Frame.move_central,
  SHIGURE.Ariadne.Frame.suffix,
  SHIGURE.Ariadne.Frame.suffix_spec,
  SHIGURE.Ariadne.Frame.suffix_central
]

end SHIGURE.AxiomAudit.Part4Pasting

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4Pasting
