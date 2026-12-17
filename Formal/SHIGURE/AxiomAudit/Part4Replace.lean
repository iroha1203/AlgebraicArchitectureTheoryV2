import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.Ariadne.ReplaceBackward
import Formal.SHIGURE.Part4.Ariadne.ReplaceCounit
import Formal.SHIGURE.Part4.Ariadne.ReplaceData
import Formal.SHIGURE.Part4.Ariadne.ReplaceEquivalence
import Formal.SHIGURE.Part4.Ariadne.ReplaceExample
import Formal.SHIGURE.Part4.Ariadne.ReplaceFull
import Formal.SHIGURE.Part4.Ariadne.ReplaceUnit

/-! # Kernel audit for unrestricted replacement in Theorem 11.9 -/

namespace SHIGURE.AxiomAudit.Part4Replace

/-- The Section 11.6 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Ariadne.Replace.reverseIso,
  SHIGURE.Ariadne.Replace.backward,
  SHIGURE.Ariadne.Replace.reverse_hom,
  SHIGURE.Ariadne.Replace.backward_matching,
  SHIGURE.Ariadne.Replace.counitAt,
  SHIGURE.Ariadne.Replace.counit,
  SHIGURE.Ariadne.Replace.essential,
  SHIGURE.Ariadne.Replace.forward,
  SHIGURE.Ariadne.Replace.internal,
  SHIGURE.Ariadne.Replace.external,
  SHIGURE.Ariadne.Replace.matching,
  SHIGURE.Ariadne.Replace.equivalence,
  SHIGURE.Ariadne.Replace.internal_map,
  SHIGURE.Ariadne.Replace.external_map,
  SHIGURE.Ariadne.Replace.twist,
  SHIGURE.Ariadne.Replace.base,
  SHIGURE.Ariadne.Replace.twist_test,
  SHIGURE.Ariadne.Replace.full,
  SHIGURE.Ariadne.Replace.faithful,
  SHIGURE.Ariadne.Replace.unit_shared,
  SHIGURE.Ariadne.Replace.unitAt,
  SHIGURE.Ariadne.Replace.unit
]

end SHIGURE.AxiomAudit.Part4Replace

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4Replace
