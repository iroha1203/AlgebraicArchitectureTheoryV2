import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.Ariadne.CycleClassAut
import Formal.SHIGURE.Part4.Ariadne.CycleClassClasses
import Formal.SHIGURE.Part4.Ariadne.CycleClassData
import Formal.SHIGURE.Part4.Ariadne.CycleClassMoves
import Formal.SHIGURE.Part4.Ariadne.CycleClassRepresent

/-! # Kernel audit for classification of the cycle in Example 11.16 -/

namespace SHIGURE.AxiomAudit.Part4CycleClass

/-- The Section 11.9 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Ariadne.RoundTrip.autEquiv,
  SHIGURE.Ariadne.RoundTrip.autEquiv_apply,
  SHIGURE.Ariadne.RoundTrip.autEquiv_symm_apply,
  SHIGURE.Ariadne.RoundTrip.classify,
  SHIGURE.Ariadne.RoundTrip.classify_injective,
  SHIGURE.Ariadne.RoundTrip.classEquiv,
  SHIGURE.Ariadne.RoundTrip.class_apply,
  SHIGURE.Ariadne.RoundTrip.changeMap,
  SHIGURE.Ariadne.RoundTrip.Fixed,
  SHIGURE.Ariadne.RoundTrip.Classes,
  SHIGURE.Ariadne.RoundTrip.project,
  SHIGURE.Ariadne.RoundTrip.project_eq,
  SHIGURE.Ariadne.RoundTrip.mem_fixed,
  SHIGURE.Ariadne.RoundTrip.lift_shift,
  SHIGURE.Ariadne.RoundTrip.invariant,
  SHIGURE.Ariadne.RoundTrip.same_class,
  SHIGURE.Ariadne.RoundTrip.empty_unique,
  SHIGURE.Ariadne.RoundTrip.onReturn,
  SHIGURE.Ariadne.RoundTrip.return_value,
  SHIGURE.Ariadne.RoundTrip.normalize,
  SHIGURE.Ariadne.RoundTrip.onOutward,
  SHIGURE.Ariadne.RoundTrip.result_onto
]

end SHIGURE.AxiomAudit.Part4CycleClass

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4CycleClass
