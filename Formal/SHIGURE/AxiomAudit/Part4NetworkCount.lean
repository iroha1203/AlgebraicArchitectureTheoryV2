import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.Ariadne.NetworkCountNine
import Formal.SHIGURE.Part4.Ariadne.NetworkCountReflection
import Formal.SHIGURE.Part4.Ariadne.NetworkCountSigns
import Formal.SHIGURE.Part4.Ariadne.NetworkCountStraight
import Formal.SHIGURE.Part4.Ariadne.NetworkCountTable
import Formal.SHIGURE.Part4.Ariadne.NetworkCountUpdate

/-! # Kernel audit for all solutions and counts in Example 11.14 -/

namespace SHIGURE.AxiomAudit.Part4NetworkCount

/-- The Section 11.9 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Ariadne.Network.entry,
  SHIGURE.Ariadne.Network.nine,
  SHIGURE.Ariadne.Network.none_input,
  SHIGURE.Ariadne.Network.reflectedNone,
  SHIGURE.Ariadne.Network.reflectedB,
  SHIGURE.Ariadne.Network.reflectedC,
  SHIGURE.Ariadne.Network.reflectedAll,
  SHIGURE.Ariadne.Network.twice,
  SHIGURE.Ariadne.Network.reflected,
  SHIGURE.Ariadne.Network.straight,
  SHIGURE.Ariadne.Network.straightNone,
  SHIGURE.Ariadne.Network.straightB,
  SHIGURE.Ariadne.Network.straightC,
  SHIGURE.Ariadne.Network.straightAll,
  SHIGURE.Ariadne.Network.columns,
  SHIGURE.Ariadne.Network.counts,
  SHIGURE.Ariadne.Network.classes,
  SHIGURE.Ariadne.Network.finite_repairs,
  SHIGURE.Ariadne.Network.class_table,
  SHIGURE.Ariadne.Network.first_count,
  SHIGURE.Ariadne.Network.original_counts,
  SHIGURE.Ariadne.Network.changed_counts,
  SHIGURE.Ariadne.Network.updated
]

end SHIGURE.AxiomAudit.Part4NetworkCount

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4NetworkCount
