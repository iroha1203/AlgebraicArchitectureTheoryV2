import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.DoubleDescent.NativeObjectEffective
import Formal.SHIGURE.Part4.DoubleDescent.NativeObjectEquiv
import Formal.SHIGURE.Part4.DoubleDescent.NativeObjectExample
import Formal.SHIGURE.Part4.DoubleDescent.NativeObjectLaws
import Formal.SHIGURE.Part4.DoubleDescent.NativeObjectMatching
import Formal.SHIGURE.Part4.DoubleDescent.NativeObjectOverlap
import Formal.SHIGURE.Part4.DoubleDescent.NativeObjectSwap
import Formal.SHIGURE.Part4.DoubleDescent.NativeObjectTransport
import Formal.SHIGURE.Part4.DoubleDescent.NativeObjectView

/-! # Kernel audit for effective native descent in Theorem 10.3 -/

namespace SHIGURE.AxiomAudit.Part4NativeObject

/-- The Theorem 10.3 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Inclusion.Native.local_square,
  SHIGURE.Inclusion.Native.effective,
  SHIGURE.Inclusion.Native.comparisonEssSurj,
  SHIGURE.Inclusion.Native.comparisonIsEquivalence,
  SHIGURE.Inclusion.Native.equivalence,
  SHIGURE.Inclusion.Native.writeCarrier,
  SHIGURE.Inclusion.Native.readCarrier_writeCarrier,
  SHIGURE.Inclusion.Native.pullback_writeCarrier,
  SHIGURE.Inclusion.Native.backward,
  SHIGURE.Inclusion.Native.transportIso,
  SHIGURE.Inclusion.Native.transportIso_hom_onSort,
  SHIGURE.Inclusion.Native.transportIso_inv_onSort,
  SHIGURE.Inclusion.Native.Example.interpretation,
  SHIGURE.Inclusion.Native.Example.exchange,
  SHIGURE.Inclusion.Native.Example.test,
  SHIGURE.Inclusion.Native.Example.swap_contrast,
  SHIGURE.Inclusion.Native.global_satisfies_iff,
  SHIGURE.Inclusion.Native.aligned_eq,
  SHIGURE.Inclusion.Native.aligned_square,
  SHIGURE.Inclusion.Native.matching,
  SHIGURE.Inclusion.Native.global,
  SHIGURE.Inclusion.Native.global_piece,
  SHIGURE.Inclusion.Native.localIso,
  SHIGURE.Inclusion.Native.localIso_hom,
  SHIGURE.Inclusion.Native.aligned,
  SHIGURE.Inclusion.Native.chart,
  SHIGURE.Inclusion.Native.across,
  SHIGURE.Inclusion.Native.across_hom,
  SHIGURE.Inclusion.Native.readCarrier_apply,
  SHIGURE.Inclusion.Native.component_apply,
  SHIGURE.Inclusion.Native.same_sort,
  SHIGURE.Inclusion.Native.across_sort,
  SHIGURE.Inclusion.Native.Example.duplicate,
  SHIGURE.Inclusion.Native.Example.coordinates,
  SHIGURE.Inclusion.Native.Example.label,
  SHIGURE.Inclusion.Native.Example.swapped,
  SHIGURE.Inclusion.Native.Example.bit,
  SHIGURE.Inclusion.Native.Example.swap_transition,
  SHIGURE.Inclusion.Native.Example.restored,
  SHIGURE.Inclusion.Native.readCarrier,
  SHIGURE.Inclusion.Native.readCarrier_bijective,
  SHIGURE.Inclusion.Native.transport_law,
  SHIGURE.Inclusion.Native.transported,
  SHIGURE.Inclusion.Native.forward,
  SHIGURE.Inclusion.Native.view_eq,
  SHIGURE.Inclusion.Native.strict_eq,
  SHIGURE.Inclusion.Native.strict_hom
]

end SHIGURE.AxiomAudit.Part4NativeObject

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4NativeObject
