import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.Ariadne.SubdivisionSharedCandidate
import Formal.SHIGURE.Part4.Ariadne.SubdivisionSharedExample
import Formal.SHIGURE.Part4.Ariadne.SubdivisionSharedExternal
import Formal.SHIGURE.Part4.Ariadne.SubdivisionSharedFixed
import Formal.SHIGURE.Part4.Ariadne.SubdivisionSharedOperation
import Formal.SHIGURE.Part4.Ariadne.SubdivisionSharedRead
import Formal.SHIGURE.Part4.Ariadne.SubdivisionSharedUnit

/-! # Kernel audit for the strict external comparison of Theorem 11.12 -/

namespace SHIGURE.AxiomAudit.Part4SubdivisionShared

/-- The Section 11.8 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Ariadne.Subdivision.Factor.splitValue,
  SHIGURE.Ariadne.Subdivision.Factor.shrink_value,
  SHIGURE.Ariadne.Subdivision.Factor.insertZero_value,
  SHIGURE.Ariadne.Subdivision.Factor.allowed_split,
  SHIGURE.Ariadne.Subdivision.Factor.segment_distinguishes,
  SHIGURE.Ariadne.Subdivision.loop_distinguishes,
  SHIGURE.Ariadne.Subdivision.Factor.externalEquivalence,
  SHIGURE.Ariadne.Subdivision.Factor.external_shrink,
  SHIGURE.Ariadne.Subdivision.Factor.external_insertZero,
  SHIGURE.Ariadne.Subdivision.Factor.shrink_keep_lift,
  SHIGURE.Ariadne.Subdivision.Factor.shrink_keep_op,
  SHIGURE.Ariadne.Subdivision.Factor.insertZero_keep_lift,
  SHIGURE.Ariadne.Subdivision.Factor.insertZero_keep_op,
  SHIGURE.Ariadne.Subdivision.Factor.shrink_keep,
  SHIGURE.Ariadne.Subdivision.Factor.insertZero_keep,
  SHIGURE.Ariadne.Subdivision.Factor.sharedRead,
  SHIGURE.Ariadne.Subdivision.Factor.shrink_shared,
  SHIGURE.Ariadne.Subdivision.Factor.insertZero_shared,
  SHIGURE.Ariadne.Subdivision.Factor.shared_unit,
  SHIGURE.Ariadne.Subdivision.Factor.shared_counit
]

end SHIGURE.AxiomAudit.Part4SubdivisionShared

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4SubdivisionShared
