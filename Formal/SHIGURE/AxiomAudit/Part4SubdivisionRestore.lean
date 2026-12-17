import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.Ariadne.SubdivisionRestoreData
import Formal.SHIGURE.Part4.Ariadne.SubdivisionRestoreExample
import Formal.SHIGURE.Part4.Ariadne.SubdivisionRestoreInverse
import Formal.SHIGURE.Part4.Ariadne.SubdivisionRestoreMembers
import Formal.SHIGURE.Part4.Ariadne.SubdivisionRestorePublic

/-! # Kernel audit for generated repairs after subdivision in Theorem 11.12 -/

namespace SHIGURE.AxiomAudit.Part4SubdivisionRestore

/-- The Section 11.8 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Ariadne.Subdivision.Factor.prod_cancel,
  SHIGURE.Ariadne.Subdivision.Factor.unpack,
  SHIGURE.Ariadne.Subdivision.Factor.repack,
  SHIGURE.Ariadne.Subdivision.generated_loop,
  SHIGURE.Ariadne.Subdivision.Factor.unpack_recover,
  SHIGURE.Ariadne.Subdivision.Factor.repack_recover,
  SHIGURE.Ariadne.Subdivision.Factor.unpack_repack,
  SHIGURE.Ariadne.Subdivision.Factor.repack_unpack,
  SHIGURE.Ariadne.Subdivision.Factor.generatedIso,
  SHIGURE.Ariadne.Subdivision.Factor.membersIso,
  SHIGURE.Ariadne.Subdivision.Factor.member_relation
]

end SHIGURE.AxiomAudit.Part4SubdivisionRestore

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4SubdivisionRestore
