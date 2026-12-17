import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.Ariadne.GlobalListArrows
import Formal.SHIGURE.Part4.Ariadne.GlobalListAutomorphisms
import Formal.SHIGURE.Part4.Ariadne.GlobalListBasis
import Formal.SHIGURE.Part4.Ariadne.GlobalListData
import Formal.SHIGURE.Part4.Ariadne.GlobalListExample
import Formal.SHIGURE.Part4.Ariadne.GlobalListFinite
import Formal.SHIGURE.Part4.Ariadne.GlobalListObjects
import Formal.SHIGURE.Part4.Ariadne.GlobalListRepairs
import Formal.SHIGURE.Part4.Ariadne.GlobalListScope
import Formal.SHIGURE.Part4.Ariadne.GlobalListVertices

/-! # Kernel audit for global direct enumeration in Theorem 11.7 -/

namespace SHIGURE.AxiomAudit.Part4GlobalList

/-- The Section 11.4 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Ariadne.GlobalList.labels,
  SHIGURE.Ariadne.GlobalList.mem_labels,
  SHIGURE.Ariadne.GlobalList.arrowEquiv,
  SHIGURE.Ariadne.GlobalList.arrowEquiv_vertex,
  SHIGURE.Ariadne.GlobalList.arrowEquiv_symm_val,
  SHIGURE.Ariadne.ReferenceExample.different_entries,
  SHIGURE.Ariadne.GlobalList.fromBases,
  SHIGURE.Ariadne.GlobalList.permitted,
  SHIGURE.Ariadne.GlobalList.objects,
  SHIGURE.Ariadne.GlobalList.arrows,
  SHIGURE.Ariadne.ReferenceExample.right_list,
  SHIGURE.Ariadne.GlobalList.finite_spaces,
  SHIGURE.Ariadne.GlobalList.solutions,
  SHIGURE.Ariadne.GlobalList.mem_solutions,
  SHIGURE.Ariadne.GlobalList.solutionEquiv,
  SHIGURE.Ariadne.GlobalList.repairs,
  SHIGURE.Ariadne.GlobalList.enumerate,
  SHIGURE.Ariadne.GlobalList.entry,
  SHIGURE.Ariadne.GlobalList.permitted_iff,
  SHIGURE.Ariadne.GlobalList.homFromBases
]

end SHIGURE.AxiomAudit.Part4GlobalList

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4GlobalList
