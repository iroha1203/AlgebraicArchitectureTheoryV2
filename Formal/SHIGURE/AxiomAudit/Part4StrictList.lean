import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.Ariadne.StrictListArrows
import Formal.SHIGURE.Part4.Ariadne.StrictListBasis
import Formal.SHIGURE.Part4.Ariadne.StrictListChart
import Formal.SHIGURE.Part4.Ariadne.StrictListComparison
import Formal.SHIGURE.Part4.Ariadne.StrictListExample
import Formal.SHIGURE.Part4.Ariadne.StrictListHom
import Formal.SHIGURE.Part4.Ariadne.StrictListLocal
import Formal.SHIGURE.Part4.Ariadne.StrictListMatch
import Formal.SHIGURE.Part4.Ariadne.StrictListObjects

/-! # Kernel audit for strict and direct enumeration in Theorem 11.7 -/

namespace SHIGURE.AxiomAudit.Part4StrictList

/-- The Section 11.4 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Ariadne.StrictList.comparisons,
  SHIGURE.Ariadne.StrictList.mem_comparisons,
  SHIGURE.Ariadne.StrictList.arrowEquiv,
  SHIGURE.Ariadne.StrictList.basisObjects,
  SHIGURE.Ariadne.StrictList.basisArrows,
  SHIGURE.Ariadne.StrictList.chartObjects,
  SHIGURE.Ariadne.StrictList.chartArrows,
  SHIGURE.Ariadne.StrictList.comparison,
  SHIGURE.Ariadne.StrictList.comparison_label,
  SHIGURE.Ariadne.StrictList.comparison_symm_label,
  SHIGURE.Ariadne.ReferenceExample.listed_pair,
  SHIGURE.Ariadne.ReferenceExample.listed_shift,
  SHIGURE.Ariadne.StrictList.target,
  SHIGURE.Ariadne.StrictList.test,
  SHIGURE.Ariadne.StrictList.localArrows,
  SHIGURE.Ariadne.StrictList.points,
  SHIGURE.Ariadne.StrictList.localObjects,
  SHIGURE.Ariadne.StrictList.correspondence,
  SHIGURE.Ariadne.StrictList.matchObjects,
  SHIGURE.Ariadne.StrictList.match_edge,
  SHIGURE.Ariadne.StrictList.families,
  SHIGURE.Ariadne.StrictList.mem_families,
  SHIGURE.Ariadne.StrictList.objectEquiv
]

end SHIGURE.AxiomAudit.Part4StrictList

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4StrictList
