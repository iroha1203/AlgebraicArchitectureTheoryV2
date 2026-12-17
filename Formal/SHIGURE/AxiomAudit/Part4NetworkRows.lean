import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.Ariadne.NetworkRowsArrows
import Formal.SHIGURE.Part4.Ariadne.NetworkRowsData
import Formal.SHIGURE.Part4.Ariadne.NetworkRowsDifferential
import Formal.SHIGURE.Part4.Ariadne.NetworkRowsEquivalence
import Formal.SHIGURE.Part4.Ariadne.NetworkRowsTests

/-! # Kernel audit for all corrections and arrows in Example 11.14 -/

namespace SHIGURE.AxiomAudit.Part4NetworkRows

/-- The Section 11.9 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Ariadne.Network.hom_subsingleton,
  SHIGURE.Ariadne.Network.nonempty_hom_iff_eq,
  SHIGURE.Ariadne.Network.uniqueAut,
  SHIGURE.Ariadne.Network.componentsEquiv,
  SHIGURE.Ariadne.Network.Quad,
  SHIGURE.Ariadne.Network.Pass,
  SHIGURE.Ariadne.Network.Answers,
  SHIGURE.Ariadne.Network.Repairs,
  SHIGURE.Ariadne.Network.zero_test,
  SHIGURE.Ariadne.Network.tables,
  SHIGURE.Ariadne.Network.defect,
  SHIGURE.Ariadne.Network.degree_zero,
  SHIGURE.Ariadne.Network.first_d,
  SHIGURE.Ariadne.Network.second_d,
  SHIGURE.Ariadne.Network.tableAnswers,
  SHIGURE.Ariadne.Network.answers,
  SHIGURE.Ariadne.Network.restore,
  SHIGURE.Ariadne.Network.forbidden,
  SHIGURE.Ariadne.Network.values_fixed,
  SHIGURE.Ariadne.Network.face_test
]

end SHIGURE.AxiomAudit.Part4NetworkRows

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4NetworkRows
