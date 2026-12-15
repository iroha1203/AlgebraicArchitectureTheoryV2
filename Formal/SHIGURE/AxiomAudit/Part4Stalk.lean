import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.HomologicalFoundations.StalkAlgebra
import Formal.SHIGURE.Part4.HomologicalFoundations.StalkExamples
import Formal.SHIGURE.Part4.HomologicalFoundations.StalkField
import Formal.SHIGURE.Part4.HomologicalFoundations.StalkPresentation
import Formal.SHIGURE.Part4.HomologicalFoundations.StalkScalars
import Formal.SHIGURE.Part4.HomologicalFoundations.StalkSmooth

/-! # Kernel audit for the scheme comparison of Lemma C.2 -/

namespace SHIGURE.AxiomAudit.Part4Stalk

/-- The C.2 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.RationalPoint.essFiniteType_iff_regular,
  SHIGURE.RationalPoint.section_rational,
  SHIGURE.RationalPoint.rational_spectrum_regular,
  SHIGURE.RationalPoint.affine_line_origin,
  SHIGURE.RationalPoint.baseStalk,
  SHIGURE.RationalPoint.residue_of_isField,
  SHIGURE.RationalPoint.pointFieldEquiv,
  SHIGURE.RationalPoint.stalk_residue_bijective,
  SHIGURE.RationalPoint.finite_presentation,
  SHIGURE.RationalPoint.fraction_generators,
  SHIGURE.RationalPoint.residue_coordinates,
  SHIGURE.RationalPoint.exists_local_presentation,
  SHIGURE.RationalPoint.finrank_comp_equiv,
  SHIGURE.RationalPoint.smooth_iff_regular_residue,
  SHIGURE.RationalPoint.smooth_iff_regular
]

end SHIGURE.AxiomAudit.Part4Stalk

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4Stalk
