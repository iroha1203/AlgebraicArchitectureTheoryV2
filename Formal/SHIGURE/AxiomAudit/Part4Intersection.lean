import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.HomologicalFoundations.IntersectionCoker
import Formal.SHIGURE.Part4.HomologicalFoundations.IntersectionExamples
import Formal.SHIGURE.Part4.HomologicalFoundations.IntersectionGain
import Formal.SHIGURE.Part4.HomologicalFoundations.IntersectionKernel
import Formal.SHIGURE.Part4.HomologicalFoundations.IntersectionMap
import Formal.SHIGURE.Part4.HomologicalFoundations.IntersectionNatural
import Formal.SHIGURE.Part4.HomologicalFoundations.IntersectionPair
import Formal.SHIGURE.Part4.HomologicalFoundations.IntersectionScalar
import Formal.SHIGURE.Part4.HomologicalFoundations.IntersectionTor

/-! # Kernel audit for Proposition C.10 and intersection increments -/

namespace SHIGURE.AxiomAudit.Part4Intersection

/-- The C.10 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Intersection.Coker,
  SHIGURE.Intersection.Kernel,
  SHIGURE.Intersection.cokerEquiv,
  SHIGURE.Intersection.cokerEquiv_mk,
  SHIGURE.Intersection.cokerMap,
  SHIGURE.Intersection.cokerEquiv_natural,
  SHIGURE.Intersection.horizontalLine,
  SHIGURE.Intersection.slopeTwoLine,
  SHIGURE.Intersection.horizontalLine_inf_slopeTwoLine,
  SHIGURE.Intersection.gain_zmod_two_nontrivial,
  SHIGURE.Intersection.torQuot_zmod_two_nontrivial,
  SHIGURE.Intersection.gain_int_subsingleton,
  SHIGURE.Intersection.numerator,
  SHIGURE.Intersection.denominator,
  SHIGURE.Intersection.portion,
  SHIGURE.Intersection.portionEquiv,
  SHIGURE.Intersection.Gain,
  SHIGURE.Intersection.baseChange_inf_le,
  SHIGURE.Intersection.gainEquiv,
  SHIGURE.Intersection.gainEquiv_mk,
  SHIGURE.Intersection.ker_mkQ_baseChange,
  SHIGURE.Intersection.diagonal_kernel,
  SHIGURE.Intersection.sup_le_comap_sup,
  SHIGURE.Intersection.diagonal_natural,
  SHIGURE.Intersection.difference_natural,
  SHIGURE.Intersection.pairMap,
  SHIGURE.Intersection.pairMap_τ₁_mk,
  SHIGURE.Intersection.pair_hom_ext,
  SHIGURE.Intersection.pairMap_id,
  SHIGURE.Intersection.pairMap_comp,
  SHIGURE.Intersection.portionMap,
  SHIGURE.Intersection.portion_rep,
  SHIGURE.Intersection.baseChange_preserves,
  SHIGURE.Intersection.numeratorMap,
  SHIGURE.Intersection.gainMap,
  SHIGURE.Intersection.gainMap_mk,
  SHIGURE.Intersection.gainEquiv_natural,
  SHIGURE.Intersection.intersectionTor_natural,
  SHIGURE.Intersection.diagonal,
  SHIGURE.Intersection.difference,
  SHIGURE.Intersection.diagonal_mk,
  SHIGURE.Intersection.difference_mk,
  SHIGURE.Intersection.diagonal_injective,
  SHIGURE.Intersection.difference_surjective,
  SHIGURE.Intersection.pair_exact,
  SHIGURE.Intersection.pair,
  SHIGURE.Intersection.pair_shortExact,
  SHIGURE.Intersection.torZero_first,
  SHIGURE.Intersection.connecting_first,
  SHIGURE.Intersection.tensor_smul,
  SHIGURE.Intersection.intersectionTor_smul,
  SHIGURE.Intersection.TorQuot,
  SHIGURE.Intersection.intersectionTor,
  SHIGURE.Intersection.intersectionTor_symm_mk
]

end SHIGURE.AxiomAudit.Part4Intersection

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4Intersection
