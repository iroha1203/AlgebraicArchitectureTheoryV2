import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.HomologicalFoundations.DoubleArrow
import Formal.SHIGURE.Part4.HomologicalFoundations.DoubleExact
import Formal.SHIGURE.Part4.HomologicalFoundations.DoubleExamples
import Formal.SHIGURE.Part4.HomologicalFoundations.DoubleForms
import Formal.SHIGURE.Part4.HomologicalFoundations.DoubleFunctor
import Formal.SHIGURE.Part4.HomologicalFoundations.DoubleMap
import Formal.SHIGURE.Part4.HomologicalFoundations.DoubleScalar
import Formal.SHIGURE.Part4.HomologicalFoundations.DoubleStage
import Formal.SHIGURE.Part4.HomologicalFoundations.DoubleTower
import Formal.SHIGURE.Part4.HomologicalFoundations.TransExact
import Formal.SHIGURE.Part4.HomologicalFoundations.TransExamples
import Formal.SHIGURE.Part4.HomologicalFoundations.TransInjection
import Formal.SHIGURE.Part4.HomologicalFoundations.TransMap
import Formal.SHIGURE.Part4.HomologicalFoundations.TransNatural
import Formal.SHIGURE.Part4.HomologicalFoundations.TransSequence
import Formal.SHIGURE.Part4.HomologicalFoundations.VaryAction
import Formal.SHIGURE.Part4.HomologicalFoundations.VaryExamples
import Formal.SHIGURE.Part4.HomologicalFoundations.VaryFunctor
import Formal.SHIGURE.Part4.HomologicalFoundations.VaryStage

/-! # Kernel audit for the bisimplicial sequence in comparison 3 of C.1 -/

namespace SHIGURE.AxiomAudit.Part4DoubleResolution

/-- The C.1 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Transitivity.Tower.inclusion,
  SHIGURE.Transitivity.Tower.projection,
  SHIGURE.Transitivity.pair_short_exact,
  SHIGURE.Transitivity.firstMap,
  SHIGURE.Transitivity.secondMap,
  SHIGURE.Transitivity.resolution_short_exact,
  SHIGURE.Transitivity.projection_separates,
  SHIGURE.Transitivity.Tower.lower,
  SHIGURE.Transitivity.Tower.absolute,
  SHIGURE.Transitivity.Tower.relative,
  SHIGURE.Transitivity.horizontal_id,
  SHIGURE.Transitivity.horizontal_comp,
  SHIGURE.Transitivity.pairMap_id,
  SHIGURE.Transitivity.pairMap_comp,
  SHIGURE.Transitivity.resolution,
  SHIGURE.Transitivity.horizontal,
  SHIGURE.Transitivity.target_square,
  SHIGURE.Transitivity.horizontal_base,
  SHIGURE.Transitivity.horizontal_pull,
  SHIGURE.Transitivity.upperMap,
  SHIGURE.Transitivity.pairMap,
  SHIGURE.Transitivity.polyBase,
  SHIGURE.Transitivity.polynomial_sequence,
  SHIGURE.Transitivity.firstAug,
  SHIGURE.Transitivity.target,
  SHIGURE.Transitivity.firstAug_pull,
  SHIGURE.Transitivity.upper,
  SHIGURE.Transitivity.pair,
  SHIGURE.Transitivity.pair_aug,
  SHIGURE.Transitivity.Tower,
  SHIGURE.Transitivity.Tower.Hom,
  SHIGURE.Transitivity.Tower.towerCategory,
  SHIGURE.Transitivity.Tower.over_left,
  SHIGURE.Transitivity.surjective_baseChange,
  SHIGURE.Transitivity.exact_baseChange,
  SHIGURE.Transitivity.injective_baseChange_of_leftInverse,
  SHIGURE.Transitivity.variable_ne_zero,
  SHIGURE.Transitivity.successive_variables,
  SHIGURE.Transitivity.polynomial_left_inverse,
  SHIGURE.Transitivity.Forms,
  SHIGURE.Transitivity.onForms,
  SHIGURE.Transitivity.onForms_tmul,
  SHIGURE.Transitivity.forms_ext,
  SHIGURE.Transitivity.fromBase_natural,
  SHIGURE.Transitivity.toRelative_natural,
  SHIGURE.Transitivity.onForms_id,
  SHIGURE.Transitivity.onForms_comp,
  SHIGURE.Transitivity.fromBase,
  SHIGURE.Transitivity.toRelative,
  SHIGURE.Transitivity.fromBase_tmul,
  SHIGURE.Transitivity.toRelative_tmul,
  SHIGURE.Transitivity.forms_exact,
  SHIGURE.Transitivity.forms_short_exact,
  SHIGURE.PolynomialResolution.vary_act,
  SHIGURE.PolynomialResolution.vary_pull,
  SHIGURE.PolynomialResolution.vary_augment,
  SHIGURE.PolynomialResolution.vary_collision,
  SHIGURE.PolynomialResolution.mod_two_collision,
  SHIGURE.PolynomialResolution.vary_id,
  SHIGURE.PolynomialResolution.vary_comp,
  SHIGURE.PolynomialResolution.vary,
  SHIGURE.PolynomialResolution.vary_zero,
  SHIGURE.PolynomialResolution.vary_name,
  SHIGURE.PolynomialResolution.vary_names,
  SHIGURE.PolynomialResolution.vary_C,
  SHIGURE.PolynomialResolution.vary_algebraMap,
  SHIGURE.PolynomialResolution.stage_ring_ext
]

end SHIGURE.AxiomAudit.Part4DoubleResolution

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4DoubleResolution
