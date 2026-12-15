import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.HomologicalFoundations.PolynomialAction
import Formal.SHIGURE.Part4.HomologicalFoundations.PolynomialCut
import Formal.SHIGURE.Part4.HomologicalFoundations.PolynomialCycles
import Formal.SHIGURE.Part4.HomologicalFoundations.PolynomialExact
import Formal.SHIGURE.Part4.HomologicalFoundations.PolynomialExamples
import Formal.SHIGURE.Part4.HomologicalFoundations.PolynomialExtra
import Formal.SHIGURE.Part4.HomologicalFoundations.PolynomialFaces
import Formal.SHIGURE.Part4.HomologicalFoundations.PolynomialGenerators
import Formal.SHIGURE.Part4.HomologicalFoundations.PolynomialMoore
import Formal.SHIGURE.Part4.HomologicalFoundations.PolynomialResolution
import Formal.SHIGURE.Part4.HomologicalFoundations.PolynomialSimplex
import Formal.SHIGURE.Part4.HomologicalFoundations.PolynomialStage

/-! # Kernel audit for the standard simplicial polynomial resolution of C.1 and C.3 -/

namespace SHIGURE.AxiomAudit.Part4PolynomialResolution

/-- The C.1 and C.3 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.PolynomialResolution.act,
  SHIGURE.PolynomialResolution.act_zero,
  SHIGURE.PolynomialResolution.act_name,
  SHIGURE.PolynomialResolution.act_names,
  SHIGURE.PolynomialResolution.act_name_of_eq,
  SHIGURE.PolynomialResolution.stage_ext,
  SHIGURE.PolynomialResolution.act_congr,
  SHIGURE.PolynomialResolution.act_id,
  SHIGURE.PolynomialResolution.act_comp,
  SHIGURE.PolynomialResolution.cut,
  SHIGURE.PolynomialResolution.cut_lt,
  SHIGURE.PolynomialResolution.cut_le,
  SHIGURE.PolynomialResolution.cut_ext,
  SHIGURE.PolynomialResolution.cut_zero,
  SHIGURE.PolynomialResolution.cut_top,
  SHIGURE.PolynomialResolution.cut_id,
  SHIGURE.PolynomialResolution.cut_comp,
  SHIGURE.PolynomialResolution.augmentation_surjective,
  SHIGURE.PolynomialResolution.augmentation_eq_zero_iff,
  SHIGURE.PolynomialResolution.all_faces_eq_zero_iff,
  SHIGURE.PolynomialResolution.normalized,
  SHIGURE.PolynomialResolution.projection,
  SHIGURE.PolynomialResolution.incl_d_apply,
  SHIGURE.PolynomialResolution.projection_surjective,
  SHIGURE.PolynomialResolution.projection_exact,
  SHIGURE.PolynomialResolution.normalized_exact,
  SHIGURE.PolynomialResolution.normalized_exactAt,
  SHIGURE.PolynomialResolution.underlying,
  SHIGURE.PolynomialResolution.modules,
  SHIGURE.PolynomialResolution.extra,
  SHIGURE.PolynomialResolution.integer_zero_name_lift,
  SHIGURE.PolynomialResolution.cut_delta_zero,
  SHIGURE.PolynomialResolution.cut_delta_one,
  SHIGURE.PolynomialResolution.cut_delta_succ,
  SHIGURE.PolynomialResolution.cut_sigma_succ,
  SHIGURE.PolynomialResolution.cut_sigma_zero,
  SHIGURE.PolynomialResolution.first_face,
  SHIGURE.PolynomialResolution.augmentation_eval,
  SHIGURE.PolynomialResolution.second_face,
  SHIGURE.PolynomialResolution.face_name,
  SHIGURE.PolynomialResolution.degeneracy_name,
  SHIGURE.PolynomialResolution.first_degeneracy,
  SHIGURE.PolynomialResolution.incl,
  SHIGURE.PolynomialResolution.incl_injective,
  SHIGURE.PolynomialResolution.incl_zero_surjective,
  SHIGURE.PolynomialResolution.incl_range,
  SHIGURE.PolynomialResolution.incl_d,
  SHIGURE.PolynomialResolution.complex,
  SHIGURE.PolynomialResolution.stage_free,
  SHIGURE.PolynomialResolution.augmentation,
  SHIGURE.PolynomialResolution.augmentation_zero,
  SHIGURE.PolynomialResolution.exactAt_succ,
  SHIGURE.PolynomialResolution.augmentation_quasiIso,
  SHIGURE.PolynomialResolution.pull,
  SHIGURE.PolynomialResolution.pull_id,
  SHIGURE.PolynomialResolution.pull_comp,
  SHIGURE.PolynomialResolution.empty,
  SHIGURE.PolynomialResolution.pull_empty,
  SHIGURE.PolynomialResolution.polynomial,
  SHIGURE.PolynomialResolution.augmented,
  SHIGURE.PolynomialResolution.stage,
  SHIGURE.PolynomialResolution.name,
  SHIGURE.PolynomialResolution.evaluate,
  SHIGURE.PolynomialResolution.evaluate_name,
  SHIGURE.PolynomialResolution.name_zero_ne,
  SHIGURE.PolynomialResolution.names,
  SHIGURE.PolynomialResolution.names_refl,
  SHIGURE.PolynomialResolution.names_succ
]

end SHIGURE.AxiomAudit.Part4PolynomialResolution

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4PolynomialResolution
