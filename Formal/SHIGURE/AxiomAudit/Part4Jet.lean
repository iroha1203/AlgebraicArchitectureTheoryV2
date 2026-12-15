import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.HomologicalFoundations.JetClass
import Formal.SHIGURE.Part4.HomologicalFoundations.JetRedundant
import Formal.SHIGURE.Part4.HomologicalFoundations.JetResidual
import Formal.SHIGURE.Part4.HomologicalFoundations.JetRing
import Formal.SHIGURE.Part4.HomologicalFoundations.JetTangent

/-! # Kernel audit for Example 12.3 -/

namespace SHIGURE.AxiomAudit.Part4Jet

/-- The Example 12.3 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Jet.lift_unique,
  SHIGURE.Jet.square_lift_iff,
  SHIGURE.Jet.cubicLift,
  SHIGURE.Jet.cubicLift_eps,
  SHIGURE.Jet.reduce_cubicLift,
  SHIGURE.Jet.cubicEquiv,
  SHIGURE.Jet.cubicEquiv_eps,
  SHIGURE.Jet.square_obstructed,
  SHIGURE.Jet.cube_unobstructed,
  SHIGURE.Jet.specified_contrast,
  SHIGURE.Jet.squarePresentation,
  SHIGURE.Jet.squarePresentation_ker,
  SHIGURE.Jet.redundant_span,
  SHIGURE.Jet.squareRelation,
  SHIGURE.Jet.cubeRelation,
  SHIGURE.Jet.redundant_relation,
  SHIGURE.Jet.redundant_residual,
  SHIGURE.Jet.reductionExtension,
  SHIGURE.Jet.squareAmbient,
  SHIGURE.Jet.squareAmbient_residuals,
  SHIGURE.Jet.reduce_zero_iff,
  SHIGURE.Jet.lift_iff,
  SHIGURE.Jet.lift_square,
  SHIGURE.Jet.lift_cube,
  SHIGURE.Jet.eps_square_ne,
  SHIGURE.Jet.reduce_square,
  SHIGURE.Jet.RingAt,
  SHIGURE.Jet.eps,
  SHIGURE.Jet.eps_pow,
  SHIGURE.Jet.reduce,
  SHIGURE.Jet.reduce_eps,
  SHIGURE.Jet.reduce_mk,
  SHIGURE.Jet.reduce_surjective,
  SHIGURE.Jet.top_mul,
  SHIGURE.Jet.top_injective,
  SHIGURE.Jet.origin,
  SHIGURE.Jet.origin_eps,
  SHIGURE.Jet.origin_zero_iff,
  SHIGURE.Jet.pow_zero_of_origin_zero,
  SHIGURE.Jet.originTangent,
  SHIGURE.Jet.OriginDeformation,
  SHIGURE.Jet.deformationEquivTangent,
  SHIGURE.Jet.deformationEquivTangent_apply,
  SHIGURE.Jet.tangentEquiv,
  SHIGURE.Jet.tangentEquiv_apply,
  SHIGURE.Jet.finrank_originTangent,
  SHIGURE.Jet.square_cube_tangent,
  SHIGURE.Jet.common_direction
]

end SHIGURE.AxiomAudit.Part4Jet

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4Jet
