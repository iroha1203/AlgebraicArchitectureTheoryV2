import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part5.Geometry.RootClopen
import Formal.SHIGURE.Part5.Geometry.RootCoordinates
import Formal.SHIGURE.Part5.Geometry.RootCoordinatesTest
import Formal.SHIGURE.Part5.Geometry.RootDual
import Formal.SHIGURE.Part5.Geometry.RootEtale
import Formal.SHIGURE.Part5.Geometry.RootEvaluation
import Formal.SHIGURE.Part5.Geometry.RootLift
import Formal.SHIGURE.Part5.Geometry.RootNilpotent
import Formal.SHIGURE.Part5.Geometry.RootPoints
import Formal.SHIGURE.Part5.Geometry.RootPolynomial
import Formal.SHIGURE.Part5.Geometry.RootRepresent
import Formal.SHIGURE.Part5.Geometry.RootRestriction
import Formal.SHIGURE.Part5.Geometry.RootScheme
import Formal.SHIGURE.Part5.Geometry.RootSquare
import Formal.SHIGURE.Part5.Geometry.RootTensor
import Formal.SHIGURE.Part5.Geometry.RootJacobian
import Formal.SHIGURE.Part5.Geometry.RootKernel
import Formal.SHIGURE.Part5.Geometry.RootLocal
import Formal.SHIGURE.Part5.Geometry.RootUnique

/-! # 補題D.1 と D.6 の有限根代数の公理監査 -/

namespace SHIGURE.AxiomAudit.Part5FiniteRoot

/-- 監査名前空間内で検査する命題。 -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.FiniteRoot.exists_clopen_preimage,
  SHIGURE.FiniteRoot.exists_clopen_lift,
  SHIGURE.FiniteRoot.coordinates,
  SHIGURE.FiniteRoot.coordinates_tmul,
  SHIGURE.FiniteRoot.coordinates_map,
  SHIGURE.FiniteRoot.equations,
  SHIGURE.FiniteRoot.equations_eq,
  SHIGURE.FiniteRoot.equations_zero_iff,
  SHIGURE.FiniteRoot.testBasis,
  SHIGURE.FiniteRoot.equations_one,
  SHIGURE.FiniteRoot.equations_two,
  SHIGURE.FiniteRoot.Dual,
  SHIGURE.FiniteRoot.epsilon,
  SHIGURE.FiniteRoot.epsilon_sq,
  SHIGURE.FiniteRoot.epsilon_ne_zero,
  SHIGURE.FiniteRoot.map_epsilon,
  SHIGURE.FiniteRoot.pair,
  SHIGURE.FiniteRoot.pair_test,
  SHIGURE.FiniteRoot.values_empty,
  SHIGURE.FiniteRoot.idempotents,
  SHIGURE.FiniteRoot.coordinates_idempotents,
  SHIGURE.FiniteRoot.idempotents_comp,
  SHIGURE.FiniteRoot.lift_parameter,
  SHIGURE.FiniteRoot.etale_parameter,
  SHIGURE.FiniteRoot.value_eval₂_eq_zero,
  SHIGURE.FiniteRoot.fiberPointsEquiv,
  SHIGURE.FiniteRoot.fiberPointsEquiv_asIdeal,
  SHIGURE.FiniteRoot.comap_map_fiberPointsEquiv_asIdeal,
  SHIGURE.FiniteRoot.comap_restrict_fiberPointsEquiv,
  SHIGURE.FiniteRoot.fiberSectionsEquiv,
  SHIGURE.FiniteRoot.fiberSectionsEquiv_apply,
  SHIGURE.FiniteRoot.fiberSectionsEquiv_comap_map,
  SHIGURE.FiniteRoot.fiberSectionsEquiv_restrict,
  SHIGURE.FiniteRoot.fiberSectionsLinearEquiv,
  SHIGURE.FiniteRoot.fiberSectionsLinearEquiv_toEquiv,
  SHIGURE.FiniteRoot.fiberSectionsLinearEquiv_restrict,
  SHIGURE.FiniteRoot.rootIdempotents,
  SHIGURE.FiniteRoot.rootIdempotents_apply,
  SHIGURE.FiniteRoot.rootIdempotents_comp,
  SHIGURE.FiniteRoot.exists_etale_lift,
  SHIGURE.FiniteRoot.tensor_quotient_ker_sq,
  SHIGURE.FiniteRoot.lift_idempotent,
  SHIGURE.FiniteRoot.eval₂_eq_zero,
  SHIGURE.FiniteRoot.point,
  SHIGURE.FiniteRoot.mem_point_iff,
  SHIGURE.FiniteRoot.root_sub_mem_point_iff,
  SHIGURE.FiniteRoot.point_injective,
  SHIGURE.FiniteRoot.discreteTopology,
  SHIGURE.FiniteRoot.point_surjective,
  SHIGURE.FiniteRoot.pointsEquiv,
  SHIGURE.FiniteRoot.pointsEquiv_apply,
  SHIGURE.FiniteRoot.split,
  SHIGURE.FiniteRoot.split_eq_prod,
  SHIGURE.FiniteRoot.split_empty,
  SHIGURE.FiniteRoot.split_monic,
  SHIGURE.FiniteRoot.split_map,
  SHIGURE.FiniteRoot.finite_free,
  SHIGURE.FiniteRoot.values,
  SHIGURE.FiniteRoot.mem_values,
  SHIGURE.FiniteRoot.values_split,
  SHIGURE.FiniteRoot.values_map,
  SHIGURE.FiniteRoot.values_mono,
  SHIGURE.FiniteRoot.equations_map,
  SHIGURE.FiniteRoot.relations,
  SHIGURE.FiniteRoot.Parameter,
  SHIGURE.FiniteRoot.finitePresentation,
  SHIGURE.FiniteRoot.relations_le_ker_iff,
  SHIGURE.FiniteRoot.parameterEquiv,
  SHIGURE.FiniteRoot.parameterEquiv_apply,
  SHIGURE.FiniteRoot.parameterEquiv_symm_apply,
  SHIGURE.FiniteRoot.parameterEquiv_comp,
  SHIGURE.FiniteRoot.restrict,
  SHIGURE.FiniteRoot.restrict_of,
  SHIGURE.FiniteRoot.restrict_comp_of,
  SHIGURE.FiniteRoot.restrict_root,
  SHIGURE.FiniteRoot.restrict_mk,
  SHIGURE.FiniteRoot.restrict_surjective,
  SHIGURE.FiniteRoot.restrict_refl,
  SHIGURE.FiniteRoot.restrict_comp,
  SHIGURE.FiniteRoot.restrict_map,
  SHIGURE.FiniteRoot.split_dvd_split,
  SHIGURE.FiniteRoot.projection,
  SHIGURE.FiniteRoot.isFinite_projection,
  SHIGURE.FiniteRoot.inclusion,
  SHIGURE.FiniteRoot.isClosedImmersion_inclusion,
  SHIGURE.FiniteRoot.inclusion_projection,
  SHIGURE.FiniteRoot.inclusion_refl,
  SHIGURE.FiniteRoot.inclusion_comp,
  SHIGURE.FiniteRoot.isPullback_inclusion_map,
  SHIGURE.FiniteRoot.isEmpty_spec_one,
  SHIGURE.FiniteRoot.isFinite_projection_split,
  SHIGURE.FiniteRoot.inclusion_split,
  SHIGURE.FiniteRoot.isEmpty_spec_split,
  SHIGURE.FiniteRoot.existsUnique_lift_map,
  SHIGURE.FiniteRoot.isPushout_map,
  SHIGURE.FiniteRoot.isPullback_spec_map,
  SHIGURE.FiniteRoot.tensorEquiv,
  SHIGURE.FiniteRoot.tensorEquiv_tmul,
  SHIGURE.FiniteRoot.map_dvd_map,
  SHIGURE.FiniteRoot.tensorEquiv_map,
  SHIGURE.FiniteRoot.tensorEquiv_symm_map,
  SHIGURE.FiniteRoot.coordinates_tensorEquiv_symm_map,
  SHIGURE.FiniteRoot.equations_tensorEquiv_symm_zero_iff,
  SHIGURE.FiniteRoot.idempotent_increment,
  SHIGURE.FiniteRoot.idempotent_involutive,
  SHIGURE.FiniteRoot.jacobian,
  SHIGURE.FiniteRoot.jacobian_apply,
  SHIGURE.FiniteRoot.jacobian_symm_apply,
  SHIGURE.FiniteRoot.ker_adjoinRoot_map,
  SHIGURE.FiniteRoot.unique_root_lift,
  SHIGURE.FiniteRoot.existsUnique_root_lift,
  SHIGURE.FiniteRoot.sq_two_mul_sub_one_of_isIdempotentElem,
  SHIGURE.FiniteRoot.isUnit_add_sub_one_of_mk_eq,
  SHIGURE.FiniteRoot.idempotent_eq_of_mk_eq,
  SHIGURE.FiniteRoot.map_maximalIdeal_le_jacobson,
  SHIGURE.FiniteRoot.idempotent_eq_of_residue_eq
]

end SHIGURE.AxiomAudit.Part5FiniteRoot

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part5FiniteRoot
