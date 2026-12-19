import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part5.Diagnostics.HodgeBase
import Formal.SHIGURE.Part5.Diagnostics.HodgeClass
import Formal.SHIGURE.Part5.Diagnostics.HodgeCoordinates
import Formal.SHIGURE.Part5.Diagnostics.HodgeDecomposition
import Formal.SHIGURE.Part5.Diagnostics.HodgeEquiv
import Formal.SHIGURE.Part5.Diagnostics.HodgeInput
import Formal.SHIGURE.Part5.Diagnostics.HodgeKernel
import Formal.SHIGURE.Part5.Diagnostics.HodgeMinimum
import Formal.SHIGURE.Part5.Diagnostics.HodgeResidual
import Formal.SHIGURE.Part5.Diagnostics.HodgeShear
import Formal.SHIGURE.Part5.Diagnostics.HodgeTest
import Formal.SHIGURE.Part5.Diagnostics.HodgeTransport
import Formal.SHIGURE.Part5.Diagnostics.HodgeTriadMinimum
import Formal.SHIGURE.Part5.Diagnostics.HodgeTriadNorm
import Formal.SHIGURE.Part5.Diagnostics.HodgeTriadProjection
import Formal.SHIGURE.Part5.Diagnostics.HodgeTriadRead
import Formal.SHIGURE.Part5.Diagnostics.HodgeTriadTest
import Formal.SHIGURE.Part5.Diagnostics.HodgeTriangle
import Formal.SHIGURE.Part5.Diagnostics.HodgeUnitary

/-! # 定理16.16 と系16.16a の調和代表と最小残差の公理監査 -/

namespace SHIGURE.AxiomAudit.Part5Hodge

/-- 監査名前空間内で検査する命題。 -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Diagnostic.Hodge.laplacian,
  SHIGURE.Diagnostic.Hodge.laplacian_apply,
  SHIGURE.Diagnostic.Hodge.harmonic,
  SHIGURE.Diagnostic.Hodge.mem_harmonic,
  SHIGURE.Diagnostic.Hodge.energy,
  SHIGURE.Diagnostic.Hodge.harmonicCycle,
  SHIGURE.Diagnostic.Hodge.harmonicCycle_apply,
  SHIGURE.Diagnostic.Hodge.harmonicClass,
  SHIGURE.Diagnostic.Hodge.harmonicClass_apply,
  SHIGURE.Diagnostic.Hodge.projection,
  SHIGURE.Diagnostic.Hodge.projection_val,
  SHIGURE.Diagnostic.Hodge.differential,
  SHIGURE.Diagnostic.Hodge.differential_apply,
  SHIGURE.Diagnostic.Hodge.differential_comp,
  SHIGURE.Diagnostic.Hodge.decomposition_isOrtho,
  SHIGURE.Diagnostic.Hodge.decomposition_sup_eq_top,
  SHIGURE.Diagnostic.Hodge.decomposition_projections,
  SHIGURE.Diagnostic.Hodge.existsUnique_decomposition,
  SHIGURE.Diagnostic.Hodge.inner_laplacian,
  SHIGURE.Diagnostic.Hodge.harmonicClass_injective,
  SHIGURE.Diagnostic.Hodge.harmonicClass_projection,
  SHIGURE.Diagnostic.Hodge.harmonicEquiv,
  SHIGURE.Diagnostic.Hodge.harmonicEquiv_apply,
  SHIGURE.Diagnostic.Hodge.harmonicEquiv_symm_classOf,
  SHIGURE.Diagnostic.Input.hilbertCoords,
  SHIGURE.Diagnostic.Input.hilbertCoords_apply,
  SHIGURE.Diagnostic.Input.finite_coordinates,
  SHIGURE.Diagnostic.Input.harmonic_residual,
  SHIGURE.Diagnostic.Hodge.harmonic_iff,
  SHIGURE.Diagnostic.Hodge.ker_laplacian,
  SHIGURE.Diagnostic.Hodge.harmonic_eq_orthogonal,
  SHIGURE.Diagnostic.Hodge.exists_eq_add_harmonicProjection,
  SHIGURE.Diagnostic.Hodge.norm_sub_sq_eq,
  SHIGURE.Diagnostic.Hodge.isLeast_norm_sub,
  SHIGURE.Diagnostic.Hodge.projection_eq_zero_iff,
  SHIGURE.Diagnostic.Hodge.isLeast_residual,
  SHIGURE.Diagnostic.Hodge.norm_projection_eq_zero_iff,
  SHIGURE.Diagnostic.Hodge.Plane.D,
  SHIGURE.Diagnostic.Hodge.Plane.D_d_zero,
  SHIGURE.Diagnostic.Hodge.Plane.D_d_one,
  SHIGURE.Diagnostic.Hodge.Plane.isZero_D_two,
  SHIGURE.Diagnostic.Hodge.Plane.harmonic_D,
  SHIGURE.Diagnostic.Hodge.Plane.shear,
  SHIGURE.Diagnostic.Hodge.Plane.shear_axis,
  SHIGURE.Diagnostic.Hodge.Plane.shearIso,
  SHIGURE.Diagnostic.Hodge.Plane.shearIso_f_zero,
  SHIGURE.Diagnostic.Hodge.Plane.shearIso_f_one,
  SHIGURE.Diagnostic.Hodge.Plane.shearIso_apply,
  SHIGURE.Diagnostic.Hodge.Plane.shearIso_inv_apply,
  SHIGURE.Diagnostic.Hodge.Plane.shear_second,
  SHIGURE.Diagnostic.Hodge.Plane.shear_not_unitary,
  SHIGURE.Diagnostic.Hodge.Plane.shearIso_not_preserves_harmonic,
  SHIGURE.Diagnostic.Hodge.Plane.shear_not_commute_laplacian,
  SHIGURE.Diagnostic.Hodge.Plane.shear_not_commute_projection,
  SHIGURE.Diagnostic.Hodge.Plane.Space,
  SHIGURE.Diagnostic.Hodge.Plane.axis,
  SHIGURE.Diagnostic.Hodge.Plane.axis_apply,
  SHIGURE.Diagnostic.Hodge.Plane.adjoint_apply,
  SHIGURE.Diagnostic.Hodge.Plane.harmonic_axis,
  SHIGURE.Diagnostic.Hodge.Plane.second_harmonic,
  SHIGURE.Diagnostic.Hodge.Plane.sum_not_harmonic,
  SHIGURE.Diagnostic.Hodge.unitaryIso_differential,
  SHIGURE.Diagnostic.Hodge.unitaryIso_laplacian,
  SHIGURE.Diagnostic.Hodge.unitaryIso_harmonicProjection,
  SHIGURE.Diagnostic.Hodge.Triad.faces_zero,
  SHIGURE.Diagnostic.Hodge.Triad.projection_edges,
  SHIGURE.Diagnostic.Hodge.Triad.minimum_edges,
  SHIGURE.Diagnostic.Hodge.Triad.norm_flat,
  SHIGURE.Diagnostic.Hodge.Triad.norm_flat_third,
  SHIGURE.Diagnostic.Hodge.Triad.flat_mem_orthogonal,
  SHIGURE.Diagnostic.Hodge.Triad.edges_sub_flat_mem_range,
  SHIGURE.Diagnostic.Hodge.Triad.starProjection_edges,
  SHIGURE.Diagnostic.Hodge.Triad.edges_read,
  SHIGURE.Diagnostic.Hodge.Triad.triangle_pair_read,
  SHIGURE.Diagnostic.Hodge.Triad.read_first,
  SHIGURE.Diagnostic.Hodge.Triad.read_second,
  SHIGURE.Diagnostic.Hodge.Triad.period_pulse,
  SHIGURE.Diagnostic.Hodge.Triad.period_balanced,
  SHIGURE.Diagnostic.Hodge.Triad.minimum_pulse,
  SHIGURE.Diagnostic.Hodge.Triad.minimum_balanced,
  SHIGURE.Diagnostic.Hodge.Triad.balanced_attained,
  SHIGURE.Diagnostic.Hodge.Triad.Space,
  SHIGURE.Diagnostic.Hodge.Triad.vertices,
  SHIGURE.Diagnostic.Hodge.Triad.edges,
  SHIGURE.Diagnostic.Hodge.Triad.vertices_apply,
  SHIGURE.Diagnostic.Hodge.Triad.edges_apply,
  SHIGURE.Diagnostic.Hodge.Triad.incidence,
  SHIGURE.Diagnostic.Hodge.Triad.incidence_vertices,
  SHIGURE.Diagnostic.Hodge.Triad.incidence_apply,
  SHIGURE.Diagnostic.Hodge.Triad.period_edges,
  SHIGURE.Diagnostic.Hodge.Triad.flat,
  SHIGURE.Diagnostic.Hodge.Triad.flat_apply,
  SHIGURE.Diagnostic.Hodge.unitary_adjoint,
  SHIGURE.Diagnostic.Hodge.unitary_laplacian,
  SHIGURE.Diagnostic.Hodge.unitary_mem_harmonic_iff,
  SHIGURE.Diagnostic.Hodge.unitary_map_harmonic,
  SHIGURE.Diagnostic.Hodge.unitary_harmonicProjection
]

end SHIGURE.AxiomAudit.Part5Hodge

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part5Hodge
