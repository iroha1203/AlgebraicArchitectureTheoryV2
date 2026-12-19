import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part5.Arithmetic.Alternating
import Formal.SHIGURE.Part5.Arithmetic.AlternatingVolume
import Formal.SHIGURE.Part5.Arithmetic.Metric
import Formal.SHIGURE.Part5.Arithmetic.MetricBound
import Formal.SHIGURE.Part5.Arithmetic.MetricGlobal
import Formal.SHIGURE.Part5.Arithmetic.MetricInteger
import Formal.SHIGURE.Part5.Arithmetic.MetricLocal
import Formal.SHIGURE.Part5.Arithmetic.MetricOutside
import Formal.SHIGURE.Part5.Arithmetic.MetricStandard
import Formal.SHIGURE.Part5.Arithmetic.MetricTerms
import Formal.SHIGURE.Part5.Arithmetic.ScalarLaplacian
import Formal.SHIGURE.Part5.Arithmetic.ScalarProduct
import Formal.SHIGURE.Part5.Arithmetic.ScalarSpectrum
import Formal.SHIGURE.Part5.Arithmetic.ScalarTorsion
import Formal.SHIGURE.Part5.Arithmetic.ScalarTwo
import Formal.SHIGURE.Part5.Arithmetic.Triangle
import Formal.SHIGURE.Part5.Arithmetic.TriangleHarmonic
import Formal.SHIGURE.Part5.Arithmetic.TriangleInitial
import Formal.SHIGURE.Part5.Arithmetic.TriangleOne
import Formal.SHIGURE.Part5.Arithmetic.TriangleProjection
import Formal.SHIGURE.Part5.Arithmetic.TriangleRepair
import Formal.SHIGURE.Part5.Arithmetic.TriangleSpectrum
import Formal.SHIGURE.Part5.Arithmetic.TriangleTorsion
import Formal.SHIGURE.Part5.Arithmetic.TriangleZero
import Formal.SHIGURE.Part5.Arithmetic.Two
import Formal.SHIGURE.Part5.Arithmetic.TwoProduct

/-! # 定理C.7 の交互積・ねじれの上界と例C.8の公理監査 -/

namespace SHIGURE.AxiomAudit.Part5Regulator

/-- 監査名前空間内で検査する命題。 -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.IntegerRegulator.alternating_laplacian,
  SHIGURE.IntegerRegulator.alternating_volume,
  SHIGURE.IntegerRegulator.Metric,
  SHIGURE.IntegerRegulator.Metric.finiteDimensional,
  SHIGURE.IntegerRegulator.Metric.d,
  SHIGURE.IntegerRegulator.Metric.d_comp,
  SHIGURE.IntegerRegulator.Metric.lattice,
  SHIGURE.IntegerRegulator.Metric.discrete,
  SHIGURE.IntegerRegulator.Metric.full,
  SHIGURE.IntegerRegulator.Metric.discreteImage,
  SHIGURE.IntegerRegulator.Metric.product_standard,
  SHIGURE.IntegerRegulator.Metric.modulus_eq_volume,
  SHIGURE.IntegerRegulator.Metric.torsionOrder_sq_dvd,
  SHIGURE.IntegerRegulator.Metric.torsionOrder_le_sqrt,
  SHIGURE.IntegerRegulator.Metric.product_shift,
  SHIGURE.IntegerRegulator.Metric.product,
  SHIGURE.IntegerRegulator.Metric.eta_d_eq_modulus,
  SHIGURE.IntegerRegulator.Metric.exists_nat_energyProduct,
  SHIGURE.IntegerRegulator.Metric.exists_nat_lapProduct,
  SHIGURE.IntegerRegulator.Metric.exists_nat_satVol_sq,
  SHIGURE.IntegerRegulator.Metric.exists_nat_volume_cycles_sq,
  SHIGURE.IntegerRegulator.Metric.volume_image,
  SHIGURE.IntegerRegulator.Metric.volume_cycles,
  SHIGURE.IntegerRegulator.Metric.lapProduct_eq,
  SHIGURE.IntegerRegulator.Metric.image_cycles_sq,
  SHIGURE.IntegerRegulator.Metric.energyProduct_eq,
  SHIGURE.IntegerRegulator.Metric.space_subsingleton,
  SHIGURE.IntegerRegulator.Metric.covol_eq_one,
  SHIGURE.IntegerRegulator.Metric.satVol_eq_one,
  SHIGURE.IntegerRegulator.Metric.regulator_eq_one,
  SHIGURE.IntegerRegulator.Metric.energyProduct_eq_one,
  SHIGURE.IntegerRegulator.Metric.torsionOrder_eq_one,
  SHIGURE.IntegerRegulator.Metric.lapProduct_eq_one,
  SHIGURE.IntegerRegulator.Metric.satVol_eq_one_of_prev,
  SHIGURE.IntegerRegulator.Metric.torsionOrder_eq_one_of_prev,
  SHIGURE.IntegerRegulator.Metric.standard,
  SHIGURE.IntegerRegulator.Metric.standard_orthonormal,
  SHIGURE.IntegerRegulator.Metric.standard_volume,
  SHIGURE.IntegerRegulator.Metric.cycles,
  SHIGURE.IntegerRegulator.Metric.sat,
  SHIGURE.IntegerRegulator.Metric.image,
  SHIGURE.IntegerRegulator.Metric.discreteCycles,
  SHIGURE.IntegerRegulator.Metric.discreteSat,
  SHIGURE.IntegerRegulator.Metric.projected,
  SHIGURE.IntegerRegulator.Metric.projected_eq,
  SHIGURE.IntegerRegulator.Metric.projected_full_volume,
  SHIGURE.IntegerRegulator.Metric.discreteProjected,
  SHIGURE.IntegerRegulator.Metric.fullProjected,
  SHIGURE.IntegerRegulator.Metric.regulator,
  SHIGURE.IntegerRegulator.Metric.covol,
  SHIGURE.IntegerRegulator.Metric.satVol,
  SHIGURE.IntegerRegulator.Metric.energyProduct,
  SHIGURE.IntegerRegulator.Metric.lapProduct,
  SHIGURE.IntegerRegulator.Two.laplacian_scalar_zero,
  SHIGURE.IntegerRegulator.Two.laplacian_scalar_one,
  SHIGURE.IntegerRegulator.Two.harmonic_scalar_zero,
  SHIGURE.IntegerRegulator.Two.harmonic_scalar_one,
  SHIGURE.IntegerRegulator.Two.regulator_scalar_zero,
  SHIGURE.IntegerRegulator.Two.regulator_scalar_one,
  SHIGURE.IntegerRegulator.Two.lapProduct_scalar,
  SHIGURE.IntegerRegulator.Two.regulator_product_scalar,
  SHIGURE.IntegerRegulator.Two.charpoly_gram_scalar,
  SHIGURE.IntegerRegulator.Two.modulus_scalar,
  SHIGURE.IntegerRegulator.Two.energyProduct_scalar,
  SHIGURE.IntegerRegulator.Two.scalarResidue,
  SHIGURE.IntegerRegulator.Two.scalarResidue_surjective,
  SHIGURE.IntegerRegulator.Two.ker_classOf_scalar,
  SHIGURE.IntegerRegulator.Two.scalarClassEquiv,
  SHIGURE.IntegerRegulator.Two.scalarClassEquiv_classOf,
  SHIGURE.IntegerRegulator.Two.torsion_scalar_eq_top,
  SHIGURE.IntegerRegulator.Two.scalarTorsionEquiv,
  SHIGURE.IntegerRegulator.Two.scalarTorsionEquiv_apply,
  SHIGURE.IntegerRegulator.Two.torsionOrder_scalar,
  SHIGURE.IntegerRegulator.Two.scalar,
  SHIGURE.IntegerRegulator.Two.scalar_apply,
  SHIGURE.IntegerRegulator.Two.scalar_range,
  SHIGURE.IntegerRegulator.Two.scalar_injective,
  SHIGURE.IntegerRegulator.Two.triangle,
  SHIGURE.IntegerRegulator.Two.triangle_apply,
  SHIGURE.IntegerRegulator.Two.triangle_period,
  SHIGURE.IntegerRegulator.Two.triangle_test,
  SHIGURE.IntegerRegulator.Two.edgeEmbed,
  SHIGURE.IntegerRegulator.Two.inner_diagonal,
  SHIGURE.IntegerRegulator.Two.edgeHarmonic,
  SHIGURE.IntegerRegulator.Two.diagonal_mem,
  SHIGURE.IntegerRegulator.Two.projected_of_prev,
  SHIGURE.IntegerRegulator.Two.projected_zero_triangle,
  SHIGURE.IntegerRegulator.Two.projected_one_triangle,
  SHIGURE.IntegerRegulator.Two.inner_third,
  SHIGURE.IntegerRegulator.Two.regulator_one_triangle,
  SHIGURE.IntegerRegulator.Two.product_triangle,
  SHIGURE.IntegerRegulator.Two.third,
  SHIGURE.IntegerRegulator.Two.third_val,
  SHIGURE.IntegerRegulator.Two.projection_of_range,
  SHIGURE.IntegerRegulator.Two.projection_difference,
  SHIGURE.IntegerRegulator.Two.projection_triangle,
  SHIGURE.IntegerRegulator.Two.triangle_rationalRepair,
  SHIGURE.IntegerRegulator.Two.triangle_rationalRepair_den_dvd,
  SHIGURE.IntegerRegulator.Two.triangle_rationalRepair_den_three,
  SHIGURE.IntegerRegulator.Two.gram_triangle,
  SHIGURE.IntegerRegulator.Two.charpoly_gram_triangle,
  SHIGURE.IntegerRegulator.Two.nonzero_eigenvalues_triangle,
  SHIGURE.IntegerRegulator.Two.modulus_triangle,
  SHIGURE.IntegerRegulator.Two.energyProduct_triangle,
  SHIGURE.IntegerRegulator.Two.mem_range_triangle_iff,
  SHIGURE.IntegerRegulator.Two.triangle_range_saturated,
  SHIGURE.IntegerRegulator.Two.isTorsionFree_triangle,
  SHIGURE.IntegerRegulator.Two.torsionOrder_triangle,
  SHIGURE.IntegerRegulator.Two.ker_triangle,
  SHIGURE.IntegerRegulator.Two.cycles_zero_triangle,
  SHIGURE.IntegerRegulator.Two.inner_ones,
  SHIGURE.IntegerRegulator.Two.volume_of_span_singleton,
  SHIGURE.IntegerRegulator.Two.regulator_zero_triangle,
  SHIGURE.IntegerRegulator.Two.row,
  SHIGURE.IntegerRegulator.Two.complex,
  SHIGURE.IntegerRegulator.Two.outside,
  SHIGURE.IntegerRegulator.Two.width,
  SHIGURE.IntegerRegulator.Two.basis,
  SHIGURE.IntegerRegulator.Two.metric,
  SHIGURE.IntegerRegulator.Two.orthonormal,
  SHIGURE.IntegerRegulator.Two.differential_eq,
  SHIGURE.IntegerRegulator.Two.energyProduct_zero,
  SHIGURE.IntegerRegulator.Two.energyProduct_one,
  SHIGURE.IntegerRegulator.Two.lapProduct_one,
  SHIGURE.IntegerRegulator.Two.product
]

end SHIGURE.AxiomAudit.Part5Regulator

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part5Regulator
