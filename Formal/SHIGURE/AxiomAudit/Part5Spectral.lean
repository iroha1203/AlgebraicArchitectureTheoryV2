import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part5.Arithmetic.IntegralClass
import Formal.SHIGURE.Part5.Arithmetic.IntegralCycles
import Formal.SHIGURE.Part5.Arithmetic.IntegralLattice
import Formal.SHIGURE.Part5.Arithmetic.IntegralMap
import Formal.SHIGURE.Part5.Arithmetic.IntegralQuotient
import Formal.SHIGURE.Part5.Arithmetic.IntegralSat
import Formal.SHIGURE.Part5.Arithmetic.IntegralStandard
import Formal.SHIGURE.Part5.Arithmetic.IntegralTorsion
import Formal.SHIGURE.Part5.Arithmetic.IntegralVolume
import Formal.SHIGURE.Part5.Arithmetic.LatticeHarmonic
import Formal.SHIGURE.Part5.Arithmetic.LatticeIntegral
import Formal.SHIGURE.Part5.Arithmetic.LatticeIntersection
import Formal.SHIGURE.Part5.Arithmetic.LatticeKernel
import Formal.SHIGURE.Part5.Arithmetic.LatticeQuotient
import Formal.SHIGURE.Part5.Arithmetic.LatticeSection
import Formal.SHIGURE.Part5.Arithmetic.Spectral
import Formal.SHIGURE.Part5.Arithmetic.SpectralGram
import Formal.SHIGURE.Part5.Arithmetic.SpectralImage
import Formal.SHIGURE.Part5.Arithmetic.SpectralLaplacian
import Formal.SHIGURE.Part5.Arithmetic.SpectralMul
import Formal.SHIGURE.Part5.Arithmetic.SpectralPos
import Formal.SHIGURE.Part5.Arithmetic.SpectralRestrict
import Formal.SHIGURE.Part5.Arithmetic.SpectralStandard
import Formal.SHIGURE.Part5.Arithmetic.SpectralSum
import Formal.SHIGURE.Part5.Arithmetic.SpectralTest
import Formal.SHIGURE.Part5.Arithmetic.SpectralVolume

/-! # 定理C.7 のスペクトルと格子体積の公理監査 -/

namespace SHIGURE.AxiomAudit.Part5Spectral

/-- 監査名前空間内で検査する命題。 -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.IntegerRegulator.saturatedCycle,
  SHIGURE.IntegerRegulator.embed_saturatedCycle,
  SHIGURE.IntegerRegulator.torsionClass,
  SHIGURE.IntegerRegulator.torsionClass_val,
  SHIGURE.IntegerRegulator.torsionClass_eq_zero,
  SHIGURE.IntegerRegulator.torsionClass_surjective,
  SHIGURE.IntegerRegulator.cycleLattice_eq,
  SHIGURE.IntegerRegulator.harmonicLattice_eq,
  SHIGURE.IntegerRegulator.embed,
  SHIGURE.IntegerRegulator.embed_apply,
  SHIGURE.IntegerRegulator.integralLattice,
  SHIGURE.IntegerRegulator.embed_injective,
  SHIGURE.IntegerRegulator.integralLattice_eq,
  SHIGURE.IntegerRegulator.integralLattice_full,
  SHIGURE.IntegerRegulator.realD,
  SHIGURE.IntegerRegulator.real_d_embed,
  SHIGURE.IntegerRegulator.map_integralLattice,
  SHIGURE.IntegerRegulator.map_integralLattice_le,
  SHIGURE.IntegerRegulator.discrete_map_integralLattice,
  SHIGURE.IntegerRegulator.torsionEquiv,
  SHIGURE.IntegerRegulator.torsionEquiv_mk,
  SHIGURE.IntegerRegulator.torsionOrder,
  SHIGURE.IntegerRegulator.index_eq_torsionOrder,
  SHIGURE.IntegerRegulator.saturatedImage,
  SHIGURE.IntegerRegulator.image_le_saturatedImage,
  SHIGURE.IntegerRegulator.integralRepresentative,
  SHIGURE.IntegerRegulator.embed_integralRepresentative,
  SHIGURE.IntegerRegulator.integralRepresentative_closed,
  SHIGURE.IntegerRegulator.toMatrix_realD,
  SHIGURE.IntegerRegulator.eta_realD_eq_modulus,
  SHIGURE.IntegerRegulator.volume_integralLattice_eq_one,
  SHIGURE.IntegerRegulator.embed_mem_range_iff_torsion,
  SHIGURE.IntegerRegulator.embed_mem_image_iff_class_zero,
  SHIGURE.IntegerRegulator.volume_image_eq_torsionOrder_mul,
  SHIGURE.IntegerRegulator.torsionOrder_pos,
  SHIGURE.IntegerRegulator.finite_torsion,
  SHIGURE.IntegerRegulator.Lattice.span_sat,
  SHIGURE.IntegerRegulator.Lattice.volume_harmonic,
  SHIGURE.IntegerRegulator.Lattice.gram_eq_map_transpose_mul,
  SHIGURE.IntegerRegulator.Lattice.exists_nat_volume_sq,
  SHIGURE.IntegerRegulator.discrete_of_le,
  SHIGURE.IntegerRegulator.saturated_inter,
  SHIGURE.IntegerRegulator.volume_congr,
  SHIGURE.IntegerRegulator.Lattice.span_kernel,
  SHIGURE.IntegerRegulator.Lattice.map_ker_subtype_eq,
  SHIGURE.IntegerRegulator.Lattice.latticeQuotientEquiv,
  SHIGURE.IntegerRegulator.Lattice.latticeQuotientEquiv_apply_mk,
  SHIGURE.IntegerRegulator.Lattice.relIndex_eq_card,
  SHIGURE.IntegerRegulator.Lattice.volume_product_of_span_sup,
  SHIGURE.IntegerRegulator.primeFactorValue,
  SHIGURE.IntegerRegulator.primeFactorValue_eq,
  SHIGURE.IntegerRegulator.spectrumProduct,
  SHIGURE.IntegerRegulator.spectrumProduct_eq,
  SHIGURE.IntegerRegulator.eta,
  SHIGURE.IntegerRegulator.eta_eq,
  SHIGURE.IntegerRegulator.spectrumProduct_toMatrix,
  SHIGURE.IntegerRegulator.spectrumProduct_of_injective,
  SHIGURE.IntegerRegulator.gram_map_basis,
  SHIGURE.IntegerRegulator.content_map_sq_of_injective,
  SHIGURE.IntegerRegulator.map_projected,
  SHIGURE.IntegerRegulator.volume_kernel_image,
  SHIGURE.IntegerRegulator.spectrumProduct_laplacian,
  SHIGURE.IntegerRegulator.eta_zero,
  SHIGURE.IntegerRegulator.primeFactorValue_mul,
  SHIGURE.IntegerRegulator.primeFactorValue_X_pow,
  SHIGURE.IntegerRegulator.spectrumProduct_comp,
  SHIGURE.IntegerRegulator.posSemidef_toMatrix_adjoint_comp_self,
  SHIGURE.IntegerRegulator.posSemidef_toMatrix_laplacian,
  SHIGURE.IntegerRegulator.eta_toMatrix,
  SHIGURE.IntegerRegulator.spectrumProduct_laplacian_toMatrix,
  SHIGURE.IntegerRegulator.eta_pos,
  SHIGURE.IntegerRegulator.laplacian_pos,
  SHIGURE.IntegerRegulator.restrict_ker_orthogonal_injective,
  SHIGURE.IntegerRegulator.apply_ker_orthogonalProjection,
  SHIGURE.IntegerRegulator.range_restrict_ker_orthogonal,
  SHIGURE.IntegerRegulator.eta_restrict,
  SHIGURE.IntegerRegulator.primeFactorValue_gram,
  SHIGURE.IntegerRegulator.eta_eq_modulus,
  SHIGURE.IntegerRegulator.charpoly_add_of_comp_eq_zero,
  SHIGURE.IntegerRegulator.primeFactorValue_twice,
  SHIGURE.IntegerRegulator.primeFactorValue_empty,
  SHIGURE.IntegerRegulator.volume_map_sq_of_injective
]

end SHIGURE.AxiomAudit.Part5Spectral

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part5Spectral
