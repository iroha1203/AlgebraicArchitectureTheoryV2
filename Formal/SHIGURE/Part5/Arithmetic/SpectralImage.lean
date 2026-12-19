import Formal.SHIGURE.Part5.Arithmetic.SpectralVolume
import Formal.SHIGURE.Part5.Arithmetic.SpectralRestrict
import Formal.SHIGURE.Part5.Arithmetic.LatticeProduct
import Formal.SHIGURE.Part5.Arithmetic.LatticeIntersection
import Formal.SHIGURE.Part5.Arithmetic.LatticeKernel

/-!
# 定理C.7　微分の像と核の体積

## Implementation notes

核の直交補に制限すると単射になる。射影格子が微分で元の格子と同じ像を持つことを確認し、この制限の体積変換と補題C.6 を合わせる。除算を避ければ後で整数性の証明にも使える。
-/

open Matrix Polynomial Module
open scoped InnerProductSpace
noncomputable section
namespace SHIGURE.IntegerRegulator

variable {U V W : Type*}
    [NormedAddCommGroup U] [NormedAddCommGroup V] [NormedAddCommGroup W]
    [InnerProductSpace ℝ U] [InnerProductSpace ℝ V] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ U] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]

open Submodule Lattice
variable (a : U →ₗ[ℝ] V) (L : Submodule ℤ U)

omit [FiniteDimensional ℝ V] in
/-- 定理C.7 で核の直交補への射影を先に施しても整数格子の微分像は不変。 -/
theorem map_projected :
    (L.map ((LinearMap.ker a)ᗮ.orthogonalProjection.toLinearMap.restrictScalars ℤ)).map
        ((a.comp (LinearMap.ker a)ᗮ.subtype).restrictScalars ℤ) =
      L.map (a.restrictScalars ℤ) := by
  rw [← Submodule.map_comp]
  congr 1
  exact LinearMap.ext (apply_ker_orthogonalProjection a)

variable [DiscreteTopology L] [IsZLattice ℝ L]
    [DiscreteTopology (L.map (a.restrictScalars ℤ))]

/-- 定理C.7。整数格子への微分の像の離散性は、次の次数の整数格子への包含から従う。
核と像の体積の積の二乗を η と元の体積で表す。 -/
theorem volume_kernel_image :
    let Z := L ⊓ (LinearMap.ker a).restrictScalars ℤ
    letI : DiscreteTopology Z := discrete_of_le (show Z ≤ L from inf_le_left)
    volume (L.map (a.restrictScalars ℤ)) ^ 2 * volume Z ^ 2 =
      eta a * volume L ^ 2 := by
  let Z := L ⊓ (LinearMap.ker a).restrictScalars ℤ
  have hz : Z ≤ L := inf_le_left
  letI : DiscreteTopology Z := discrete_of_le hz
  have hs : Saturated (Z.comap L.subtype) := saturated_inter le_rfl _
  let P := L.map ((LinearMap.ker a)ᗮ.orthogonalProjection.toLinearMap.restrictScalars ℤ)
  have sp : span ℝ (Z : Set U) = LinearMap.ker a := span_kernel a L
  obtain ⟨hd, hf⟩ : ∃ _ : DiscreteTopology P, IsZLattice ℝ P := by
    have e := projected_full hz hs
    dsimp only at e
    rw [sp] at e
    exact e
  letI : DiscreteTopology P := hd
  letI : IsZLattice ℝ P := hf
  have hp : volume L = volume Z * volume P := by
    let Q := L.map ((span ℝ (Z : Set U))ᗮ.orthogonalProjection.toLinearMap.restrictScalars ℤ)
    letI : DiscreteTopology Q := (projected_full hz hs).choose
    have aux (W : Submodule ℝ U)
        [DiscreteTopology (L.map (Wᗮ.orthogonalProjection.toLinearMap.restrictScalars ℤ))]
        (e : W = LinearMap.ker a) :
        volume (L.map (Wᗮ.orthogonalProjection.toLinearMap.restrictScalars ℤ)) = volume P := by
      subst W
      rfl
    exact (volume_product hz hs).trans (congrArg (volume Z * ·) (aux _ sp))
  let f := a.comp (LinearMap.ker a)ᗮ.subtype
  have e : P.map (f.restrictScalars ℤ) = L.map (a.restrictScalars ℤ) := map_projected a L
  letI : DiscreteTopology (P.map (f.restrictScalars ℤ)) := by rw [e]; infer_instance
  have hv := volume_map_sq_of_injective f (restrict_ker_orthogonal_injective a) P
  rw [volume_congr e, show eta f = eta a from eta_restrict a] at hv
  change volume (L.map (a.restrictScalars ℤ)) ^ 2 * volume Z ^ 2 = _
  rw [hv, hp, mul_pow, mul_assoc, mul_comm (volume P ^ 2)]

end SHIGURE.IntegerRegulator
