import Formal.SHIGURE.Part5.Arithmetic.IntegralMap
import Formal.SHIGURE.Part5.Arithmetic.SpectralStandard

/-!
# 定理C.7　指定整数基底を正規直交にした複体の規格化

## Implementation notes

同じ整数基底を実係数に拡大して微分の行列を計算し、整数格子の基底に移して
共体積を求める。内積座標自体には標準座標を要求せず、整数基底の像の正規直交性だけを使う。
有限添字の等号判定は行列表示と特性多項式のために用いる。
-/

open Module
universe u
namespace SHIGURE.IntegerRegulator
open SHIGURE.Diagnostic

variable {U V : Type*} [NormedAddCommGroup U] [NormedAddCommGroup V]
    [InnerProductSpace ℝ U] [InnerProductSpace ℝ V]
    {I J : Type*} [Fintype I] [Fintype J]
    (C : CochainComplex (ModuleCat.{u} ℤ) ℤ) (n : ℤ)
    (i : (changeRing C ℝ).X (n-1) ≃ₗ[ℝ] U)
    (j : (changeRing C ℝ).X n ≃ₗ[ℝ] V)
    (a : Basis I ℤ (C.X (n-1))) (b : Basis J ℤ (C.X n))

/-- 定理C.7 の η の比較に使う補題。本文の有限整数基底を実係数に拡大し、
内積座標に移しても、微分の行列は補題C.4 の整数行列の実係数拡張に一致する。 -/
theorem toMatrix_realD [DecidableEq I] :
    LinearMap.toMatrix ((a.baseChange ℝ).map i) ((b.baseChange ℝ).map j)
      (realD C (n-1) n i j) = (differential C n a b).map (Int.castRingHom ℝ) := by
  rw [← changeRing_toMatrix]
  ext r s
  rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply, Basis.map_apply]
  let d := (changeRing C ℝ).d (n-1) n
  let x : (changeRing C ℝ).X (n-1) := a.baseChange ℝ s
  change (b.baseChange ℝ).repr (j.symm (Hodge.differential d i j (i x))) r =
    (b.baseChange ℝ).repr (d x) r
  rw [Hodge.differential_apply, LinearEquiv.symm_apply_apply]

variable [FiniteDimensional ℝ U] [FiniteDimensional ℝ V]

/-- 定理C.7 の標準内積の場合。隣り合う次数の指定整数基底が正規直交なら、
実微分の η は補題C.4 の同じ整数微分から計算した正整数 gₙ となる。 -/
theorem eta_realD_eq_modulus [DecidableEq I] [DecidableEq J]
    (ha : Orthonormal ℝ (fun l => embed C (n-1) i (a l)))
    (hb : Orthonormal ℝ (fun l => embed C n j (b l))) :
    eta (realD C (n-1) n i j) = (modulus (differential C n a b) : ℝ) := by
  have he : Orthonormal ℝ ((a.baseChange ℝ).map i) := by
    simpa only [Basis.coe_map, Function.comp_def, Basis.baseChange_apply, embed_apply] using ha
  have hf : Orthonormal ℝ ((b.baseChange ℝ).map j) := by
    simpa only [Basis.coe_map, Function.comp_def, Basis.baseChange_apply, embed_apply] using hb
  apply eta_eq_modulus _ (((a.baseChange ℝ).map i).toOrthonormalBasis he)
    (((b.baseChange ℝ).map j).toOrthonormalBasis hf)
  rw [Basis.toBasis_toOrthonormalBasis, Basis.toBasis_toOrthonormalBasis]
  exact toMatrix_realD C n i j a b

/-- 定理C.7 の νₙ の規格化。指定整数基底の像が正規直交なら格子体積は 1。
体積に使う離散性は有限整数基底から `integralLattice_full` で得られる。 -/
theorem volume_integralLattice_eq_one [DiscreteTopology (integralLattice C n j)]
    (hb : Orthonormal ℝ (fun l => embed C n j (b l))) :
    Lattice.volume (integralLattice C n j) = 1 := by
  let e := LinearEquiv.ofInjective (embed C n j) (embed_injective C n j b)
  exact Lattice.volume_eq_one _ (b.map e) hb

end SHIGURE.IntegerRegulator
