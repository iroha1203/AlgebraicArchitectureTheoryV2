import Formal.SHIGURE.Part5.Arithmetic.ScalarTwo

/-!
# 例C.8　整数倍の二項複体のラプラシアン

## Implementation notes

定理C.7 と同じ整数基底の実係数拡張を用いる。二つの次数の空間を同一視せず、
正規直交基底で随伴を共役転置に移して、両方の合成を計算する。
例C.8 の非零条件は調和空間の消滅に必要で、作用素の計算は零倍にも成り立つ。
-/

open Module Matrix
namespace SHIGURE.IntegerRegulator.Two
open SHIGURE.Diagnostic

/-- 例C.8 の作用素計算に使う補題。本文の一次元の標準内積と整数倍の微分を
正規直交基底とその間の行列で表す。 -/
private theorem scalar_compositions {U V : Type*}
    [NormedAddCommGroup U] [NormedAddCommGroup V]
    [InnerProductSpace ℝ U] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ U] [FiniteDimensional ℝ V]
    (m : ℤ) (a : U →ₗ[ℝ] V) (e : OrthonormalBasis (Fin 1) ℝ U)
    (f : OrthonormalBasis (Fin 1) ℝ V)
    (ha : LinearMap.toMatrix e.toBasis f.toBasis a = (scalar m).map (Int.castRingHom ℝ)) :
    a.adjoint.comp a = (m : ℝ) ^ 2 • LinearMap.id ∧
      a.comp a.adjoint = (m : ℝ) ^ 2 • LinearMap.id := by
  constructor
  · apply (LinearMap.toMatrix e.toBasis e.toBasis).injective
    rw [LinearMap.toMatrix_comp e.toBasis f.toBasis e.toBasis,
      LinearMap.toMatrix_adjoint e f, ha, map_smul, LinearMap.toMatrix_id]
    ext i j
    simp [Matrix.mul_apply, scalar, sq, Subsingleton.elim i j]
  · apply (LinearMap.toMatrix f.toBasis f.toBasis).injective
    rw [LinearMap.toMatrix_comp f.toBasis e.toBasis f.toBasis,
      LinearMap.toMatrix_adjoint e f, ha, map_smul, LinearMap.toMatrix_id]
    ext i j
    simp [Matrix.mul_apply, scalar, sq, Subsingleton.elim i j]

/-- 例C.8 の整数微分を実微分に移す補題。標準内積を表す指定整数基底の
正規直交性と整数倍の行列表示から、実係数での両合成を求める。 -/
private theorem scalar_realD_compositions {U V : Type*}
    [NormedAddCommGroup U] [NormedAddCommGroup V]
    [InnerProductSpace ℝ U] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ U] [FiniteDimensional ℝ V]
    (m : ℤ) (C : CochainComplex (ModuleCat.{0} ℤ) ℤ) (n : ℤ)
    (i : (changeRing C ℝ).X (n-1) ≃ₗ[ℝ] U)
    (j : (changeRing C ℝ).X n ≃ₗ[ℝ] V)
    (a : Basis (Fin 1) ℤ (C.X (n-1))) (b : Basis (Fin 1) ℤ (C.X n))
    (ha : Orthonormal ℝ (fun l => embed C (n-1) i (a l)))
    (hb : Orthonormal ℝ (fun l => embed C n j (b l)))
    (hd : differential C n a b = scalar m) :
    let d := realD C (n-1) n i j
    d.adjoint.comp d = (m : ℝ) ^ 2 • LinearMap.id ∧
      d.comp d.adjoint = (m : ℝ) ^ 2 • LinearMap.id := by
  have he : Orthonormal ℝ ((a.baseChange ℝ).map i) := by
    simpa only [Basis.coe_map, Function.comp_def, Basis.baseChange_apply, embed_apply] using ha
  have hf : Orthonormal ℝ ((b.baseChange ℝ).map j) := by
    simpa only [Basis.coe_map, Function.comp_def, Basis.baseChange_apply, embed_apply] using hb
  apply scalar_compositions m _ (((a.baseChange ℝ).map i).toOrthonormalBasis he)
    (((b.baseChange ℝ).map j).toOrthonormalBasis hf)
  rw [Basis.toBasis_toOrthonormalBasis, Basis.toBasis_toOrthonormalBasis, toMatrix_realD, hd]

/-- 例C.8 の実微分の両合成。整数 m を入力とし、標準内積の正規直交性は
`orthonormal`、微分の表示は `differential_eq` から得る。 -/
private theorem scalar_d_compositions (m : ℤ) :
    let a := (metric (scalar m)).d 0 1
    a.adjoint.comp a = (m : ℝ) ^ 2 • LinearMap.id ∧
      a.comp a.adjoint = (m : ℝ) ^ 2 • LinearMap.id := by
  let A := scalar m
  exact scalar_realD_compositions m (complex A) 1 ((metric A).coord 0) ((metric A).coord 1)
    (basis A 0) (basis A 1) (orthonormal A 0) (orthonormal A 1) (differential_eq A)

/-- 例C.8 の次数 0 のラプラシアン。整数 m に対し、負次数の零性は
二項複体の `outside` から従う。 -/
theorem laplacian_scalar_zero (m : ℤ) :
    Hodge.laplacian ((metric (scalar m)).d (0-1) 0) ((metric (scalar m)).d 0 (0+1)) =
      (m : ℝ) ^ 2 • LinearMap.id := by
  haveI := outside (scalar m) (0-1) (by decide)
  haveI := (metric (scalar m)).space_subsingleton (0-1)
  rw [Hodge.laplacian, show (metric (scalar m)).d (0-1) 0 = 0 from Subsingleton.elim _ _,
    LinearMap.zero_comp, zero_add]
  exact (scalar_d_compositions m).1

/-- 例C.8 の次数 1 のラプラシアン。整数 m に対し、次数 2 の零性は
二項複体の `outside` から従う。 -/
theorem laplacian_scalar_one (m : ℤ) :
    Hodge.laplacian ((metric (scalar m)).d (1-1) 1) ((metric (scalar m)).d 1 (1+1)) =
      (m : ℝ) ^ 2 • LinearMap.id := by
  haveI := outside (scalar m) (1+1) (by decide)
  haveI := (metric (scalar m)).space_subsingleton (1+1)
  rw [Hodge.laplacian, show (metric (scalar m)).d 1 (1+1) = 0 from Subsingleton.elim _ _,
    LinearMap.comp_zero, add_zero]
  exact (scalar_d_compositions m).2

end SHIGURE.IntegerRegulator.Two
