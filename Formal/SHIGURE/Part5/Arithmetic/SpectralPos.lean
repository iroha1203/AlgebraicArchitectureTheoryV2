import Formal.SHIGURE.Part5.Arithmetic.Spectral

/-!
# 定理C.7　η とラプラシアンの非零固有値の積の正値性

## Implementation notes

定理C.7 で指定した内積に対する正規直交基底を使い、随伴を行列の共役転置に移す。
指定整数基底の正規直交性を仮定すると一般の内積を扱えないので、比較式は任意の
正規直交基底で示し、正値性の証明では有限次元性から基底を選ぶ。
半正定値性には二つの微分の合成が零という条件も不要である。
実数の `StarOrderedRing` は `ComplexOrder` で有効にする。基底の有限添字に対する
等号判定は行列と固有値列の表示に用い、正値性の主張では `Fin` のものを使う。
-/

open Matrix SHIGURE.Diagnostic
open scoped ComplexOrder
noncomputable section
namespace SHIGURE.IntegerRegulator

variable {U V W I : Type*} [Fintype I] [DecidableEq I]
    [NormedAddCommGroup U] [NormedAddCommGroup V] [NormedAddCommGroup W]
    [InnerProductSpace ℝ U] [InnerProductSpace ℝ V] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ U] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]

/-- 定理C.7 の η のための補題。有限次元実内積空間の微分を任意の正規直交基底で
表すと、随伴との合成は Gram 行列になるので半正定値である。 -/
theorem posSemidef_toMatrix_adjoint_comp_self (a : U →ₗ[ℝ] V) (e : OrthonormalBasis I ℝ U) :
    (LinearMap.toMatrix e.toBasis e.toBasis (a.adjoint.comp a)).PosSemidef := by
  let f := stdOrthonormalBasis ℝ V
  rw [LinearMap.toMatrix_comp e.toBasis f.toBasis e.toBasis, LinearMap.toMatrix_adjoint e f]
  exact posSemidef_conjTranspose_mul_self _

/-- 定理C.7 の Δ のための補題。指定内積での正規直交基底を選ぶと、
定理16.16 のラプラシアンは隣り合う微分から作る二つの半正定値行列の和になる。 -/
theorem posSemidef_toMatrix_laplacian (a : U →ₗ[ℝ] V) (b : V →ₗ[ℝ] W)
    (e : OrthonormalBasis I ℝ V) :
    (LinearMap.toMatrix e.toBasis e.toBasis (Hodge.laplacian a b)).PosSemidef := by
  change (LinearMap.toMatrix e.toBasis e.toBasis
    (a.comp a.adjoint + b.adjoint.comp b)).PosSemidef
  rw [map_add]
  have ha := posSemidef_toMatrix_adjoint_comp_self a.adjoint e
  rw [LinearMap.adjoint_adjoint] at ha
  exact ha.add (posSemidef_toMatrix_adjoint_comp_self b e)

/-- 定理C.7 の η と補題C.4 の det' の比較。微分の定義域では指定内積に関する
任意の正規直交基底を使える。 -/
theorem eta_toMatrix (a : U →ₗ[ℝ] V) (e : OrthonormalBasis I ℝ U) :
    eta a = detPrime (LinearMap.toMatrix e.toBasis e.toBasis (a.adjoint.comp a))
      (posSemidef_toMatrix_adjoint_comp_self a e).1 := by
  rw [eta_eq]
  exact spectrumProduct_toMatrix _ _ (posSemidef_toMatrix_adjoint_comp_self a e)

/-- 定理C.7 の det'(Δ) と補題C.4 の固有値積の比較。隣り合う微分の共通の次数で、
指定内積に関する任意の正規直交基底を使える。 -/
theorem spectrumProduct_laplacian_toMatrix (a : U →ₗ[ℝ] V) (b : V →ₗ[ℝ] W)
    (e : OrthonormalBasis I ℝ V) :
    spectrumProduct (Hodge.laplacian a b) =
      detPrime (LinearMap.toMatrix e.toBasis e.toBasis (Hodge.laplacian a b))
        (posSemidef_toMatrix_laplacian a b e).1 :=
  spectrumProduct_toMatrix _ _ (posSemidef_toMatrix_laplacian a b e)

/-- 定理C.7 の交互積で η の負冪を扱うための補題。有限次元性から基底を選び、
指定内積が任意でも空積を含めて正であることを示す。 -/
theorem eta_pos (a : U →ₗ[ℝ] V) : 0 < eta a := by
  let e := stdOrthonormalBasis ℝ U
  rw [eta_toMatrix a e]
  exact detPrime_pos _ (posSemidef_toMatrix_adjoint_comp_self a e)

/-- 定理C.7 の交互積で det'(Δ) の負冪を扱うための補題。有限次元性から基底を選び、
隣り合う微分と指定内積だけで正値性を得る。 -/
theorem laplacian_pos (a : U →ₗ[ℝ] V) (b : V →ₗ[ℝ] W) :
    0 < spectrumProduct (Hodge.laplacian a b) := by
  let e := stdOrthonormalBasis ℝ V
  rw [spectrumProduct_laplacian_toMatrix a b e]
  exact detPrime_pos _ (posSemidef_toMatrix_laplacian a b e)

end SHIGURE.IntegerRegulator
