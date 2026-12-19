import Formal.SHIGURE.Part5.Arithmetic.Based
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# 付録 C.5　整数複体の係数変更

## Implementation notes

補題C.4 の実係数と定理C.5 の商環係数を同じ可換環 R の構成で扱う。
`ModuleCat.extendScalars` は環準同型に沿った制限で R の整数作用を作るため、
基底の係数変更で使う標準の整数作用とは定義的に一致しない。
各次数で `LinearMap.baseChange` を使い、標準のテンソル積上で微分を計算できるようにする。
コサイクルは元を直接送る。核とテンソル積の交換には平坦性が必要になり得るため、
商環にも適用するここではその交換を用いない。
-/

open TensorProduct
universe u v
noncomputable section
namespace SHIGURE.IntegerRegulator

variable (C : CochainComplex (ModuleCat.{u} ℤ) ℤ) (n : ℤ) (R : Type v) [CommRing R]

/-- 付録 C.5 の整数複体を可換環 R に係数変更する。微分の合成則には基底や有界性を要しない。 -/
def changeRing : CochainComplex (ModuleCat.{max u v} R) ℤ where
  X i := ModuleCat.of R (R ⊗[ℤ] C.X i)
  d i j := ModuleCat.ofHom ((C.d i j).hom.baseChange R)
  shape i j h := by
    rw [C.shape i j h, ModuleCat.hom_zero, LinearMap.baseChange_zero]
    rfl
  d_comp_d' i j k _ _ := by
    apply ModuleCat.hom_ext
    rw [ModuleCat.hom_comp, ModuleCat.hom_ofHom, ModuleCat.hom_ofHom,
      ← LinearMap.baseChange_comp, ← ModuleCat.hom_comp, C.d_comp_d,
      ModuleCat.hom_zero, LinearMap.baseChange_zero, ModuleCat.hom_zero]

/-- 付録 C.5 の係数変更の API。各微分は元の整数微分のスカラー拡大である。 -/
theorem changeRing_d (i j : ℤ) :
    ((changeRing C R).d i j).hom = (C.d i j).hom.baseChange R := rfl

/-- 付録 C.5 の係数変更の API。純テンソルに元の整数微分を作用させる計算式。 -/
theorem changeRing_d_tmul (i j : ℤ) (r : R) (x : C.X i) :
    ((changeRing C R).d i j).hom (r ⊗ₜ[ℤ] x) = r ⊗ₜ[ℤ] (C.d i j).hom x :=
  LinearMap.baseChange_tmul _ _ _

/-- 補題C.4・定理C.5 の整数コサイクルを係数変更後の核へ送る。閉性は純テンソルの式から従う。 -/
def extendCycle (z : LinearMap.ker (C.d n (n+1)).hom) :
    LinearMap.ker ((changeRing C R).d n (n+1)).hom :=
  ⟨(1 : R) ⊗ₜ[ℤ] z.val, by
    rw [LinearMap.mem_ker, changeRing_d_tmul, LinearMap.mem_ker.mp z.property,
      TensorProduct.tmul_zero]⟩

/-- 付録 C.5 の `extendCycle` の API。整数コサイクルの像を係数環の単位元との純テンソルで表す。 -/
theorem extendCycle_val (z : LinearMap.ker (C.d n (n+1)).hom) :
    (extendCycle C n R z).val = (1 : R) ⊗ₜ[ℤ] z.val := rfl

end SHIGURE.IntegerRegulator
