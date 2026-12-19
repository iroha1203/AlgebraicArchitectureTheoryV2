import Formal.SHIGURE.Part5.Diagnostics.CellComplex
import Mathlib.LinearAlgebra.Pi

/-!
# 定義16.1　ラベルごとのセル系からなる複体

## Implementation notes

ラベルによって可視部分系が異なるため、各座標は依存関数とする。微分は同じラベルの座標のみに作用する。有限ラベルでの直和表示と接続するために各成分の式を公開する。
-/

open CategoryTheory
universe u v w
noncomputable section
namespace SHIGURE.Diagnostic
namespace Family

variable {I : Type u} (K : I → Cells.{v}) (Λ : Type w) [CommRing Λ]

/-- 定義16.1 のラベルごとの頂点関数。 -/
abbrev C0 := ∀ i, (K i).V → Λ

/-- 定義16.1 のラベルごとの辺関数。 -/
abbrev C1 := ∀ i, (K i).E → Λ

/-- 定義16.1 のラベルごとの面関数。 -/
abbrev C2 := ∀ i, (K i).F → Λ

/-- 定義16.1 の第一微分。 -/
def d0 : C0 K Λ →ₗ[Λ] C1 K Λ :=
  LinearMap.pi fun i => ((K i).d0 Λ).comp (LinearMap.proj i)

/-- 定義16.1 の第二微分。 -/
def d1 : C1 K Λ →ₗ[Λ] C2 K Λ :=
  LinearMap.pi fun i => ((K i).d1 Λ).comp (LinearMap.proj i)

/-- 定義16.1 の頂点関数の微分は各ラベルで端点差に一致する。 -/
theorem d0_apply (x : C0 K Λ) (i : I) : d0 K Λ x i = (K i).d0 Λ (x i) := rfl

/-- 定義16.1 の辺関数の微分は各ラベルで交代和に一致する。 -/
theorem d1_apply (x : C1 K Λ) (i : I) : d1 K Λ x i = (K i).d1 Λ (x i) := rfl

/-- 定義16.1 の各ラベルで成り立つ二乗零を全体系に移す。 -/
theorem square : (d1 K Λ).comp (d0 K Λ) = 0 := by
  apply LinearMap.ext
  intro x
  funext i
  exact LinearMap.congr_fun ((K i).d1_comp_d0 Λ) (x i)

/-- 定義16.1 の三項を一つの短い複体にする。 -/
def short : ShortComplex (ModuleCat.{max u v w} Λ) :=
  ShortComplex.mk (ModuleCat.ofHom (d0 K Λ)) (ModuleCat.ofHom (d1 K Λ))
    (ModuleCat.hom_ext (square K Λ))

/-- 定義16.1 のラベル別の成分をまとめた整数次数の複体。 -/
def complex : CochainComplex (ModuleCat.{max u v w} Λ) ℤ := Three.complex (short K Λ)

/-- 定義16.1 の次数 0 の微分。 -/
theorem complex_d_zero : (complex K Λ).d 0 1 = ModuleCat.ofHom (d0 K Λ) :=
  Three.d_zero _

/-- 定義16.1 の次数 1 の微分。 -/
theorem complex_d_one : (complex K Λ).d 1 2 = ModuleCat.ofHom (d1 K Λ) :=
  Three.d_one _

end Family
end SHIGURE.Diagnostic
