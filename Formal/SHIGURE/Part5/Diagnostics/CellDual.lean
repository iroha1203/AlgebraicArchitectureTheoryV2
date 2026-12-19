import Formal.SHIGURE.Part5.Diagnostics.Cells
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Finsupp.LSum

/-!
# 定義16.1　有限セル系の自由チェインと双対微分

本文の有限セル系 `K` と任意の診断係数環 `Λ` を用いる。可視部分系に適用すると、
ラベル一つに対する Law 値診断複体の二つの微分を得る。

## Implementation notes

自由チェインはセルの型を添字とする `Finsupp` で表し、基底の像を線形に延長する。
三辺を集合として扱うと同じ辺の複数の出現を失うため、符号つきの三項を直接足す。
コチェインは本文の関数加群で表す。座標式から個別に微分を定義すると命題16.2 の
比較にも双対性の確認が必要になるため、`Finsupp.llift` によって `LinearMap.dualMap`
を関数加群へ移す操作を共通化する。
-/

universe u w

noncomputable section

namespace SHIGURE.Diagnostic.Cells

open Finsupp

variable (K : Cells.{u}) (Λ : Type w) [CommRing Λ]

/-- 定義16.1 の自由チェイン微分 ∂₁。指定された有向辺の両端を使う。 -/
def boundary1 : (K.E →₀ Λ) →ₗ[Λ] (K.V →₀ Λ) :=
  linearCombination Λ fun e => single (K.t e) 1 - single (K.s e) 1

/-- 定義16.1 の自由チェイン微分 ∂₂。指定された順序で三辺の出現に符号を付ける。 -/
def boundary2 : (K.F →₀ Λ) →ₗ[Λ] (K.E →₀ Λ) :=
  linearCombination Λ fun f =>
    single (K.e01 f) 1 - single (K.e02 f) 1 + single (K.e12 f) 1

/-- 定義16.1 の `boundary1` の基底公式。ループを含む任意の辺に使える。 -/
theorem boundary1_single (e : K.E) :
    K.boundary1 Λ (single e 1) = single (K.t e) 1 - single (K.s e) 1 := by
  rw [boundary1, linearCombination_single, one_smul]

/-- 定義16.1 の `boundary2` の基底公式。三辺の相異は仮定しない。 -/
theorem boundary2_single (f : K.F) :
    K.boundary2 Λ (single f 1) =
      single (K.e01 f) 1 - single (K.e02 f) 1 + single (K.e12 f) 1 := by
  rw [boundary2, linearCombination_single, one_smul]

/-- 定義16.1 の主張 ∂₁∂₂ = 0。セル系の三頂点の一致から各基底の像が相殺する。 -/
theorem boundary1_comp_boundary2 : (K.boundary1 Λ).comp (K.boundary2 Λ) = 0 := by
  apply (Finsupp.llift (K.V →₀ Λ) Λ Λ K.F).symm.injective
  funext f
  rw [llift_symm_apply, llift_symm_apply, LinearMap.comp_apply, LinearMap.zero_apply,
    boundary2_single, map_add, map_sub, boundary1_single, boundary1_single,
    boundary1_single, K.v0 f, K.v1 f, K.v2 f, sub_sub_sub_cancel_right,
    sub_add_sub_cancel, sub_self]

section Pull

variable {Λ} {X Y Z : Type*}

/-- 定義16.1 の双対化。各次数の自由チェイン間の写像を関数加群の間で反転する。 -/
def pull (g : (X →₀ Λ) →ₗ[Λ] (Y →₀ Λ)) : (Y → Λ) →ₗ[Λ] (X → Λ) :=
  (llift Λ Λ Λ X).symm.toLinearMap.comp
    (g.dualMap.comp (llift Λ Λ Λ Y).toLinearMap)

/-- 定義16.1 の `pull` と線形双対の同定。任意のチェインに対する評価を保つ。 -/
theorem llift_pull (g : (X →₀ Λ) →ₗ[Λ] (Y →₀ Λ)) (x : Y → Λ) :
    llift Λ Λ Λ X (pull g x) = g.dualMap (llift Λ Λ Λ Y x) :=
  (llift Λ Λ Λ X).apply_symm_apply _

/-- 定義16.1 の `pull` をセルで計算する API。入力はそのセルの基底の像だけでよい。 -/
theorem pull_apply (g : (X →₀ Λ) →ₗ[Λ] (Y →₀ Λ)) (x : Y → Λ) (i : X) :
    pull g x i = llift Λ Λ Λ Y x (g (single i 1)) := rfl

/-- 定義16.1 の `pull` は自由チェインの恒等写像を保つ。 -/
theorem pull_id :
    pull (LinearMap.id : (X →₀ Λ) →ₗ[Λ] (X →₀ Λ)) = LinearMap.id := by
  apply LinearMap.ext
  intro x
  exact (llift Λ Λ Λ X).symm_apply_apply x

/-- 定義16.1 の `pull` は自由チェインの零写像を保つ。 -/
theorem pull_zero :
    pull (0 : (X →₀ Λ) →ₗ[Λ] (Y →₀ Λ)) = 0 := by
  apply LinearMap.ext
  intro x
  funext i
  rw [pull_apply, LinearMap.zero_apply, map_zero]
  rfl

/-- 定義16.1 の `pull` はチェイン写像の合成順を反転する。微分の二乗にも適用する。 -/
theorem pull_comp (g : (Y →₀ Λ) →ₗ[Λ] (Z →₀ Λ)) (h : (X →₀ Λ) →ₗ[Λ] (Y →₀ Λ)) :
    pull (g.comp h) = (pull h).comp (pull g) := by
  apply LinearMap.ext
  intro x
  apply (llift Λ Λ Λ X).injective
  rw [LinearMap.comp_apply, llift_pull, llift_pull, llift_pull]
  rfl

end Pull

/-- 定義16.1 の頂点関数から辺関数への微分。診断係数環上で ∂₁ を双対化する。 -/
def d0 : (K.V → Λ) →ₗ[Λ] (K.E → Λ) := pull (K.boundary1 Λ)

/-- 定義16.1 の辺関数から面関数への微分。診断係数環上で ∂₂ を双対化する。 -/
def d1 : (K.E → Λ) →ₗ[Λ] (K.F → Λ) := pull (K.boundary2 Λ)

/-- 定義16.1 の `d0` の双対性。任意の頂点関数を線形汎関数に移す。 -/
theorem llift_d0 (x : K.V → Λ) :
    llift Λ Λ Λ K.E (K.d0 Λ x) = (K.boundary1 Λ).dualMap (llift Λ Λ Λ K.V x) :=
  llift_pull _ x

/-- 定義16.1 の `d1` の双対性。任意の辺関数を線形汎関数に移す。 -/
theorem llift_d1 (z : K.E → Λ) :
    llift Λ Λ Λ K.F (K.d1 Λ z) = (K.boundary2 Λ).dualMap (llift Λ Λ Λ K.E z) :=
  llift_pull _ z

/-- 定義16.1 の端点差公式。任意の頂点関数について指定された向きで差を取る。 -/
theorem d0_apply (x : K.V → Λ) (e : K.E) :
    K.d0 Λ x e = x (K.t e) - x (K.s e) := by
  rw [d0, pull_apply, boundary1_single, map_sub]
  simp

/-- 定義16.1 の三辺の交代和公式。任意の辺関数について出現ごとに符号を取る。 -/
theorem d1_apply (z : K.E → Λ) (f : K.F) :
    K.d1 Λ z f = z (K.e01 f) - z (K.e02 f) + z (K.e12 f) := by
  rw [d1, pull_apply, boundary2_single, map_add, map_sub]
  simp

/-- 定義16.1 の双対微分の二乗零。自由チェインの二乗零を任意の診断係数環上で移す。 -/
theorem d1_comp_d0 : (K.d1 Λ).comp (K.d0 Λ) = 0 := by
  rw [d1, d0, ← pull_comp, boundary1_comp_boundary2, pull_zero]

end SHIGURE.Diagnostic.Cells
