import Formal.SHIGURE.Part5.Diagnostics.Family
import Formal.SHIGURE.Part5.Diagnostics.ThreeMap

/-!
# 定義16.1　ラベルごとの射から診断複体の射へ

## Implementation notes

命題16.2 で各ラベルに構成する短複体の射を、定義16.1 の族全体へ移す。
ラベル、セル、係数の宇宙をそれぞれ `u`、`v`、`w` とすると、各成分の加群は
`ModuleCat.{max v w} Λ` に属し、族全体は `ModuleCat.{max u v w} Λ` に属する。
同一宇宙での圏論的な積を要求するとラベルの宇宙に制約が生じるため、
`Family.short` の依存関数表示に沿って `LinearMap.pi` で三成分を作る。
微分との可換性は各座標で判定でき、ラベルの有限性はこの操作には不要である。
-/

open CategoryTheory

universe u v w

noncomputable section

namespace SHIGURE.Diagnostic.Family

variable {I : Type u} {K K' K'' : I → Cells.{v}} {Λ : Type w} [CommRing Λ]
  (φ : ∀ i, (K i).short Λ ⟶ (K' i).short Λ)
  (ψ : ∀ i, (K' i).short Λ ⟶ (K'' i).short Λ)

/-- 定義16.1 の各次数で使う成分別の線形写像。ラベルを含む宇宙で射を作る。 -/
private def piHom {M N : I → ModuleCat.{v} Λ} (f : ∀ i, M i ⟶ N i) :
    ModuleCat.of Λ (∀ i, M i) ⟶ ModuleCat.of Λ (∀ i, N i) :=
  ModuleCat.ofHom (LinearMap.pi fun i => (f i).hom.comp (LinearMap.proj i))

/-- 定義16.1 の二つの微分に共通の補題。各成分の可換な正方形をまとめる。 -/
private theorem piHom_comm {M N P Q : I → ModuleCat.{v} Λ}
    {f : ∀ i, M i ⟶ N i} {g : ∀ i, N i ⟶ Q i}
    {h : ∀ i, M i ⟶ P i} {k : ∀ i, P i ⟶ Q i}
    (e : ∀ i, f i ≫ g i = h i ≫ k i) :
    piHom f ≫ piHom g = piHom h ≫ piHom k :=
  ModuleCat.hom_ext (LinearMap.ext fun x => funext fun i =>
    ConcreteCategory.congr_hom (e i) (x i))

/-- 定義16.1 の `short` の間の射。二つの可換性は各ラベルの短複体の射から得る。 -/
def shortMap : short K Λ ⟶ short K' Λ where
  τ₁ := piHom fun i => (φ i).τ₁
  τ₂ := piHom fun i => (φ i).τ₂
  τ₃ := piHom fun i => (φ i).τ₃
  comm₁₂ := piHom_comm fun i => (φ i).comm₁₂
  comm₂₃ := piHom_comm fun i => (φ i).comm₂₃

/-- 定義16.1 の `shortMap` の頂点座標は同じラベルの第一成分で計算する。 -/
theorem shortMap_τ₁_apply (x : C0 K Λ) (i : I) :
    (shortMap φ).τ₁ x i = (φ i).τ₁ (x i) := rfl

/-- 定義16.1 の `shortMap` の辺座標は同じラベルの第二成分で計算する。 -/
theorem shortMap_τ₂_apply (x : C1 K Λ) (i : I) :
    (shortMap φ).τ₂ x i = (φ i).τ₂ (x i) := rfl

/-- 定義16.1 の `shortMap` の面座標は同じラベルの第三成分で計算する。 -/
theorem shortMap_τ₃_apply (x : C2 K Λ) (i : I) :
    (shortMap φ).τ₃ x i = (φ i).τ₃ (x i) := rfl

/-- 定義16.1 の `shortMap` はラベルごとの恒等射を族の恒等射に送る。 -/
theorem shortMap_id (K : I → Cells.{v}) (Λ : Type w) [CommRing Λ] :
    shortMap (fun i => 𝟙 ((K i).short Λ)) = 𝟙 (short K Λ) := rfl

/-- 定義16.1 の `shortMap` は共通の中間セル系を持つ射の成分別合成を保つ。 -/
theorem shortMap_comp :
    shortMap (fun i => φ i ≫ ψ i) = shortMap φ ≫ shortMap ψ := rfl

/-- 定義16.1 の `complex` の間の射。ラベルごとの射をまとめて整数次数へ零延長する。 -/
def map : complex K Λ ⟶ complex K' Λ := Three.map (shortMap φ)

/-- 定義16.1 の `map` の零次成分を任意のラベルの頂点関数で評価する公式。 -/
theorem map_f_zero_apply (x : C0 K Λ) (i : I) :
    (map φ).f 0 x i = (φ i).τ₁ (x i) :=
  shortMap_τ₁_apply φ x i

/-- 定義16.1 の `map` の一次成分を任意のラベルの辺関数で評価する公式。 -/
theorem map_f_one_apply (x : C1 K Λ) (i : I) :
    (map φ).f 1 x i = (φ i).τ₂ (x i) :=
  shortMap_τ₂_apply φ x i

/-- 定義16.1 の `map` の二次成分を任意のラベルの面関数で評価する公式。 -/
theorem map_f_two_apply (x : C2 K Λ) (i : I) :
    (map φ).f 2 x i = (φ i).τ₃ (x i) :=
  shortMap_τ₃_apply φ x i

/-- 定義16.1 の指定三次数の外では、各ラベルの射の選択によらず零射となる。 -/
theorem map_f_eq_zero (n : ℤ) (h₀ : n ≠ 0) (h₁ : n ≠ 1) (h₂ : n ≠ 2) :
    (map φ).f n = 0 :=
  Three.map_f_eq_zero (shortMap φ) n h₀ h₁ h₂

/-- 命題16.2 の恒等比較に使う API。成分ごとの恒等射から族の恒等射を得る。 -/
theorem map_id (K : I → Cells.{v}) (Λ : Type w) [CommRing Λ] :
    map (fun i => 𝟙 ((K i).short Λ)) = 𝟙 (complex K Λ) := by
  rw [map, shortMap_id, Three.map_id]
  rfl

/-- 命題16.2 の合成比較に使う API。中間の族が一致すれば成分別合成を保つ。 -/
theorem map_comp : map (fun i => φ i ≫ ψ i) = map φ ≫ map ψ := by
  rw [map, shortMap_comp, Three.map_comp]
  rfl

end SHIGURE.Diagnostic.Family
