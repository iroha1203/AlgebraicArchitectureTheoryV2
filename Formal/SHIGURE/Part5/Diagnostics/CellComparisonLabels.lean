import Formal.SHIGURE.Part5.Diagnostics.CellComparison
import Formal.SHIGURE.Part5.Diagnostics.CellMapReindex

/-!
# 命題16.2　診断複体の比較の座標と共通ラベルへの制限

## Implementation notes

定義16.1 の入力 `P` と `Q` は評価式を共有する。命題16.2 の粗視化 `hq` と
支持整合 `hs` は像の可視性を、辺・面の整合 `hm` は微分との可換性を保証する。
各座標は可視部分系の上で双対写像を評価し、退化の判定には元のセル対応を使う。
この方法なら粗側の関数を不可視なセルに延長する必要がない。

共通ラベルの集合は実現値を添字とともに保持する `Label D.value` の部分集合とし、
各 reading と支持は固定する。Source を絞るとラベル内の可視セルまで変わり得るため、
ここではラベルごとの複体を選ぶ `Family.restrictLabels` を使う。
-/

open CategoryTheory

universe u v w y z r

noncomputable section

namespace SHIGURE.Diagnostic.Input

variable {S L : Type u} {W : L → Type v} {D : ReadingData S L W}
  {T : Type w} {U : Type y} {K M : Cells.{z}}
  (P : Input D K T) (Q : Input D M U) (Λ : Type r) [CommRing Λ]
  (m : CellMap K M) (ρ : T → U) (hq : Q.q = ρ ∘ P.q) (hm : m.Compatible)
  (hs : m.MapsSupport ρ P.support Q.support)

/-- 命題16.2 の `comparison` の零次座標。粗視化と条件 3 により像も同じラベルで可視である。 -/
theorem comparison_f_zero_apply (x : Family.C0 Q.visible Λ) (a : Label D.value)
    (i : (P.visible a).V) :
    (comparison P Q Λ m ρ hq hm hs).f 0 x a i = x a ((labelMap P Q m ρ hq hs a).v i) := by
  refine (congrFun (Family.map_f_zero_apply (component P Q Λ m ρ hq hm hs) x a) i).trans ?_
  rw [component_eq, CellMap.shortMap_τ₁_apply]

/-- 命題16.2 の `comparison` の一次座標。条件 1 の退化記号には零を割り当てる。 -/
theorem comparison_f_one_apply (x : Family.C1 Q.visible Λ) (a : Label D.value)
    (e : (P.visible a).E) :
    (comparison P Q Λ m ρ hq hm hs).f 1 x a e =
      (((labelMap P Q m ρ hq hs a).e e).map (x a)).getD 0 := by
  refine (congrFun (Family.map_f_one_apply (component P Q Λ m ρ hq hm hs) x a) e).trans ?_
  rw [component_eq, CellMap.shortMap_τ₂_apply]

/-- 命題16.2 の `comparison` の二次座標。条件 2 の退化記号には零を割り当てる。 -/
theorem comparison_f_two_apply (x : Family.C2 Q.visible Λ) (a : Label D.value)
    (f : (P.visible a).F) :
    (comparison P Q Λ m ρ hq hm hs).f 2 x a f =
      (((labelMap P Q m ρ hq hs a).f f).map (x a)).getD 0 := by
  refine (congrFun (Family.map_f_two_apply (component P Q Λ m ρ hq hm hs) x a) f).trans ?_
  rw [component_eq, CellMap.shortMap_τ₃_apply]

/-- 命題16.2 の `comparison` を条件 1 の像を持つ辺で計算する。辺名は元の対応で照合する。 -/
theorem comparison_f_one_of_some (x : Family.C1 Q.visible Λ) (a : Label D.value)
    (e : (P.visible a).E) (b : (Q.visible a).E) (h : m.e e.val = some b.val) :
    (comparison P Q Λ m ρ hq hm hs).f 1 x a e = x a b := by
  rw [comparison_f_one_apply, labelMap_eq,
    (m.visibleMap_e_eq_some_iff P.mono Q.mono hs (P.maps_label Q ρ hq a) e b).mpr h]
  rfl

/-- 命題16.2 の条件 1 で退化する細辺では、`comparison` の一次座標は常に零となる。 -/
theorem comparison_f_one_of_none (x : Family.C1 Q.visible Λ) (a : Label D.value)
    (e : (P.visible a).E) (h : m.e e.val = none) :
    (comparison P Q Λ m ρ hq hm hs).f 1 x a e = 0 := by
  rw [comparison_f_one_apply, labelMap_eq,
    (m.visibleMap_e_eq_none_iff P.mono Q.mono hs (P.maps_label Q ρ hq a) e).mpr h]
  rfl

/-- 命題16.2 の `comparison` を条件 2 の像を持つ面で計算する。面名は元の対応で照合する。 -/
theorem comparison_f_two_of_some (x : Family.C2 Q.visible Λ) (a : Label D.value)
    (f : (P.visible a).F) (b : (Q.visible a).F) (h : m.f f.val = some b.val) :
    (comparison P Q Λ m ρ hq hm hs).f 2 x a f = x a b := by
  rw [comparison_f_two_apply, labelMap_eq,
    (m.visibleMap_f_eq_some_iff P.mono Q.mono hs (P.maps_label Q ρ hq a) f b).mpr h]
  rfl

/-- 命題16.2 の条件 2 で退化する細面では、`comparison` の二次座標は常に零となる。 -/
theorem comparison_f_two_of_none (x : Family.C2 Q.visible Λ) (a : Label D.value)
    (f : (P.visible a).F) (h : m.f f.val = none) :
    (comparison P Q Λ m ρ hq hm hs).f 2 x a f = 0 := by
  rw [comparison_f_two_apply, labelMap_eq,
    (m.visibleMap_f_eq_none_iff P.mono Q.mono hs (P.maps_label Q ρ hq a) f).mpr h]
  rfl

variable (B : Set (Label D.value))

/-- 命題16.2 の共通ラベル集合 `B` に属する定義16.1 の可視部分系だけをまとめた複体。 -/
abbrev labelsComplex : CochainComplex (ModuleCat.{max u v z r} Λ) ℤ :=
  Family.complex (fun b : B => P.visible b.val) Λ

/-- 命題16.2 のラベル制限射。定義16.1 の各次数で `B` の座標を射影する。 -/
abbrev restrictLabels : P.complex Λ ⟶ P.labelsComplex Λ B :=
  Family.restrictLabels P.visible Λ B

/-- 命題16.2 の粗視化と条件 1–3 から、共通ラベル集合 `B` の上で比較を作る。 -/
def comparisonLabels : Q.labelsComplex Λ B ⟶ P.labelsComplex Λ B :=
  Family.map (fun b : B => component P Q Λ m ρ hq hm hs b.val)

/-- 命題16.2 の `comparisonLabels` の API。各ラベルに全体の比較と同じ成分を使う。 -/
theorem comparisonLabels_eq :
    comparisonLabels P Q Λ m ρ hq hm hs B =
      Family.map (fun b : B => component P Q Λ m ρ hq hm hs b.val) := rfl

/-- 命題16.2 の共通ラベルへの制限との可換性。粗視化と条件 1–3 を満たす比較について、
全体で比較してから `B` に制限すると、`B` 上の比較を制限後に適用した射に一致する。 -/
theorem comparison_restrictLabels :
    comparison P Q Λ m ρ hq hm hs ≫ P.restrictLabels Λ B =
      Q.restrictLabels Λ B ≫ comparisonLabels P Q Λ m ρ hq hm hs B :=
  Family.map_restrictLabels (component P Q Λ m ρ hq hm hs) B

end SHIGURE.Diagnostic.Input
