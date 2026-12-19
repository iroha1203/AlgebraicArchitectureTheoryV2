import Formal.SHIGURE.Part5.Diagnostics.DefectComparison

/-!
# 定理16.3　共通ラベルに制限した欠損の合成

## Implementation notes

命題16.2 の `comparisonLabels` は、定義16.1 のラベルごとの短複体の射を
共通の部分集合 `B` 上でまとめる。単一の Law 値成分には `B = {a}` を取れる。
Source の取り直しは可視セルを変え得るので、各 reading を固定して座標を射影する。
六項列の縦の射はこの射影の一次コホモロジーへの作用から誘導する。
-/

open CategoryTheory

universe u v w y z r t

noncomputable section

namespace SHIGURE.Diagnostic.Input

open Defect

variable {S L : Type u} {W : L → Type v} {D : ReadingData S L W}
  {T : Type w} {U : Type y} {V : Type t} {K M N : Cells.{z}}
  (P : Input D K T) (Q : Input D M U) (R : Input D N V)
  (Λ : Type r) [CommRing Λ] (m : CellMap K M) (n : CellMap M N)
  (ρ : T → U) (σ : U → V) (hq : Q.q = ρ ∘ P.q) (hm : m.Compatible)
  (hs : m.MapsSupport ρ P.support Q.support)
  (hr : R.q = σ ∘ Q.q) (hn : n.Compatible)
  (ht : n.MapsSupport σ Q.support R.support)
  (B : Set (Label D.value))

/-- 命題16.2 の比較の合成則を一つのラベルで計算する補題。
二段階の粗視化と条件 1–3 から、可視なセル対応を合成して双対を取る。 -/
theorem component_thenMap (a : Label D.value) :
    component P R Λ (m.thenMap n) (σ ∘ ρ) (coarsen_comp P Q R ρ σ hq hr)
      (hm.thenMap hn) (hs.thenMap ht) a =
      component Q R Λ n σ hr hn ht a ≫ component P Q Λ m ρ hq hm hs a := by
  rw [component_eq, component_eq, component_eq, ← CellMap.shortMap_thenMap]
  apply shortMap_congr
  exact CellMap.visibleMap_thenMap m n P.mono Q.mono R.mono hs ht
    (P.maps_label Q ρ hq a) (Q.maps_label R σ hr a)

/-- 定理16.3 の直接比較に使うコチェインの合成則。命題16.2 の二比較で
共通のラベル集合を選べば、各成分の等式がその部分族でも成り立つ。 -/
theorem comparisonLabels_thenMap :
    comparisonLabels P R Λ (m.thenMap n) (σ ∘ ρ) (coarsen_comp P Q R ρ σ hq hr)
      (hm.thenMap hn) (hs.thenMap ht) B =
      comparisonLabels Q R Λ n σ hr hn ht B ≫ comparisonLabels P Q Λ m ρ hq hm hs B := by
  rw [comparisonLabels_eq, comparisonLabels_eq, comparisonLabels_eq, ← Family.map_comp]
  apply congrArg Family.map
  funext b
  exact component_thenMap P Q R Λ m n ρ σ hq hm hs hr hn ht b.val

/-- 定理16.3 の有理一次比較とラベル制限の可換式。
命題16.2 の粗視化と条件 1–3 から六項列の自然性に必要な正方形を得る。 -/
theorem oneMap_restrictLabels :
    (oneMap (P.restrictLabels ℚ B)).comp (oneMap (comparison P Q ℚ m ρ hq hm hs)) =
      (oneMap (comparisonLabels P Q ℚ m ρ hq hm hs B)).comp (oneMap (Q.restrictLabels ℚ B)) :=
  oneMap_square (comparison_restrictLabels P Q ℚ m ρ hq hm hs B)

/-- 定理16.3 のラベル部分族上の直接比較。命題16.2 の二比較に有理係数を使う。 -/
theorem oneMap_comparisonLabels_thenMap :
    let f := oneMap (comparisonLabels Q R ℚ n σ hr hn ht B)
    let g := oneMap (comparisonLabels P Q ℚ m ρ hq hm hs B)
    oneMap (comparisonLabels P R ℚ (m.thenMap n) (σ ∘ ρ) (coarsen_comp P Q R ρ σ hq hr)
      (hm.thenMap hn) (hs.thenMap ht) B) = g.comp f := by
  dsimp only
  rw [comparisonLabels_thenMap, oneMap_comp]

/-- 定理16.3 のラベル別六項完全列と二つの次元等式。命題16.2 の二比較を
同じラベル部分族に制限し、有限次元性を定義16.1 の有限性から得る。 -/
theorem comparisonLabels_six :
    let f := oneMap (comparisonLabels Q R ℚ n σ hr hn ht B)
    let g := oneMap (comparisonLabels P Q ℚ m ρ hq hm hs B)
    Function.Injective (includeKer f g) ∧
    (includeKer f g).range = (restrictKer f g).ker ∧
    (restrictKer f g).range = (cancel f g).ker ∧
    (cancel f g).range = (push f g).ker ∧
    (push f g).range = (project f g).ker ∧
    Function.Surjective (project f g) ∧
    (defect (g.comp f)).1 + rank f g = (defect f).1 + (defect g).1 ∧
    (defect (g.comp f)).2 + rank f g = (defect f).2 + (defect g).2 := by
  letI := R.finite_labels_H ℚ B 1
  letI := Q.finite_labels_H ℚ B 1
  letI := P.finite_labels_H ℚ B 1
  exact induced_six _ _

/-- 定理16.3 の六項列のラベル制限に関する自然性。命題16.2 の二比較の制限から
得られる核・余核の射が、相殺写像を含む五つの矢印すべてと可換である。 -/
theorem comparisonLabels_six_natural :
    let f := oneMap (comparison Q R ℚ n σ hr hn ht)
    let g := oneMap (comparison P Q ℚ m ρ hq hm hs)
    let f' := oneMap (comparisonLabels Q R ℚ n σ hr hn ht B)
    let g' := oneMap (comparisonLabels P Q ℚ m ρ hq hm hs B)
    let hf := oneMap_restrictLabels Q R n σ hr hn ht B
    let hg := oneMap_restrictLabels P Q m ρ hq hm hs B
    (mapKer (comp_square hf hg)).comp (includeKer f g) =
      (includeKer f' g').comp (mapKer hf) ∧
    (mapKer hg).comp (restrictKer f g) =
      (restrictKer f' g').comp (mapKer (comp_square hf hg)) ∧
    (mapCoker hf).comp (cancel f g) = (cancel f' g').comp (mapKer hg) ∧
    (mapCoker (comp_square hf hg)).comp (push f g) =
      (push f' g').comp (mapCoker hf) ∧
    (mapCoker hg).comp (project f g) =
      (project f' g').comp (mapCoker (comp_square hf hg)) :=
  six_natural (oneMap_restrictLabels Q R n σ hr hn ht B)
    (oneMap_restrictLabels P Q m ρ hq hm hs B)

end SHIGURE.Diagnostic.Input
