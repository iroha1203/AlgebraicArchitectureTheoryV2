import Formal.SHIGURE.Part5.Diagnostics.CellComparison
import Formal.SHIGURE.Part5.Diagnostics.CellMapVisibleLaws

/-!
# 命題16.2　支持部分集合への制限と診断複体の比較

## Implementation notes

定義16.1 の reading と全ラベルを固定し、各支持に同じ集合を交差させる。
reading の値域を縮めると元の Source からの全射をそのまま使えない。
可視性を判定する前に交差を取るので、一つのwitnessがラベルと制限集合の両方に属する。
制限射は元のセル名を保つ比較として作り、可視セルの包含の可換性を
短複体の双対写像と全ラベルの複体に移す。
-/

open CategoryTheory

universe u v w y z r

noncomputable section

namespace SHIGURE.Diagnostic.Input

variable {S L : Type u} {W : L → Type v} {D : ReadingData S L W}
    {T : Type w} {U : Type y} {K M : Cells.{z}}
    (P : Input D K T) (Q : Input D M U) (Λ : Type r) [CommRing Λ]

/-- 命題16.2 の支持制限。定義16.1 の十分全射は保ち、支持単調性には
`Support.FaceMono.restrict` を用いる。射影は元の reading と支持の交差に簡約する。 -/
@[simps q support]
def restrict (A : Set T) : Input D K T :=
  { P with support := P.support.restrict A, mono := P.mono.restrict A }

/-- 命題16.2 の支持制限後の可視性。定義16.1 のラベル集合を同じ集合で制限してもよい。 -/
theorem visible_restrict (A : Set T) (a : Label D.value) :
    (P.restrict A).visible a =
      P.support.visible P.mono (labelSet D.value P.q P.surj a ∩ A) :=
  P.support.visible_restrict P.mono A _

/-- 命題16.2 の元の診断複体から支持部分集合への制限射。
条件 1・2 は恒等対応から、条件 3 は `CellMap.maps_restrict` から得る。 -/
def restrictSupport (A : Set T) : P.complex Λ ⟶ (P.restrict A).complex Λ :=
  (P.restrict A).comparison P Λ (CellMap.identity K) id rfl
    (CellMap.compatible_identity K) (CellMap.maps_restrict P.support A)

/-- 命題16.2 の `restrictSupport` は支持を広げる恒等セル対応の引き戻しである。 -/
theorem restrictSupport_eq (A : Set T) :
    P.restrictSupport Λ A = (P.restrict A).comparison P Λ (CellMap.identity K) id rfl
      (CellMap.compatible_identity K) (CellMap.maps_restrict P.support A) := rfl

/-- 命題16.2 の制限射の座標補題。定義16.1 の可視性のwitnessから制限集合への所属を忘れる。 -/
private theorem forget_restriction {A B C : Set T} (h : ∃ t ∈ A ∩ B, t ∈ C) :
    ∃ t ∈ A, t ∈ C := by
  obtain ⟨t, ht, hc⟩ := h
  exact ⟨t, ht.1, hc⟩

/-- 命題16.2 の支持制限は定義16.1 の可視な頂点の座標を同じ頂点名で読む。 -/
theorem restrictSupport_f_zero_apply (A : Set T) (x : Family.C0 P.visible Λ)
    (a : Label D.value) (v : ((P.restrict A).visible a).V) :
    (P.restrictSupport Λ A).f 0 x a v = x a ⟨v.val, forget_restriction v.property⟩ := by
  change ((P.restrict A).component P Λ (CellMap.identity K) id rfl
    (CellMap.compatible_identity K) (CellMap.maps_restrict P.support A) a).τ₁ (x a) v = _
  rw [component_eq, CellMap.shortMap_τ₁_apply]
  rfl

/-- 命題16.2 の支持制限は定義16.1 の可視な辺の出現ごとに座標を保つ。 -/
theorem restrictSupport_f_one_apply (A : Set T) (x : Family.C1 P.visible Λ)
    (a : Label D.value) (e : ((P.restrict A).visible a).E) :
    (P.restrictSupport Λ A).f 1 x a e = x a ⟨e.val, forget_restriction e.property⟩ := by
  change ((P.restrict A).component P Λ (CellMap.identity K) id rfl
    (CellMap.compatible_identity K) (CellMap.maps_restrict P.support A) a).τ₂ (x a) e = _
  rw [component_eq, CellMap.shortMap_τ₂_apply]
  rfl

/-- 命題16.2 の支持制限は定義16.1 の可視な面の出現ごとに座標を保つ。 -/
theorem restrictSupport_f_two_apply (A : Set T) (x : Family.C2 P.visible Λ)
    (a : Label D.value) (f : ((P.restrict A).visible a).F) :
    (P.restrictSupport Λ A).f 2 x a f = x a ⟨f.val, forget_restriction f.property⟩ := by
  change ((P.restrict A).component P Λ (CellMap.identity K) id rfl
    (CellMap.compatible_identity K) (CellMap.maps_restrict P.support A) a).τ₃ (x a) f = _
  rw [component_eq, CellMap.shortMap_τ₃_apply]
  rfl

/-- 命題16.2 の入れ子の支持制限。包含による条件 3 は恒等対応の支持整合を
`CellMap.MapsSupport.restrict` で制限して得る。 -/
def restrictSupportOfSubset {A B : Set T} (h : A ⊆ B) :
    (P.restrict B).complex Λ ⟶ (P.restrict A).complex Λ :=
  (P.restrict A).comparison (P.restrict B) Λ (CellMap.identity K) id rfl
    (CellMap.compatible_identity K) ((CellMap.maps_identity P.support).restrict h)

/-- 命題16.2 の `restrictSupportOfSubset` を制限された入力の比較として計算する。 -/
theorem restrictSupportOfSubset_eq {A B : Set T} (h : A ⊆ B) :
    P.restrictSupportOfSubset Λ h =
      (P.restrict A).comparison (P.restrict B) Λ (CellMap.identity K) id rfl
        (CellMap.compatible_identity K) ((CellMap.maps_identity P.support).restrict h) := rfl

/-- 命題16.2 の可換性の補題。条件 1・2 を満たす可視セルの正方形を双対化する。 -/
private theorem shortMap_square {K' M' : Cells.{z}}
    {m : CellMap K M} {n : CellMap K' M'} {i : CellMap K' K} {j : CellMap M' M}
    {hm : m.Compatible} {hn : n.Compatible} {hi : i.Compatible} {hj : j.Compatible}
    (h : n.thenMap j = i.thenMap m) :
    m.shortMap Λ hm ≫ i.shortMap Λ hi = j.shortMap Λ hj ≫ n.shortMap Λ hn := by
  rw [← CellMap.shortMap_thenMap, ← CellMap.shortMap_thenMap]
  have eq {p q : CellMap K' M} {hp : p.Compatible} {hq : q.Compatible} (e : p = q) :
      p.shortMap Λ hp = q.shortMap Λ hq := by
    subst q
    rfl
  exact eq h.symm

variable (m : CellMap K M) (ρ : T → U) (hq : Q.q = ρ ∘ P.q) (hm : m.Compatible)
    (hs : m.MapsSupport ρ P.support Q.support)

/-- 命題16.2 の支持部分集合に対する可換性。粗視化と条件 1–3 から、
粗側を `B`、細側をその逆像で制限した比較と元の比較を結ぶ。 -/
theorem comparison_restrictSupport (B : Set U) :
    P.comparison Q Λ m ρ hq hm hs ≫ P.restrictSupport Λ (ρ ⁻¹' B) =
      Q.restrictSupport Λ B ≫
        (P.restrict (ρ ⁻¹' B)).comparison (Q.restrict B) Λ m ρ hq hm
          (hs.restrict (Set.mapsTo_preimage ρ B)) := by
  simp only [restrictSupport_eq, comparison_eq, ← Family.map_comp]
  apply congrArg Family.map
  funext a
  simp only [component_eq]
  exact shortMap_square Λ (m.visibleMap_restrict P.mono Q.mono hs (P.maps_label Q ρ hq a) B)

/-- 命題16.2 の比較を粗側の二つの支持部分集合で制限した場合の可換性。
両段階で同じ粗視化と条件 1–3 を使い、細側の包含を逆像の単調性から得る。 -/
theorem comparison_restrictSupportOfSubset {A B : Set U} (h : A ⊆ B) :
    (P.restrict (ρ ⁻¹' B)).comparison (Q.restrict B) Λ m ρ hq hm
        (hs.restrict (Set.mapsTo_preimage ρ B)) ≫
      P.restrictSupportOfSubset Λ (Set.preimage_mono h) =
    Q.restrictSupportOfSubset Λ h ≫
      (P.restrict (ρ ⁻¹' A)).comparison (Q.restrict A) Λ m ρ hq hm
        (hs.restrict (Set.mapsTo_preimage ρ A)) := by
  simp only [restrictSupportOfSubset_eq, comparison_eq, ← Family.map_comp]
  apply congrArg Family.map
  funext a
  simp only [component_eq]
  exact shortMap_square Λ (m.visibleMap_inclusion
    (P.mono.restrict _) (Q.mono.restrict _) (P.mono.restrict _) (Q.mono.restrict _)
    ((CellMap.maps_identity P.support).restrict (Set.preimage_mono h))
    ((CellMap.maps_identity Q.support).restrict h) Set.Subset.rfl Set.Subset.rfl
    (hs.restrict (Set.mapsTo_preimage ρ A)) (hs.restrict (Set.mapsTo_preimage ρ B))
    (P.maps_label Q ρ hq a) (P.maps_label Q ρ hq a))

end SHIGURE.Diagnostic.Input
