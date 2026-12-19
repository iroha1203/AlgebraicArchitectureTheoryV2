import Formal.SHIGURE.Part5.Diagnostics.CellMapVisible
import Formal.SHIGURE.Part5.Diagnostics.CellMapComp
import Formal.SHIGURE.Part5.Diagnostics.CellMapSupport

/-!
# 命題16.2　可視セル対応の恒等・合成と制限

## Implementation notes

定義16.1 の可視な出現を元の出現へ送る包含は単射なので、辺・面の合成は
`Option.bind` を元のセル名で計算すれば足りる。可視性のwitnessを一つに選ぶ必要はない。
指定集合や支持を広げる包含にも恒等対応の `visibleMap` を使う。これで制限の可換性を
合成則に帰着でき、`Support.visible_restrict` によるセル系の型の置換を省ける。
-/

universe u

namespace SHIGURE.Diagnostic.CellMap

variable {K M N : Cells.{u}} {T U V : Type*} {ρ : T → U} {σ : U → V}
    {S : Support K T} {R : Support M U} {P : Support N V} {A : Set T} {B : Set U} {C : Set V}

/-- 命題16.2 の恒等比較に関する `visibleMap` の補題。定義16.1 の支持単調性の下で、
支持と指定集合の恒等包含を用いる。 -/
theorem visibleMap_identity (hS : S.FaceMono) (A : Set T) :
    (identity K).visibleMap hS hS (maps_identity S) (Set.mapsTo_id A) =
      identity (S.visible hS A) := by
  apply CellMap.ext
  · exact funext fun _ => Subtype.ext rfl
  · funext x
    apply Option.map_injective Subtype.val_injective
    rw [visibleMap_e]
    rfl
  · funext x
    apply Option.map_injective Subtype.val_injective
    rw [visibleMap_f]
    rfl

/-- 命題16.2 の合成に関する `visibleMap` の補題。各段で定義16.1 の支持単調性、
条件 3 と指定集合の保存を使う。ラベルの保存は `preimage_labelSet_coarsen` による。 -/
theorem visibleMap_thenMap (m : CellMap K M) (n : CellMap M N)
    (hS : S.FaceMono) (hR : R.FaceMono) (hP : P.FaceMono)
    (hs : m.MapsSupport ρ S R) (hr : n.MapsSupport σ R P)
    (hAB : Set.MapsTo ρ A B) (hBC : Set.MapsTo σ B C) :
    (m.thenMap n).visibleMap hS hP (hs.thenMap hr) (hBC.comp hAB) =
      (m.visibleMap hS hR hs hAB).thenMap (n.visibleMap hR hP hr hBC) := by
  apply CellMap.ext
  · exact funext fun _ => Subtype.ext rfl
  · funext x
    apply Option.map_injective Subtype.val_injective
    rw [visibleMap_e, thenMap_e, thenMap_e, Option.map_bind,
      ← m.visibleMap_e hS hR hs hAB x, Option.bind_map]
    exact congrArg (Option.bind _) (funext fun y => (n.visibleMap_e hR hP hr hBC y).symm)
  · funext x
    apply Option.map_injective Subtype.val_injective
    rw [visibleMap_f, thenMap_f, thenMap_f, Option.map_bind,
      ← m.visibleMap_f hS hR hs hAB x, Option.bind_map]
    exact congrArg (Option.bind _) (funext fun y => (n.visibleMap_f hR hP hr hBC y).symm)

/-- 命題16.2 の制限の補題。条件 3 と指定集合の保存による `visibleMap` は、
セル対応を等しいものに取り替えても変わらない。 -/
theorem visibleMap_congr {m n : CellMap K M} (h : m = n)
    (hS : S.FaceMono) (hR : R.FaceMono) {hs : m.MapsSupport ρ S R}
    {hr : n.MapsSupport ρ S R} (hAB : Set.MapsTo ρ A B) :
    m.visibleMap hS hR hs hAB = n.visibleMap hS hR hr hAB := by
  subst n
  rfl

/-- 命題16.2 の制限の可換性を支える `visibleMap` の補題。定義16.1 の単調な支持と
指定集合を両側で広げ、各段で条件 3 と指定集合の保存が成り立つ場合を扱う。
支持の包含を恒等対応の支持整合として書き、合成則を適用する。 -/
theorem visibleMap_inclusion (m : CellMap K M)
    {S' : Support K T} {R' : Support M U} {A' : Set T} {B' : Set U}
    (hS : S.FaceMono) (hR : R.FaceMono) (hS' : S'.FaceMono) (hR' : R'.FaceMono)
    (i : (identity K).MapsSupport id S S') (j : (identity M).MapsSupport id R R')
    (ha : A ⊆ A') (hb : B ⊆ B') (hs : m.MapsSupport ρ S R) (hs' : m.MapsSupport ρ S' R')
    (hAB : Set.MapsTo ρ A B) (hAB' : Set.MapsTo ρ A' B') :
    (m.visibleMap hS hR hs hAB).thenMap ((identity M).visibleMap hR hR' j hb) =
      ((identity K).visibleMap hS hS' i ha).thenMap (m.visibleMap hS' hR' hs' hAB') := by
  rw [← visibleMap_thenMap, ← visibleMap_thenMap]
  exact visibleMap_congr ((thenMap_identity m).trans (identity_thenMap m).symm) hS hR'
    (hAB'.comp (show Set.MapsTo id A A' from ha))

/-- 命題16.2 の支持制限から元の支持への包含。各セルで交差の第一成分を用いて
条件 3 を満たす。 -/
theorem maps_restrict (S : Support K T) (A : Set T) :
    (identity K).MapsSupport id (S.restrict A) S where
  vertex _ _ h := h.1
  edge _ _ h := by cases h; exact fun _ hx => hx.1
  face _ _ h := by cases h; exact fun _ hx => hx.1

/-- 命題16.2 の支持制限の可換性を可視セル上で示す。定義16.1 の支持単調性と
条件 3、指定集合の保存を使い、粗側の制限集合 `D` には細側でその逆像を対応させる。 -/
theorem visibleMap_restrict (m : CellMap K M) (hS : S.FaceMono) (hR : R.FaceMono)
    (hs : m.MapsSupport ρ S R) (hAB : Set.MapsTo ρ A B) (D : Set U) :
    (m.visibleMap (hS.restrict (ρ ⁻¹' D)) (hR.restrict D)
        (hs.restrict (Set.mapsTo_preimage ρ D)) hAB).thenMap
      ((identity M).visibleMap (hR.restrict D) hR (maps_restrict R D) (Set.mapsTo_id B)) =
    ((identity K).visibleMap (hS.restrict (ρ ⁻¹' D)) hS (maps_restrict S (ρ ⁻¹' D))
      (Set.mapsTo_id A)).thenMap (m.visibleMap hS hR hs hAB) :=
  m.visibleMap_inclusion (hS.restrict _) (hR.restrict _) hS hR
    (maps_restrict S _) (maps_restrict R _) Set.Subset.rfl Set.Subset.rfl
    (hs.restrict (Set.mapsTo_preimage ρ D)) hs hAB hAB

end SHIGURE.Diagnostic.CellMap
