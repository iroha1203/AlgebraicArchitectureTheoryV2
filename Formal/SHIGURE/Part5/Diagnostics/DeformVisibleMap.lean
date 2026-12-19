import Formal.SHIGURE.Part5.Diagnostics.DeformCellMap

/-!
# 定理16.22　支持制限と原始セル対応の鎖写像

## Implementation notes

命題16.2 の辺・面の像は退化を含むので、可視部分系からの包含と
`CellMap.atom` の可換性を両次数に共通の補題とする。像がある場合に毎回
可視性を証明し直す代わりに、`visibleMap` の射影公式で元のセル名を読み、
定理16.22 の鎖写像の制限と全体の自由加群上で比較する。
-/

universe u v r
namespace SHIGURE.Diagnostic.Deformation

variable {K L : Cells.{u}} {Λ : Type r} [CommRing Λ]

/-- 定理16.22 の包含に関する補題。命題16.2 の可視な像はその名前を保ち、退化は零に移る。 -/
private theorem embed_atom {T : Type v} {X : Type u} {P : X → Set T} {A : Set T}
    (x : Option (Seen P A)) :
    embed Λ P A (CellMap.atom Λ x) = CellMap.atom Λ (x.map Subtype.val) := by
  cases x with
  | none => exact map_zero _
  | some y => exact embed_single A y 1

/-- 定理16.22 の鎖写像が命題16.2 のセル対応から来るとき、任意の支持への制限は
可視部分系の対応が誘導する鎖写像に等しい。単調性は定義16.1、対応の整合性と
支持保存は命題16.2、鎖写像の支持条件は定理16.22 の各基底式に由来する。 -/
theorem restrict_eq_fromMap {T : Type v} {U : Support K T} {W : Support L T}
    (a : Chain K L Λ) (ha : a.Supported U W) (hu : U.FaceMono) (hw : W.FaceMono)
    (A : Set T) (m : CellMap K L) (hm : m.Compatible) (hs : m.MapsSupport id U W)
    (e : a = fromMap m hm Λ) :
    a.restrict ha hu hw A = fromMap (m.visibleMap hu hw hs (Set.mapsTo_id A))
      (hm.visibleMap hu hw hs (Set.mapsTo_id A)) Λ := by
  refine fromMap_ext _ _ _ ?_ ?_ ?_
  · intro x
    apply embed_injective A Λ W.v
    erw [Chain.embed_restrict_v, embed_single, embed_single, e, (fromMap_single m hm Λ).1]
    rfl
  · intro x
    apply embed_injective A Λ W.e
    erw [Chain.embed_restrict_e, embed_single, e, (fromMap_single m hm Λ).2.1,
      embed_atom, m.visibleMap_e hu hw hs (Set.mapsTo_id A) x]
  · intro x
    apply embed_injective A Λ W.f
    erw [Chain.embed_restrict_f, embed_single, e, (fromMap_single m hm Λ).2.2,
      embed_atom, m.visibleMap_f hu hw hs (Set.mapsTo_id A) x]

end SHIGURE.Diagnostic.Deformation
