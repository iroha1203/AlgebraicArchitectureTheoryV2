import Formal.SHIGURE.Part5.Diagnostics.DeformVisibleMap

/-!
# 定理16.22　原始比較と支持を制限した Law 値成分

## Implementation notes

基本変形の前後で reading は固定する。両側で同じラベル集合を使えるよう、
終点の入力には始点の reading と終点の支持を組み合わせる。二つの reading の
等式で可視部分系の型を移送する方法に比べ、命題16.2 の比較をそのまま計算できる。
支持の制限は両側の各セルで先に行い、ラベルと制限集合の双方に属する点で
可視性を判定する。
-/

universe u v r s t
namespace SHIGURE.Diagnostic.Deformation

variable {K L : Cells.{u}} {T : Type v}

/-- 定理16.22 の鎖写像の支持条件は命題16.2 の支持制限で保たれる。
各基底像の支持包含の両辺を同じ集合と交差させる。 -/
theorem Chain.Supported.inter {Λ : Type r} [CommRing Λ] {a : Chain K L Λ}
    {U : Support K T} {W : Support L T} (ha : a.Supported U W) (B : Set T) :
    a.Supported (U.restrict B) (W.restrict B) where
  v x y h := Set.inter_subset_inter_left B (ha.v x y h)
  e x y h := Set.inter_subset_inter_left B (ha.e x y h)
  f x y h := Set.inter_subset_inter_left B (ha.f x y h)

/-- 定理16.22 の原始収縮に対する双対比較。定義16.1 の十分な reading を固定し、
命題16.2 の整合性・支持保存と定理16.22 の基底式による鎖写像の同定から、任意の
可換環、支持部分集合、Law 値で、実際の成分射と制限した鎖写像の双対を同定する。 -/
theorem component_eq_pull {S I : Type s} {V : I → Type t} {D : ReadingData S I V}
    (P : Input D K T) (Q : Input D L T) (Λ : Type r) [CommRing Λ]
    (a : Chain K L Λ) (ha : a.Supported P.support Q.support)
    (m : CellMap K L) (hm : m.Compatible) (hs : m.MapsSupport id P.support Q.support)
    (e : a = fromMap m hm Λ) (B : Set T) (l : Label D.value) :
    let R : Input D L T := { Q with q := P.q, surj := P.surj, sufficient := P.sufficient }
    Three.map ((P.restrict B).component (R.restrict B) Λ m id rfl hm
      (hs.restrict (Set.mapsTo_id B)) l) =
    (a.restrict (ha.inter B) (P.restrict B).mono (Q.restrict B).mono
      (labelSet D.value P.q P.surj l)).pull := by
  rw [restrict_eq_fromMap a (ha.inter B) (P.restrict B).mono (Q.restrict B).mono
    _ m hm (hs.restrict (Set.mapsTo_id B)) e, fromMap_pull]
  rfl

end SHIGURE.Diagnostic.Deformation
