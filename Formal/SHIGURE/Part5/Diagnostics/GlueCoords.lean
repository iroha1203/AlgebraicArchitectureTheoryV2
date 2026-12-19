import Formal.SHIGURE.Part5.Diagnostics.GlueMap

/-!
# 定理16.24　制限写像のセルごとの評価

## Implementation notes

式 (16.24a) の制限には、元のセル系上で恒等な対応を使う。実セル交差からの
射影では支持点の型が変わるので、可視性のwitnessを固定せず、セル名の一致 `h` で
評価点を指定する。命題16.2 の双対の評価式は定義16.1 の可換環係数で使える。
-/

universe u v w i r

namespace SHIGURE.Diagnostic.Gluing.Area

variable {K : Cells.{u}} {T : Type v} {U : Type w} {I : Type i}
    (P : Area K T I) (Q : Area K U I) (Λ : Type r) [CommRing Λ] (ρ : T → U)
    (hs : (CellMap.identity K).MapsSupport ρ P.support Q.support)
    (hv : ∀ l, Set.MapsTo ρ (P.values l) (Q.values l))

/-- 式 (16.24a) の `Area.map` の頂点公式。命題16.2 の支持とラベルの保存で
像の可視性を得て、同じ頂点名を持つ `y` で制限前の関数を読む。 -/
theorem map_zero_apply (z : Family.C0 Q.cells Λ) (l : I)
    (x : (P.cells l).V) (y : (Q.cells l).V) (h : x.val = y.val) :
    (P.map Q Λ (CellMap.identity K) ρ (CellMap.compatible_identity K) hs hv).f 0 z l x =
      z l y := by
  refine Eq.trans (CellMap.shortMap_τ₁_apply _ Λ
    ((CellMap.compatible_identity K).visibleMap P.mono Q.mono hs (hv l)) (z l) x) ?_
  exact congrArg (z l) (Subtype.ext h)

/-- 式 (16.24a) の `Area.map` の辺公式。命題16.2 の支持とラベルの保存の下で、
恒等対応の辺は退化せず、辺名の一致から可視な像が決まる。 -/
theorem map_one_apply (z : Family.C1 Q.cells Λ) (l : I)
    (x : (P.cells l).E) (y : (Q.cells l).E) (h : x.val = y.val) :
    (P.map Q Λ (CellMap.identity K) ρ (CellMap.compatible_identity K) hs hv).f 1 z l x =
      z l y := by
  refine Eq.trans (CellMap.shortMap_τ₂_apply _ Λ
    ((CellMap.compatible_identity K).visibleMap P.mono Q.mono hs (hv l)) (z l) x) ?_
  rw [((CellMap.identity K).visibleMap_e_eq_some_iff P.mono Q.mono hs (hv l) x y).mpr
      (congrArg some h)]
  rfl

/-- 式 (16.24a) の `Area.map` の面公式。命題16.2 の支持とラベルの保存の下で、
恒等対応では面名の一致だけで像を指定でき、三辺の相異性を要しない。 -/
theorem map_two_apply (z : Family.C2 Q.cells Λ) (l : I)
    (x : (P.cells l).F) (y : (Q.cells l).F) (h : x.val = y.val) :
    (P.map Q Λ (CellMap.identity K) ρ (CellMap.compatible_identity K) hs hv).f 2 z l x =
      z l y := by
  refine Eq.trans (CellMap.shortMap_τ₃_apply _ Λ
    ((CellMap.compatible_identity K).visibleMap P.mono Q.mono hs (hv l)) (z l) x) ?_
  rw [((CellMap.identity K).visibleMap_f_eq_some_iff P.mono Q.mono hs (hv l) x y).mpr
      (congrArg some h)]
  rfl

end SHIGURE.Diagnostic.Gluing.Area
