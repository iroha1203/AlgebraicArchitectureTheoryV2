import Formal.SHIGURE.Part5.Transport.ContextRoute

/-!
# 定理14.10　原始式の輸送と経路の計算

## Implementation notes

一段の輸送は設定14.9(3) の葉と演算の可換式からのみ作る。
二段の輸送では、一段ごとの解族関手の合成について同定を計算する。
-/

open CategoryTheory CategoryTheory.Limits SHIGURE.ConstrainedChanges
universe u v i k w u' v' i' k' w' u'' v'' i'' k'' w''
noncomputable section
namespace SHIGURE.Transport.Solution

namespace Route
variable {X : Stage.{u,v,i,k,w}} {Y : Stage.{u',v',i',k',w'}}
    {Z : Stage.{u'',v'',i'',k'',w''}}

/-- 同定付き記録への作用。 -/
abbrev marked (f : Route X Y) := endpointFiberMap f.L f.B f.e X.a Y.a f.δ

/-- 設定14.9(3) の葉、演算、出力条件の保存。 -/
structure Valid (f : Route X Y) : Prop where
  /-- 有限式の各段の可換性。 -/
  formula : Formula.Respects f.marked X.t Y.t f.j
  /-- 部分集合の保存。 -/
  subset : Set.MapsTo f.j X.V Y.V

variable (f : Route X Y) (h : f.Valid)

/-- 設定14.9(3) を検査した経路の解族関手。 -/
def run : X.Sol ⥤ Y.Sol := transport h.formula h.subset

/-- 記録への射影は比較を含めて元の関手と可換。 -/
theorem run_forget : f.run h ⋙ Y.forget = X.forget ⋙ f.L := rfl

/-- 一段の同定の計算。 -/
theorem run_iso (x : X.Sol) :
    ((f.run h).obj x).fst.iso = f.mark x.fst.fst x.fst.iso := rfl

/-- 二段の輸送で得た同定を原始データの合成で読む。 -/
theorem run_comp_iso (g : Route Y Z) (k : g.Valid) (x : X.Sol) :
    (((f.run h ⋙ g.run k).obj x).fst.iso) = (f.thenDo g).mark x.fst.fst x.fst.iso :=
  (f.thenDo_mark g _ _).symm

/-- 任意の解で出力の写像そのものを得る。 -/
theorem run_value (x : X.Sol) : ((f.run h).obj x).snd.as.val = f.j x.snd.as.val :=
  transport_value _ _ x

end Route
end SHIGURE.Transport.Solution
