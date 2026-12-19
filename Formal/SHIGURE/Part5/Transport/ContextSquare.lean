import Formal.SHIGURE.Part5.Transport.ContextRun

/-!
# 定理14.10　宣言制限・係数変更と解族の輸送

## Implementation notes

宣言制限と係数変更には同じ正方形を用いる。横辺を reading、縦辺を制限または
係数変更とし、四頂点ごとに記録・端点・評価値の圏や型を選べるようにする。
擬関手表示では二経路の記録は指定された同型で比較されるため、対象の等式を
要求すると適用範囲が狭まる。そこで端点の同定に対する可換式を導き、
指定された比較そのものを構成8.8 の解族へ持ち上げる。
-/

open CategoryTheory
universe u v i m w u' v' i' m' w' u'' v'' i'' m'' w'' u''' v''' i''' m''' w'''
noncomputable section
namespace SHIGURE.Transport.Solution.Route

variable {X : Stage.{u,v,i,m,w}} {Y : Stage.{u',v',i',m',w'}}

/-- 設定14.9(4) の端点比較と固定対象の可換式から、任意の同定に対する
`Route.mark` の可換式を得る。 -/
theorem Commutes.mark {f g : Route X Y} {q : Comparison f g} (w : Commutes q)
    (c : X.C) (α : X.P.obj c ≅ X.a) :
    Y.P.map (q.records.hom.app c) ≫ (g.mark c α).hom = (f.mark c α).hom := by
  change Y.P.map (q.records.hom.app c) ≫ g.e.hom.app c ≫ g.B.map α.hom ≫ g.δ.hom =
    f.e.hom.app c ≫ f.B.map α.hom ≫ f.δ.hom
  rw [← Category.assoc, w.endpoint c, Category.assoc,
    ← q.models.hom.naturality_assoc α.hom, w.fixed]

variable {Z : Stage.{u'',v'',i'',m'',w''}} {T : Stage.{u''',v''',i''',m''',w'''}}
    {f : Route X Y} {g : Route Y T} {k : Route X Z} {l : Route Z T}
    (hf : f.Valid) (hg : g.Valid) (hk : k.Valid) (hl : l.Valid)
    {q : Comparison (f.thenDo g) (k.thenDo l)} (w : Commutes q)

/-- 定理14.10 の宣言制限・係数変更との整合。設定14.9(3) を満たす四辺と
同 (4) の原始比較から、解族の二つの合成関手を結ぶ自然同型を構成する。 -/
def squareIso : f.run hf ⋙ g.run hg ≅ k.run hk ⋙ l.run hl :=
  Stage.liftIso (H := f.run hf ⋙ g.run hg) (G := k.run hk ⋙ l.run hl)
    (Functor.isoWhiskerLeft X.forget q.records) (fun x => by
      rw [k.run_comp_iso hk l hl x, f.run_comp_iso hf g hg x]
      exact w.mark x.fst.fst x.fst.iso)

/-- `squareIso` の各成分を許容記録に射影すると、設定14.9(4) で指定した比較に戻る。 -/
theorem squareIso_fst (x : X.Sol) :
    ((squareIso hf hg hk hl w).hom.app x).fst.fst = q.records.hom.app x.fst.fst := rfl

include w in
/-- 定理14.10 の評価値の整合。設定14.9(4) の値写像の可換式を元の解の値に適用する。 -/
theorem square_value (x : X.Sol) :
    ((f.run hf ⋙ g.run hg).obj x).snd.as.val = ((k.run hk ⋙ l.run hl).obj x).snd.as.val :=
  w.values x.snd.as.val

end SHIGURE.Transport.Solution.Route
