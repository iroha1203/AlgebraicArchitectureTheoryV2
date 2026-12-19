import Formal.SHIGURE.Part5.Transport.ContextSquare

/-!
# 定理14.10　宣言制限と係数変更の単位・合成比較

## Implementation notes

設定14.9(4) の擬関手表示では、記録の単位・合成比較が恒等射とは限らない。
そこで記録の自然同型を `Stage.liftIso` で持ち上げ、解族の比較を記録へ射影したときに
指定された成分が得られることを示す。二段の輸送には各段の `Valid` を使うため、
合成経路の評価式に対する別の保存証明は要らない。
-/

open CategoryTheory
universe u v i k w u' v' i' k' w' u'' v'' i'' k'' w''
noncomputable section
namespace SHIGURE.Transport.Solution.Route

variable {X : Stage.{u,v,i,k,w}} {Y : Stage.{u',v',i',k',w'}}
    {Z : Stage.{u'',v'',i'',k'',w''}}

/-- 定理14.10 の単位比較。設定14.9(3) の輸送に (4) の単位の可換式を適用する。 -/
def unitIso (f : Route X X) (hf : f.Valid) (q : Comparison f (unit X)) (h : Commutes q) :
    f.run hf ≅ 𝟭 X.Sol :=
  Stage.liftIso (X := X) (Y := X) (H := f.run hf) (G := 𝟭 X.Sol)
    (Functor.isoWhiskerLeft X.forget q.records) (fun x => by
      have hx := h.mark x.fst.fst x.fst.iso
      rw [unit_mark] at hx
      exact hx)

/-- 定理14.10 の単位整合に使う `unitIso` の射影。設定14.9(4) の記録の比較を得る。 -/
theorem unitIso_fst (f : Route X X) (hf : f.Valid) (q : Comparison f (unit X))
    (h : Commutes q) (x : X.Sol) :
    ((unitIso f hf q h).hom.app x).fst.fst = q.records.hom.app x.fst.fst := rfl

/-- 定理14.10 の合成比較。設定14.9(3) の一段と二段の輸送を (4) の合成条件で結ぶ。 -/
def compIso (f : Route X Y) (g : Route Y Z) (k : Route X Z)
    (hf : f.Valid) (hg : g.Valid) (hk : k.Valid)
    (q : Comparison k (f.thenDo g)) (h : Commutes q) :
    k.run hk ≅ f.run hf ⋙ g.run hg :=
  Stage.liftIso (X := X) (Y := Z) (H := k.run hk) (G := f.run hf ⋙ g.run hg)
    (Functor.isoWhiskerLeft X.forget q.records) (fun x => by
      rw [f.run_comp_iso hf g hg x]
      exact h.mark x.fst.fst x.fst.iso)

/-- 定理14.10 の合成整合に使う `compIso` の射影。設定14.9(4) の記録の比較を得る。 -/
theorem compIso_fst (f : Route X Y) (g : Route Y Z) (k : Route X Z)
    (hf : f.Valid) (hg : g.Valid) (hk : k.Valid)
    (q : Comparison k (f.thenDo g)) (h : Commutes q) (x : X.Sol) :
    ((compIso f g k hf hg hk q h).hom.app x).fst.fst = q.records.hom.app x.fst.fst := rfl

end SHIGURE.Transport.Solution.Route
