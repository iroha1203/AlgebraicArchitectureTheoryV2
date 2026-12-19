import Formal.SHIGURE.Part5.Transport.ContextStage

/-!
# 設定14.9(4)　端点の輸送経路

## Implementation notes

原始条件は記録、端点、値の各経路について与える。
単位・合成をここで定義すると、一段と二段の比較にも二つの順序の比較にも
同じ可換式を使える。解族への作用は経路データに含めない。
-/

open CategoryTheory CategoryTheory.Limits SHIGURE.ConstrainedChanges
universe u v i k w u' v' i' k' w' u'' v'' i'' k'' w''
noncomputable section
namespace SHIGURE.Transport.Solution

/-- 記録と端点の比較、固定対象の同定、値写像。 -/
structure Route (X : Stage.{u,v,i,k,w}) (Y : Stage.{u',v',i',k',w'}) where
  /-- 記録を送る。 -/
  L : X.C ⥤ Y.C
  /-- 意味圏から得る端点の作用。 -/
  B : X.M ⥤ Y.M
  /-- 対応する端点の比較。 -/
  e : L ⋙ Y.P ≅ X.P ⋙ B
  /-- 固定した対象の輸送。 -/
  δ : B.obj X.a ≅ Y.a
  /-- 出力の輸送。 -/
  j : X.E → Y.E

namespace Route

variable {X : Stage.{u,v,i,k,w}} {Y : Stage.{u',v',i',k',w'}}
    {Z : Stage.{u'',v'',i'',k'',w''}}

/-- 単位の経路。 -/
def unit (X : Stage) : Route X X :=
  ⟨𝟭 _,𝟭 _,Iso.refl _,Iso.refl _,id⟩

/-- 二段階の経路。第二の端点比較に第一の比較の像を続ける。 -/
def thenDo (f : Route X Y) (g : Route Y Z) : Route X Z where
  L := f.L ⋙ g.L
  B := f.B ⋙ g.B
  e := Functor.isoWhiskerLeft f.L g.e ≪≫ Functor.isoWhiskerRight f.e g.B
  δ := g.B.mapIso f.δ ≪≫ g.δ
  j := g.j ∘ f.j

/-- 端点同定への作用。 -/
def mark (f : Route X Y) (c : X.C) (α : X.P.obj c ≅ X.a) :
    Y.P.obj (f.L.obj c) ≅ Y.a :=
  f.e.app c ≪≫ f.B.mapIso α ≪≫ f.δ

/-- 単位の計算。 -/
theorem unit_mark (c : X.C) (α : X.P.obj c ≅ X.a) :
    (unit X).mark c α = α := by
  apply Iso.ext
  change 𝟙 _ ≫ α.hom ≫ 𝟙 _ = _
  simp

/-- 二度運んだ同定と合成経路で運んだ同定は一致する。 -/
theorem thenDo_mark (f : Route X Y) (g : Route Y Z) (c : X.C) (α : X.P.obj c ≅ X.a) :
    (f.thenDo g).mark c α = g.mark _ (f.mark c α) := by
  apply Iso.ext
  change (g.e.hom.app _ ≫ g.B.map (f.e.hom.app c)) ≫
      g.B.map (f.B.map α.hom) ≫ g.B.map f.δ.hom ≫ g.δ.hom =
    g.e.hom.app _ ≫ g.B.map (f.e.hom.app c ≫ f.B.map α.hom ≫ f.δ.hom) ≫ g.δ.hom
  simp only [CategoryTheory.Functor.map_comp,Category.assoc]

/-- 同じ始点と終点を持つ経路の比較。記録と端点だけを動かす。 -/
structure Comparison (f g : Route X Y) where
  /-- 許容記録の比較。 -/
  records : f.L ≅ g.L
  /-- 端点関手の比較。 -/
  models : f.B ≅ g.B

/-- 設定14.9(4) の端点、固定対象、出力における原始可換式。 -/
structure Commutes {f g : Route X Y} (q : Comparison f g) : Prop where
  /-- 比較を先に適用する二通りの経路。 -/
  endpoint (c : X.C) : Y.P.map (q.records.hom.app c) ≫ g.e.hom.app c =
    f.e.hom.app c ≫ q.models.hom.app (X.P.obj c)
  /-- 固定対象上の同定。 -/
  fixed : q.models.hom.app X.a ≫ g.δ.hom = f.δ.hom
  /-- 出力値の可換式。 -/
  values (x : X.E) : f.j x = g.j x

end Route
end SHIGURE.Transport.Solution
