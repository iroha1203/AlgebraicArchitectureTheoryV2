import Formal.SHIGURE.Part5.Transport.ContextSystem

/-!
# 定理14.10　原始読み取りから構成8.8 の擬関手へ

## Implementation notes

評価の比較を原始読み取りと演算の可換性から作る。
第8章の二度の引き戻しで得る擬関手に代入し、底の射の作用が
経路の関手と一致することを確かめる。
-/

open CategoryTheory SHIGURE.ConstrainedChanges
universe b h u v i k w u' v' i' k' w'
noncomputable section
namespace SHIGURE.Transport.Solution

variable {B : Type b} [Category.{h} B]
namespace System

variable (D : System.{b,h,u,v,i,k,w} B) (t : D.Tests)
    (leaves : ∀ {a b : B} (f : a ⟶ b),
      Formula.Respects (D.move t f).marked (t a) (t b) (D.E.map f))

/-- 部分関手の条件を評価式の保存に加える。 -/
theorem valid {a b : B} (f : a ⟶ b) (h : Formula.Respects (D.move t f).marked
    (t a) (t b) (D.E.map f)) : (D.move t f).Valid :=
  ⟨h,fun {_} hx => D.V.map f hx⟩

/-- 離散圏での単位と合成は同じ対象間の射の一意性で検査できる。 -/
private theorem value_ext {E : Type w} {x y : Discrete E} (f g : x ⟶ y) : f = g :=
  Subsingleton.elim _ _

/-- 評価式を各底で評価して得る擬自然変換。 -/
def evaluate : FamilyComparison
    (endpointChangeFamily D.R (modelComparisonFamily D.A) D.ends (fixedModelPoint D.fixed))
    (discreteValueFamily D.E) where
  app a := (t a).evaluation
  naturality f := Formula.comparison (leaves f)
  unit a _ := value_ext (E := D.E.obj a) _ _
  composition {_ _ c} _ _ _ := value_ext (E := D.E.obj c) _ _

/-- 第8章の両端の意味的な解族擬関手を原始データから構成する。 -/
abbrev family :=
  semanticConditionalRecordFamily D.R D.Φ D.p D.fixed D.E D.V (D.evaluate t leaves)

/-- 二つの端点ファイバーを明示した底の射の作用。 -/
abbrev action {a b : B} (f : a ⟶ b) : (D.stage t a).Sol ⥤ (D.stage t b).Sol :=
  ((D.family t leaves).map f.toLoc).toFunctor

/-- 輸送先の同定を経路の成分で計算する。 -/
theorem move_iso {a b : B} (f : a ⟶ b) (x : (D.stage t a).Sol) :
    (((D.family t leaves).map f.toLoc).toFunctor.obj x).fst.iso =
      (D.move t f).mark x.fst.fst x.fst.iso := rfl

/-- 許容記録の比較への作用を与える。 -/
theorem move_map {a b : B} (f : a ⟶ b) {x y : (D.stage t a).Sol} (g : x ⟶ y) :
    (((D.family t leaves).map f.toLoc).toFunctor.map g).fst.fst =
      (D.move t f).L.map g.fst.fst := rfl

end System
end SHIGURE.Transport.Solution
