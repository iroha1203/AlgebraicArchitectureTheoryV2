import Formal.SHIGURE.Part5.Transport.SolutionAdmissible

/-!
# 設定14.9(4)　各型の比較への作用

## Implementation notes

型とパラメータの写像に比較射の作用を付ける。出力型の作用をそのまま
生記録の比較に使う。型の間に等式しか用いない場合は離散的な作用を取れる。
-/

open CategoryTheory SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges
universe b h u v w z
noncomputable section
namespace SHIGURE.Transport.Solution

/-- 既に与えた対象写像に沿って比較を運ぶ。 -/
structure LiftMap {X Y : Type v} [Category.{w} X] [Category.{w} Y] (f : X → Y) where
  /-- 比較の像。 -/
  send : ∀ {x y : X}, (x ⟶ y) → (f x ⟶ f y)
  /-- 恒等の保存。 -/
  identity : ∀ x, send (𝟙 x) = 𝟙 _
  /-- 合成の保存。 -/
  composition : ∀ {x y z} (e : x ⟶ y) (d : y ⟶ z), send (e ≫ d) = send e ≫ send d

/-- 対象写像が定義上固定された関手。 -/
def LiftMap.act {X Y : Type v} [Category.{w} X] [Category.{w} Y] {f : X → Y}
    (l : LiftMap f) : X ⥤ Y where
  obj := f
  map := l.send
  map_id := l.identity
  map_comp := l.composition

variable {S : RuleShape.{u}} {W : Witness S} {R R' : RuleData.{u,v} S}
    [∀ i, Groupoid.{w} (R.Data i)] [∀ i, Groupoid.{w} (R'.Data i)]
    [∀ i, Groupoid.{w} (R.Parameter i)] [∀ i, Groupoid.{w} (R'.Parameter i)]

/-- 出力型での比較の作用を生記録のものとする。 -/
def LiftMap.records {θ : RuleMap R R'} (l : LiftMap (θ.onData S.outputType)) :
    Comparisons θ := ⟨l.send,l.identity,l.composition⟩

/-- 縦・横の両方に使う設定14.9(1) の写像。 -/
structure LiftReading (H : Rules.{u,v,w,z} R W) (H' : Rules.{u,v,w,z} R' W) where
  /-- 型と規則の作用。 -/
  θ : RuleMap R R'
  /-- 出力を含む全型での比較の作用。 -/
  types : ∀ i, LiftMap (θ.onData i)
  /-- パラメータの比較の作用。 -/
  params : ∀ i, LiftMap (θ.onParameter i)
  /-- 許容条件の保存。 -/
  preserves : ∀ i, Set.MapsTo (θ.onData i) (H.Q i) (H'.Q i)
  /-- 証人の各成分の保存。 -/
  witnesses : ∀ x, H'.witness (θ.onData S.outputType x) = W.map θ (H.witness x)
  /-- 候補の比較の像。 -/
  generators : RuleComparisonMap θ H.syntaxData.graph H'.syntaxData.graph
  /-- 関係式の保存。 -/
  relations : PreservesRuleRelations H.syntaxData H'.syntaxData generators
  /-- 評価時の比較は出力型の作用と整合する。 -/
  sound : GeneratorTransportSound generators (types S.outputType).act (fun _ => rfl)

/-- 出力型と全記録の比較は同じ作用である。 -/
def LiftReading.read {H : Rules.{u,v,w,z} R W} {H' : Rules.{u,v,w,z} R' W}
    (r : LiftReading H H') : Reading H H' where
  θ := r.θ
  preserves := r.preserves
  witnesses := r.witnesses
  comparisons := (r.types S.outputType).records
  generators := r.generators
  relations := r.relations
  sound := r.sound

end SHIGURE.Transport.Solution
