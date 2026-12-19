import Formal.SHIGURE.Part3.ConstrainedChanges.ConstrainedFamily

/-!
# 設定14.9　原始規則と記録の輸送

## Implementation notes

定義8.1 と同じ型・規則記号を使う。証人は指定型の成分を有限回
対にしたものとして読み出し、各葉をその型の写像で運ぶ。
生成候補の比較とは独立に、出力型の全記録間の比較にも作用させる。
Comparisons は対象写像を既に与えた型写像に固定するための表示で、
raw で mathlib の関手に戻す。規則の射の公理は対応する成分の保存だけを
課す。反映や同値はここで指定せず、別途定理の仮定とする。
-/

open CategoryTheory SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges
universe u v w z i k i' k' m n
noncomputable section
namespace SHIGURE.Transport.Solution

variable {S : RuleShape.{u}} {R R' : RuleData.{u,v} S}

/-- 記録に付随する証人の組の型。 -/
inductive Witness (S : RuleShape.{u}) where
  /-- 補助データがない場合。 -/
  | empty
  /-- 一つの指定型の証人。 -/
  | atom (i : S.TypeName)
  /-- 順序を持つ証人の対。 -/
  | pair (first second : Witness S)

/-- 証人の型を規則のデータ型で解釈する。 -/
def Witness.Value (R : RuleData.{u,v} S) : Witness S → Type v
  | .empty => PUnit
  | .atom i => R.Data i
  | .pair a b => a.Value R × b.Value R

/-- 組の写像は各成分の写像から決まる。 -/
def Witness.map (θ : RuleMap R R') : (W : Witness S) → W.Value R → W.Value R'
  | .empty,_ => PUnit.unit
  | .atom i,x => θ.onData i x
  | .pair a b,x => (a.map θ x.1,b.map θ x.2)

/-- 二段階の証人を運ぶ計算式。 -/
theorem Witness.map_pair (θ : RuleMap R R') (a b : Witness S) (x : a.Value R) (y : b.Value R) :
    (pair a b).map θ (x,y) = (a.map θ x,b.map θ y) := rfl

variable [Groupoid.{w} (R.Data S.outputType)] [Groupoid.{w} (R'.Data S.outputType)]

/-- 設定14.9(1) の全比較に必要な作用。対象上の作用は規則の写像で固定する。 -/
structure Comparisons (θ : RuleMap R R') where
  /-- 生記録の全比較を対応する比較に送る。 -/
  send : ∀ {x y : R.Data S.outputType}, (x ⟶ y) →
    (θ.onData S.outputType x ⟶ θ.onData S.outputType y)
  /-- 恒等の保存。 -/
  identity : ∀ x, send (𝟙 x) = 𝟙 _
  /-- 比較の合成の保存。 -/
  composition : ∀ {x y z} (f : x ⟶ y) (g : y ⟶ z), send (f ≫ g) = send f ≫ send g

/-- 生記録の関手。 -/
def Comparisons.raw {θ : RuleMap R R'} (c : Comparisons θ) :
    R.Data S.outputType ⥤ R'.Data S.outputType where
  obj := θ.onData _
  map := c.send
  map_id := c.identity
  map_comp := c.composition

/-- 逆比較の保存は関手性から従う。 -/
theorem Comparisons.inverse {θ : RuleMap R R'} (c : Comparisons θ)
    {x y : R.Data S.outputType} (f : x ⟶ y) :
    c.send (inv f) = inv (c.send f) :=
  c.raw.map_inv f

/-- 許容条件、比較表示および証人の取り出し方を備えた定義8.1 の規則。 -/
structure Rules (R : RuleData.{u,v} S) [Groupoid.{w} (R.Data S.outputType)] (W : Witness S) where
  /-- 独立に指定する全型の許容条件。 -/
  Q : AdmissibleData R
  /-- 出力型の比較不変性。 -/
  invariant : ComparisonInvariant R Q
  /-- 候補の生成辺と関係。 -/
  syntaxData : RulePresentation.{u,v,w,z} R
  /-- 記録に保持した証人。 -/
  witness : R.Data S.outputType → W.Value R

variable {W : Witness S} {H : Rules.{u,v,w,z} R W} {H' : Rules.{u,v,w,z} R' W}

/-- 設定14.9(1)。適用域と解釈の可換式は第8章の RuleMap に含まれる。 -/
structure Reading (H : Rules.{u,v,w,z} R W) (H' : Rules.{u,v,w,z} R' W) where
  /-- 型とパラメータ上の写像。 -/
  θ : RuleMap R R'
  /-- 全型の独立の条件を保存。 -/
  preserves : ∀ i, Set.MapsTo (θ.onData i) (H.Q i) (H'.Q i)
  /-- 証人の写像は型ごとの作用の組。 -/
  witnesses : ∀ x, H'.witness (θ.onData S.outputType x) = W.map θ (H.witness x)
  /-- 生記録間の比較の作用。 -/
  comparisons : Comparisons θ
  /-- 比較生成元への作用。 -/
  generators : RuleComparisonMap θ H.syntaxData.graph H'.syntaxData.graph
  /-- 関係式を目標の商で満たす。 -/
  relations : PreservesRuleRelations H.syntaxData H'.syntaxData generators
  /-- 生成辺の意味を保つ。 -/
  sound : GeneratorTransportSound generators comparisons.raw (fun _ => rfl)

end SHIGURE.Transport.Solution
