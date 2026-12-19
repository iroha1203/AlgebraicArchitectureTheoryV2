import Formal.SHIGURE.Part5.Transport.ContextRun
import Formal.SHIGURE.Part3.ConstrainedChanges.StrictConditionalFamily

/-!
# 設定14.9(4)　構成8.8 の文脈と係数の族

## Implementation notes

底の射は宣言制限、係数変更およびその合成を含められる。
第8章の記録から意味射への比較、端点の選択、固定した実現を使い、
評価の族を組み立てる前に必要なデータを分離する。
-/

open CategoryTheory SHIGURE.ConstrainedChanges
universe b h u v i k w u' v' i' k' w'
noncomputable section
namespace SHIGURE.Transport.Solution

variable {B : Type b} [Category.{h} B]

/-- 構成8.8 で評価の比較を構成する前の入力。 -/
structure System (B : Type b) [Category.{h} B] where
  /-- 許容記録の族。 -/
  R : Pseudofunctor (LocallyDiscrete B) Cat.{v,u}
  /-- 記録間の比較はすべて可逆。 -/
  invertible : ∀ a : B, IsGroupoid (R.obj ⟨a⟩)
  /-- 意味圏の族。 -/
  A : Pseudofunctor (LocallyDiscrete B) Cat.{k,i}
  /-- 変更を取り出す。 -/
  Φ : FamilyComparison R (SHIGURE.SemanticChanges.changeFamily A)
  /-- 固定する側。 -/
  p : EndpointChoice
  /-- 固定する実現とその輸送の比較。 -/
  fixed : FamilyComparison (terminalGroupoidFamily (B := B)) (modelComparisonFamily A)
  /-- 出力値の関手。 -/
  E : B ⥤ Type w
  /-- 許容値の部分関手。 -/
  V : Subfunctor E

namespace System

variable (D : System.{b,h,u,v,i,k,w} B)

/-- 各文脈の許容記録には元の比較を使う。 -/
instance recordGroupoid (a : B) : Groupoid (D.R.obj ⟨a⟩) :=
  letI := D.invertible a
  Groupoid.ofIsGroupoid

/-- 第8章の始域または終域の取り出し。 -/
abbrev ends := D.Φ.comp (D.p.family D.A)

/-- 固定対象を一点で取り出す。 -/
abbrev point (a : B) := (D.fixed.app a).obj ⟨PUnit.unit⟩

/-- 評価式を与えるための同定付き記録。 -/
abbrev Marked (a : B) := EndpointFiber (D.ends.app a) (D.point a)

/-- 原始式の族。 -/
abbrev Tests := ∀ a : B, Formula (D.Marked a) (D.E.obj a)

/-- 与えた文脈で解族の入力を取り出す。 -/
def stage (t : D.Tests) (a : B) : Stage where
  C := D.R.obj ⟨a⟩
  M := (modelComparisonFamily D.A).obj ⟨a⟩
  P := D.ends.app a
  a := D.point a
  E := D.E.obj a
  t := t a
  V := D.V.obj a

/-- 底の射を一度適用する経路。 -/
def move (t : D.Tests) {a b : B} (f : a ⟶ b) : Route (D.stage t a) (D.stage t b) where
  L := (D.R.map f.toLoc).toFunctor
  B := ((modelComparisonFamily D.A).map f.toLoc).toFunctor
  e := D.ends.naturality f
  δ := ((D.fixed.naturality f).app ⟨PUnit.unit⟩).symm
  j := D.E.map f

end System
end SHIGURE.Transport.Solution
