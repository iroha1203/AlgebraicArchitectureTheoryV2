import Formal.SHIGURE.Part5.Transport.CompletePrimitive
import Formal.SHIGURE.Part5.Transport.ExactLawValues
import Formal.SHIGURE.Part5.Transport.ModeObservation

/-!
# 系14.10a　完全対応に含まれる各成分

## Implementation notes

係数固定の実現を取り出す前の三方式共通の計算。
実現ごとの同型を値の表示と各 sort に適用し、原始評価事実の添字と
宣言は底同型から一度だけ取る。型が偶然同じであっても sort を区別する。
-/

open CategoryTheory SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges
universe u v w z i k n h g
noncomputable section
namespace SHIGURE.Transport.Solution.Complete

variable {I : Type i} {K : I → Type i} {J : Type k} [Category.{n} J]
    {r : J ⥤ Exact.Base K} {M : Jᵒᵖ ⥤ Cat.{h,g}} (D : Exact.Row r M)
    {b b' : J}

/-- 担体に作用する実際の構造同型の成分。 -/
def sortEquiv {S : Signature.{i}} {A B : Structure S} (f : A ≅ B) (s : S.SortType) :
    A.carrier s ≃ B.carrier s where
  toFun := f.hom.onSort s
  invFun := f.inv.onSort s
  left_inv x := congrArg (fun g : A ⟶ A => g.onSort s x) f.hom_inv_id
  right_inv x := congrArg (fun g : B ⟶ B => g.onSort s x) f.inv_hom_id

/-- 共通の対応で運ぶ原始型の位置。 -/
inductive Atom (b : J) where
  /-- 原始評価事実に付ける名前。 -/
  | label
  /-- 言語の宣言。 -/
  | decl
  /-- 指定された値。 -/
  | point
  /-- 各実現での表示値。 -/
  | value (X : D.projection.Fiber b)
  /-- 各実現での各 sort の担体。 -/
  | state (X : D.projection.Fiber b) (s : (D.evaluation.functor.obj X.val.data.obj).lang.P.signature.SortType)

namespace Atom

/-- 記録と評価で用いる型。 -/
def source : Atom D b → Type i
  | .label => (r.obj b).lang.Index
  | .decl => Declaration (r.obj b).lang.P
  | .point => Exact.Base.Point (r.obj b)
  | .value X => Exact.Values.Point (D.evaluation.display.values.obj X.val.data.obj)
  | .state X s => (D.evaluation.read X.val.data.obj).obj.carrier s

variable (e : b ≅ b')
    (c : ∀ X : D.projection.Fiber b,
      Exact.Evaluation.Change (D := D.evaluation) X.val (D.atSource e X))

/-- 同じ底同型と座標の選択による目標型と各成分の写像。 -/
def components : (a : Atom D b) → Σ T : Type i, source D a ≃ T
  | .label => ⟨_, Exact.Total.indices (r.mapIso e)⟩
  | .decl => ⟨_, Exact.declarations ((Exact.Base.vocabulary K).mapIso (r.mapIso e))⟩
  | .point => ⟨_, Exact.Base.pointEquiv (r.mapIso e)⟩
  | .value X => ⟨_, Exact.Values.pointEquiv (D.evaluation.display.values.mapIso (c X).iso)⟩
  | .state X s => ⟨_, sortEquiv
      (Exact.Native.structureIso (D.evaluation.functor.mapIso (c X).iso)) s⟩

/-- 各原始型で記録にも値にも用いる対応。 -/
def map (a : Atom D b) : source D a ≃ (components D e c a).1 := (components D e c a).2

end Atom
end SHIGURE.Transport.Solution.Complete
