import Formal.SHIGURE.Part5.Transport.CompletePrimitiveLaws

/-!
# 系14.10a　許容条件の各項の型

## Implementation notes

等式や所属の補助型も、解の記録と同じ原始型の対応から作る。
判定用の式を通常の Test に解釈する時点で座標が決まり、
適用域・許容条件・評価条件で別個の値写像を選ぶ必要がない。
-/

universe i v
noncomputable section
namespace SHIGURE.Transport.Solution.Complete

/-- 成分の型の式を保持する型付き条件。 -/
inductive Condition {I : Type i} {U V : I → Type v} (e : ∀ a, U a ≃ V a)
    (X : Type v) : Type (max i (v+1)) where
  /-- 固定図式を含む成分の等式。 -/
  | equal {A : Type v} (d : RecordType e A) (left right : X → A)
  /-- 対応によって運ぶ関係または定義域への所属。 -/
  | member {A : Type v} (d : RecordType e A) (field : X → A) (region : Set A)
  /-- 各成分で同時に判定する。 -/
  | all {J : Type v} (parts : J → Condition e X)
  /-- 選言。 -/
  | either (left right : Condition e X)
  /-- 否定。 -/
  | neg (part : Condition e X)

namespace Condition
variable {I : Type i} {U V : I → Type v} {e : ∀ a, U a ≃ V a} {X : Type v}

/-- 全ての等式と関係の値写像を型の式から計算する。 -/
def test : Condition e X → Test X
  | .equal d f g => .equal d.change f g
  | .member d f P => .member d.change f P
  | .all c => .all fun j => (c j).test
  | .either a b => .either a.test b.test
  | .neg a => .neg a.test

/-- 任意の関係を、その成分の型と組にして指定できる。 -/
theorem represents (d : RecordType e X) (P : Set X) :
    (Condition.member d id P).test.holds = P := rfl

end Condition
end SHIGURE.Transport.Solution.Complete
