import Formal.SHIGURE.Part5.Transport.SolutionReading

/-!
# 系14.10a　独立な許容条件の原始式

## Implementation notes

等式の各辺と関係への入力をそれぞれ共役で運ぶ。関係や定義域の
解釈はその成分の像とし、条件を組み立て直した後で保存反映を示す。
条件の添字は任意で、空の族を含む。
-/

open CategoryTheory SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges
universe u v w z i k i' k' m n
noncomputable section
namespace SHIGURE.Transport.Solution.Complete

/-- 型付き成分の等式、関係・定義域への所属と条件の族。
固定図式の各正方形も射の等式として扱える。 -/
inductive Test (X : Type v) : Type (v+1) where
  /-- 同じ型の二つの成分の等式。 -/
  | equal {A A' : Type v} (t : A ≃ A') (left right : X → A)
  /-- 一つの関係、または部分操作の定義域。 -/
  | member {A A' : Type v} (t : A ≃ A') (field : X → A) (region : Set A)
  /-- 添字ごとの条件を同時に課す。 -/
  | all {I : Type v} (parts : I → Test X)
  /-- 二条件の選言。 -/
  | either (left right : Test X)
  /-- 条件の否定。 -/
  | neg (part : Test X)

namespace Test

variable {X Y : Type v} (e : X ≃ Y)

/-- 輸送元での式の解釈。 -/
def holds : Test X → Set X
  | .equal _ f g => {x | f x = g x}
  | .member _ f P => {x | f x ∈ P}
  | .all c => {x | ∀ i, x ∈ (c i).holds}
  | .either a b => a.holds ∪ b.holds
  | .neg a => a.holdsᶜ

/-- 原始式を対応先の座標で記述する。 -/
def move : Test X → Test Y
  | .equal t f g => .equal t.symm (t ∘ f ∘ e.symm) (t ∘ g ∘ e.symm)
  | .member t f P => .member t.symm (t ∘ f ∘ e.symm) (t '' P)
  | .all c => .all fun i => move (c i)
  | .either a b => .either (move a) (move b)
  | .neg a => .neg (move a)

/-- 目標で組み立てた式は元の式を保存し反映する。 -/
theorem move_iff (c : Test X) (x : X) : e x ∈ (c.move e).holds ↔ x ∈ c.holds := by
  induction c with
  | equal t f g => simp [move,holds]
  | member t f P => simp [move,holds]
  | all c ih => exact forall_congr' ih
  | either a b h k => exact or_congr h k
  | neg a h => exact not_congr h

/-- 任意の条件を一つの原始関係とする場合の構成。 -/
def relation (e : X ≃ Y) (P : Set X) : Test X := .member e id P

/-- 原始関係の構文は述語の選び方を制限しない。 -/
theorem holds_relation (P : Set X) : (relation e P).holds = P := rfl

end Test
end SHIGURE.Transport.Solution.Complete
