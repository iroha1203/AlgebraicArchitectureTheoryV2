import Formal.SHIGURE.Part5.Transport.ContextFamily
import Formal.SHIGURE.Part5.Transport.ContextSquare

/-!
# 設定14.9(4)　端点と出力の原始条件

## Implementation notes

制限や係数変更の両側の記録と端点には第8章の FamilyComparison を使う。
その単位・合成条件はそれぞれ記録と端点についての仮定である。
固定対象・端点の比較および値写像が作る正方形は別に検査する。
-/

open CategoryTheory SHIGURE.ConstrainedChanges
universe b h u v i k w u' v' i' k' w'
noncomputable section
namespace SHIGURE.Transport.Solution

variable {B : Type b} [Category.{h} B]

variable {D : System.{b,h,u,v,i,k,w} B} {D' : System.{b,h,u',v',i',k',w'} B}

/-- 記録と端点に対する原始比較。値の写像は各文脈で与える。 -/
structure Change (D : System.{b,h,u,v,i,k,w} B) (D' : System.{b,h,u',v',i',k',w'} B) where
  /-- 全比較に関する整合と単位・合成の比較。 -/
  r : FamilyComparison D.R D'.R
  /-- 意味圏から得た端点の比較。 -/
  m : FamilyComparison (modelComparisonFamily D.A) (modelComparisonFamily D'.A)
  /-- 各文脈での端点の可換性。 -/
  κ : ∀ a, r.app a ⋙ D'.ends.app a ≅ D.ends.app a ⋙ m.app a
  /-- 各文脈での固定対象の同定。 -/
  δ : ∀ a, (m.app a).obj (D.point a) ≅ D'.point a
  /-- 各文脈での値写像。 -/
  j : ∀ a, D.E.obj a → D'.E.obj a

namespace Change

variable (c : Change D D') (t : D.Tests) (s : D'.Tests)

/-- 一つの文脈での reading。 -/
def across (a : B) : Route (D.stage t a) (D'.stage s a) :=
  ⟨c.r.app a,c.m.app a,c.κ a,c.δ a,c.j a⟩

/-- 宣言または係数の変更を先に行う順序から後に行う順序への比較。 -/
def square {a b : B} (f : a ⟶ b) :
    Route.Comparison ((D.move t f).thenDo (c.across t s b))
      ((c.across t s a).thenDo (D'.move s f)) :=
  ⟨c.r.naturality f,c.m.naturality f⟩

end Change
end SHIGURE.Transport.Solution
