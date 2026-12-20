import Formal.SHIGURE.Part6.ObservationSufficiency.FaceTest.Relations
import Formal.SHIGURE.Part6.ObservationSufficiency.FaceTest.Image

/-!
# 20.6 節　一次コホモロジーの座標と代表

## Implementation notes

第一の消去で閉元の自由座標へ移り、第二の消去で零次微分の像の生成行列の余核へ移る。
逆順に二つの復元操作をたどれば、各座標に対して元の辺関数の代表を計算できる。
-/

namespace SHIGURE.LawSupport.FaceTest.Numbers

open Diagnostic Smith Matrix
universe u r

variable {K : Cells.{u}} (b : Numbers K) (k : Type r) [Field k] [DecidableEq k]

/-- 20.6 節の二回の消去から求まる一次コホモロジーの基底数。 -/
def dimension := b.cycles k - (fieldForm (b.relations k)).diag.rank

/-- 閉元をその類の座標に送る式。閉じていない入力での値は検査に用いない。 -/
def coordinates : (K.E → k) →ₗ[k] (Fin (b.dimension k) → k) :=
  (residual (fieldForm (b.relations k))).comp (b.cycleCoords k)

/-- 任意の一次座標からその閉元の代表を計算する。 -/
def representative (u : Fin (b.dimension k) → k) : K.E → k :=
  b.cycle k (liftResidual (fieldForm (b.relations k)) u)

/-- 復元した代表は面に関する方程式を満たす。 -/
theorem representative_closed (u : Fin (b.dimension k) → k) :
    d₁ k K (b.representative k u) = 0 :=
  b.cycle_closed k _

/-- 代表の一次座標は元の入力に等しい。 -/
theorem coordinates_representative (u : Fin (b.dimension k) → k) :
    b.coordinates k (b.representative k u) = u := by
  let f := fieldForm (b.relations k)
  change residual f (b.cycleCoords k (b.cycle k (liftResidual f u))) = u
  rw [cycleCoords_cycle]
  exact residual_lift f u

/-- 閉元に対して、全一次座標が消えることは完全元になることと同値。 -/
theorem coordinates_zero (x : K.E → k) (hx : d₁ k K x = 0) :
    b.coordinates k x = 0 ↔ ∃ z, d₀ k K z = x := by
  exact (residual_zero (fieldForm (b.relations k)) (b.cycleCoords k x)).trans
    (b.relations_iff k x hx)

end SHIGURE.LawSupport.FaceTest.Numbers
