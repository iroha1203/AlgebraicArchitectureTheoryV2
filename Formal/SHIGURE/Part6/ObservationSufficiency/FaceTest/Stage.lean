import Formal.SHIGURE.Part6.ObservationSufficiency.FaceTest.Projection
import Formal.SHIGURE.Part6.ObservationSufficiency.FaceTest.Finite

/-!
# 20.6 節　面のある比較の連立方程式

## Implementation notes

細側の零次補正 `a` と粗側の一次代表 `x` から、`P (a,x) = (d⁰a + u¹x, d¹x)`
を作る。`P` の核で粗側の零次微分の像を調べると単射性が分かり、`P` の像で
細側の閉元の持ち上げを調べると全射性が分かる。いずれも一次の商空間を
列挙する必要がない。
-/

namespace SHIGURE.LawSupport.FaceTest

open Diagnostic
universe u r

variable (k : Type r) [Field k] {K M : Cells.{u}} (m : CellMap K M)

/-- 20.6 節の比較と二つの微分を縦横に並べた写像。 -/
def system : (K.V ⊕ M.E → k) →ₗ[k] (K.E ⊕ M.F → k) :=
  pair ((d₀ k K).comp (left k K.V M.E) + (pull k m).comp (right k K.V M.E))
    ((d₁ k M).comp (right k K.V M.E))

/-- 20.6 節の比較に使う右辺 `(z, 0)`。 -/
def target (K M : Cells.{u}) : (K.E → k) →ₗ[k] (K.E ⊕ M.F → k) :=
  pair LinearMap.id 0

/-- 連立方程式が表す二条件は細側での類の一致と粗側の閉性。 -/
theorem system_eq (t : K.V ⊕ M.E → k) (z : K.E → k) :
    system k m t = target k K M z ↔
      d₀ k K (left k K.V M.E t) + pull k m (right k K.V M.E t) = z ∧
        d₁ k M (right k K.V M.E t) = 0 :=
  pair_eq_iff _ _ _ _ _

/-- 連立方程式の核は粗側の閉元と、その引き戻しを消す細側の補正からなる。 -/
theorem system_zero (t : K.V ⊕ M.E → k) :
    system k m t = 0 ↔
      d₀ k K (left k K.V M.E t) + pull k m (right k K.V M.E t) = 0 ∧
        d₁ k M (right k K.V M.E t) = 0 := by
  simpa only [map_zero] using system_eq k m t 0

/-- 単射性の検査。核の右成分がすべて粗側の完全元になる。 -/
def Reflects : Prop :=
  Lifts (system k m) (right k K.V M.E) (d₀ k M)

/-- 全射性の検査。細側の閉元がすべて比較と細側の補正で実現する。 -/
def Reaches : Prop :=
  Lifts (d₁ k K) (target k K M) (system k m)

end SHIGURE.LawSupport.FaceTest
