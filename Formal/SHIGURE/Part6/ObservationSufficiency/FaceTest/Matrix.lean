import Formal.SHIGURE.Part6.ObservationSufficiency.FaceTest.Quotient
import Formal.SHIGURE.Part6.ObservationSufficiency.FaceTest.Representatives

/-!
# 20.6 節　一次コホモロジーの比較行列

## Implementation notes

構成20.8 の比較行列と同じく、粗側の各基底元の代表を辺の対応で引き戻して
細側の座標を取る。面のある場合は両側で面の方程式を解いてから零次微分の像を割る。
計算した各列を命題16.2 の一次比較による像と照合する。
-/

namespace SHIGURE.LawSupport.FaceTest.Numbers

open Diagnostic HomologicalComplex Smith Matrix
universe u r

variable {K M : Cells.{u}} (b : Numbers K) (c : Numbers M)
  (k : Type r) [Field k] [DecidableEq k] (m : CellMap K M)

/-- 20.6 節の面を含む場合の比較行列。粗側の標準基底の代表から各列を計算する。 -/
def comparisonMatrix : Mat k (b.dimension k) (c.dimension k) :=
  Matrix.of fun i j =>
    b.coordinates k (pull k m (c.representative k (Pi.single j 1))) i

/-- 一次比較の像の座標を、閉元の引き戻しから計算できる。 -/
theorem comparison_apply (hm : m.Compatible) (x : Fin (c.dimension k) → k) :
    b.basisEquiv k (comparison k m hm ((c.basisEquiv k).symm x)) =
      b.coordinates k (pull k m (c.representative k x)) := by
  rw [basisEquiv_symm]
  rw [comparison_class, basisEquiv_classOf, image_val]
  rfl

/-- 20.6 節。計算した行列は第 V 部の比較を一次の二つの基底に関して表す。 -/
theorem comparisonMatrix_eq (hm : m.Compatible) :
    b.comparisonMatrix c k m = LinearMap.toMatrix'
      ((b.basisEquiv k).toLinearMap.comp
        ((comparison k m hm).comp (c.basisEquiv k).symm.toLinearMap)) := by
  ext i j
  rw [LinearMap.toMatrix'_apply]
  exact congrFun (b.comparison_apply c k m hm (Pi.single j 1)).symm i

/-- 一次の類を座標に移すと、比較の作用は計算した行列の作用となる。 -/
theorem comparisonMatrix_mulVec (hm : m.Compatible) :
    (b.comparisonMatrix c k m).mulVec =
      b.basisEquiv k ∘ (comparison k m hm ∘ (c.basisEquiv k).symm) := by
  funext x
  rw [b.comparisonMatrix_eq c k m hm, LinearMap.toMatrix'_mulVec]
  rfl

/-- 20.6 節。比較行列の全単射性は一次比較の全単射性と同値。 -/
theorem comparisonMatrix_iff (hm : m.Compatible) :
    Function.Bijective (b.comparisonMatrix c k m).mulVec ↔
      Function.Bijective (comparison k m hm) := by
  rw [b.comparisonMatrix_mulVec c k m hm, (b.basisEquiv k).bijective.of_comp_iff',
    (c.basisEquiv k).symm.bijective.of_comp_iff]

end SHIGURE.LawSupport.FaceTest.Numbers
