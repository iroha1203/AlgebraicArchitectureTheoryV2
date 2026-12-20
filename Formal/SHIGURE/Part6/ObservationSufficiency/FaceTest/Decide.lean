import Formal.SHIGURE.Part6.ObservationSufficiency.FaceTest.Comparison
import Formal.SHIGURE.Part6.ObservationSufficiency.FaceTest.Matrix
import Formal.SHIGURE.Part6.ObservationSufficiency.FaceTest.Rank

/-!
# 20.6 節　比較行列による検査と連立方程式による検査

## Implementation notes

有限表から一時的に番号を付け、二つの微分の行列の掃き出しで一次の座標を作る。比較行列の
階数検査を連立方程式による二つの包含検査と照合する。どの番号付けでも安全性は
同じなので、判定後に番号を残す必要はない。
-/

namespace SHIGURE.LawSupport.FaceTest

open Diagnostic Smith
universe u r

variable (k : Type r) [Field k] [DecidableEq k] {K M : Cells.{u}}
  (b : Numbers K) (c : Numbers M) (m : CellMap K M) (hm : m.Compatible)

include hm in
/-- 20.6 節。任意の番号付けでの比較行列の階数検査と連立方程式の二条件は同値。 -/
theorem rank_iff_conditions :
    let f := fieldForm (b.comparisonMatrix c k m)
    (f.diag.rank = c.dimension k ∧ f.diag.rank = b.dimension k) ↔
      Reflects k m ∧ Reaches k m := by
  let f := fieldForm (b.comparisonMatrix c k m)
  exact (and_congr (injective_iff_rank f).symm (surjective_iff_rank f).symm).trans
    ((b.comparisonMatrix_iff c k m hm).trans (comparison_iff k m hm))

/-- 20.6 節の比較行列による検査。列と行の二つの次元もセル表から計算する。 -/
def testNumbered : Decidable (Function.Bijective (comparison k m hm)) :=
  letI := testRank (b.comparisonMatrix c k m)
  decidable_of_iff _ (b.comparisonMatrix_iff c k m hm)

/-- 二つの有限表の列挙から一時的に番号を付け、一次比較の全単射性を判定する。 -/
def testTables (a : Index K) (d : Index M) (m : CellMap K M) (hm : m.Compatible) :
    Decidable (Function.Bijective (comparison k m hm)) :=
  Trunc.recOnSubsingleton a.numbers fun i =>
    Trunc.recOnSubsingleton d.numbers fun j => testNumbered k i j m hm

end SHIGURE.LawSupport.FaceTest
