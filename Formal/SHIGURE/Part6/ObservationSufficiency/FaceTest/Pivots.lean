import Formal.SHIGURE.Part6.ObservationSufficiency.FaceTest.Decide
import Formal.SHIGURE.Part6.IntegerSmithNormalForm.LatticeBasis
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# 20.6 節　計算で得たピボット数と比較行列の階数

## Implementation notes

有限手順は補題19.6 の消去結果からピボット数を読む。行列の像の基底を与える
列の個数を使い、この数が mathlib の `Matrix.rank` に一致することを示す。
全単射性の判定に使う二つの次元は両端の一次コホモロジーの座標数である。
-/

namespace SHIGURE.LawSupport.FaceTest

open Diagnostic Smith Module
universe u r

variable {k : Type r} [Field k] [DecidableEq k] {m n : ℕ}

/-- 補題19.6 が返すピボット数は元の行列の階数に一致する。 -/
theorem rank_eq_pivots (A : Mat k m n) :
    A.rank = (fieldForm A).diag.rank := by
  obtain ⟨b, _⟩ := (fieldForm A).image_basis
  rw [Matrix.rank, finrank_eq_card_basis b, Fintype.card_fin]

/-- 20.6 節。比較行列の階数が両端の次元に一致することと、
元の連立系の二条件が成立することは同値。 -/
theorem comparison_rank_iff (k : Type r) [Field k] [DecidableEq k] {K M : Cells.{u}}
    (b : Numbers K) (c : Numbers M) (m : CellMap K M) (hm : m.Compatible) :
    ((b.comparisonMatrix c k m).rank = c.dimension k ∧
      (b.comparisonMatrix c k m).rank = b.dimension k) ↔ Reflects k m ∧ Reaches k m := by
  rw [rank_eq_pivots]
  exact rank_iff_conditions k b c m hm

end SHIGURE.LawSupport.FaceTest
