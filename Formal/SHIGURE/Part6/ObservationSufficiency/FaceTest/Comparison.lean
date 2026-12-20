import Formal.SHIGURE.Part6.ObservationSufficiency.FaceTest.Injective
import Formal.SHIGURE.Part6.ObservationSufficiency.FaceTest.Surjective

/-!
# 20.6 節　面を含む有限セル系の一次比較判定

## Implementation notes

第 V 部の一次比較の全単射性を二つの包含に帰着する。一方には連立方程式の核、
他方には同じ連立方程式の像を用いる。実行時に一次コホモロジーの基底は要らない。
-/

namespace SHIGURE.LawSupport.FaceTest

open Diagnostic
universe u r

variable (k : Type r) [Field k] {K M : Cells.{u}} (m : CellMap K M) (hm : m.Compatible)

/-- 20.6 節。面を含む場合の一次比較の全単射性は二つの包含条件と同値。 -/
theorem comparison_iff : Function.Bijective (comparison k m hm) ↔
    Reflects k m ∧ Reaches k m :=
  and_congr (injective_iff k m hm) (surjective_iff k m hm)

variable [DecidableEq k]
  [Fintype K.V] [Fintype K.E] [Fintype K.F] [Fintype M.V] [Fintype M.E] [Fintype M.F]
  [DecidableEq K.V] [DecidableEq K.E] [DecidableEq K.F]
  [DecidableEq M.V] [DecidableEq M.E] [DecidableEq M.F]

/-- 20.6 節。有限表として与えた二つのセル系とセル対応から一次比較を判定する。 -/
def test : Decidable (Function.Bijective (comparison k m hm)) :=
  letI : Decidable (Reflects k m) :=
    decideLifts (system k m) (right k K.V M.E) (d₀ k M)
  letI : Decidable (Reaches k m) := decideLifts (d₁ k K) (target k K M) (system k m)
  decidable_of_iff _ (comparison_iff k m hm).symm

end SHIGURE.LawSupport.FaceTest
