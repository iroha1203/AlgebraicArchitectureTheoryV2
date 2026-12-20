import Formal.SHIGURE.Part6.ObservationSufficiency.FaceTest.Decide
import Formal.SHIGURE.Part6.ObservationSufficiency.LawSupport.Primitive

/-!
# 20.6 節　有限表の支持比較

## Implementation notes

粗い側の集合を入力し、その逆像を細かい側でとる。両側の可視セルを
列挙して命題16.2 の対応を制限することで、定理20.13 の各比較を直接判定する。
-/

namespace SHIGURE.LawSupport.FaceTest

open Diagnostic
universe s u v w r

variable (k : Type r) [Field k] [DecidableEq k] {K M : Cells.{u}}

variable {S : Type s} {T : Type v} {U : Type w} [Fintype T] [Fintype U] [DecidableEq U]
  (P : Primitive S T U K M) (b : Table P.left) (c : Table P.right)

/-- 20.6 節の各支持部分集合における、定理20.13 の比較 H¹(u_A) の全単射性判定。 -/
def testAt (A : Finset U) : Decidable (Function.Bijective (P.one k A)) := by
  letI : DecidablePred (· ∈ (A : Set U)) := fun t => inferInstanceAs (Decidable (t ∈ A))
  letI : DecidablePred (· ∈ P.ρ ⁻¹' (A : Set U)) :=
    fun t => inferInstanceAs (Decidable (P.ρ t ∈ A))
  exact testTables k (b.visible P.left_mono (P.ρ ⁻¹' (A : Set U))) (c.visible P.right_mono A)
    (P.cells.visibleMap P.left_mono P.right_mono P.maps (Set.mapsTo_preimage P.ρ A))
    (P.compatible.visibleMap P.left_mono P.right_mono P.maps (Set.mapsTo_preimage P.ρ A))

end SHIGURE.LawSupport.FaceTest
