import Formal.SHIGURE.Part5.Operations.CoverDifference
import Formal.SHIGURE.Part5.Operations.CoverSign

/-!
# 構成16.12　符号反転と二つの指定類

## Implementation notes

両類の消滅条件だけでは指定類の対応を決められない。各局所状態の不一致を用いて代表元の段階で同定し、定理12.5 の任意の局所選択による計算法を使う。
-/

open CategoryTheory
universe z u
noncomputable section
namespace SHIGURE.Diagnostic.Operation
open Cech
variable {S L : Type u} (K : Cells.{z}) (R : L × S → L × S → Prop)
  (ξ : K.E → Moves R) (h : Simple K) [LinearOrder K.V]

/-- 構成16.12 の実際の不一致を逆符号で定理12.5 の指定差へ送る。
辺の向きと頂点順序の両方を保ち、全ての局所状態に適用する。 -/
theorem mismatch_difference (p : K.V → Moves R) :
    edgesEquiv K (Moves R) h (-(mismatch K R ξ p)) =
      (starLifts K ξ h).difference ((vertexEquiv K (Moves R)).symm p) := by
  rw [difference_eq_negative]
  rfl

/-- 構成16.12 の符号反転同型は実際の指定障害を定理12.5 の指定障害へ送る。
局所状態の整合性や大域切断を要求しない。 -/
theorem signEquiv_obstruction (p : K.V → Moves R) :
    signEquiv K R h (obstruction K R ξ p) = (starLifts K ξ h).specified := by
  rw [obstruction_eq_edgeClass]
  rw [signEquiv_apply, (starLifts K ξ h).compute ((vertexEquiv K (Moves R)).symm p)]
  exact congrArg (Cech.classOf _ 1) (Subtype.ext (mismatch_difference K R ξ h p))

end SHIGURE.Diagnostic.Operation
