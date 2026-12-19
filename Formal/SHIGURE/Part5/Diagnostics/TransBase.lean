import Formal.SHIGURE.Part5.Diagnostics.LocalCharacter
import Formal.SHIGURE.Part5.Diagnostics.QuotLong

/-!
# 定理16.6　適合空間の代表と連結射

## Implementation notes

垂直コチェインは垂直サイクル上での評価により局所類を表す。水平成分の選択に依存しないよう、連結射には短完全列の標準射を用いる。
-/

open scoped DirectSum
open CategoryTheory CategoryTheory.Limits Finsupp Module
universe u
noncomputable section
namespace SHIGURE.Diagnostic.Image
variable {K M : Cells.{u}} (m : CellMap K M) (hm : m.Compatible)

/-- 定理16.6 の適合空間の元を表す垂直コチェインの条件。 -/
def Represents (r : R m hm) (z : Dual ℚ (Ev m)) : Prop :=
  (∀ x, z (V m x) = 0) ∧
    ∀ v : LinearMap.ker (A m), pairingW m hm r.val (θ m hm (vClass m hm v)) = z v.val

/-- 定理16.6 の垂直コチェインと整合する水平コチェインの条件。 -/
def Balances (p : CellMap K M) (z : Dual ℚ (Ev p)) (w : Dual ℚ (Eh p)) : Prop :=
  ∀ y, w (B p y) = -z (D p y)

/-- 定理16.6 の適合空間から P の二次コホモロジーへの連結射。 -/
def τ : R m hm →ₗ[ℚ] (direct m hm).homology 2 :=
  (connect m hm).comp (relationEquiv m hm).symm.toLinearMap

/-- 定理16.6 の連結射は Q の類から計算できる。 -/
theorem τ_relation (x : (Q m hm).homology 1) :
    τ m hm (relationEquiv m hm x) = connect m hm x := by
  exact congrArg (connect m hm) ((relationEquiv m hm).symm_apply_apply x)

/-- 定理16.6 の五項列に用いる細側から適合空間への射。 -/
def toR := (relationEquiv m hm).toLinearMap.comp (restrictH m hm)

/-- 定理16.6 で適合空間に送る射は退化部分への制限で与えられる。 -/
theorem toR_apply (x : (K.cochains ℚ).homology 1) :
    toR m hm x = relationEquiv m hm (restrictH m hm x) := rfl

end SHIGURE.Diagnostic.Image
