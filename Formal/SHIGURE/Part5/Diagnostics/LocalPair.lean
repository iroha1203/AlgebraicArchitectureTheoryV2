import Formal.SHIGURE.Part5.Diagnostics.LocalSum
import Formal.SHIGURE.Part5.Diagnostics.LocalLift
import Formal.SHIGURE.Part5.Diagnostics.LocalDual

/-!
# 定理16.6　局所ファイバーでの評価の双対性

## Implementation notes

局所の双対性を評価による同型として取り、各座標の汎関数を直和上の汎関数にまとめる。
-/

open scoped DirectSum
open CategoryTheory CategoryTheory.Limits Finsupp Module
universe u
noncomputable section
namespace SHIGURE.Diagnostic.Image
variable {K M : Cells.{u}} (m : CellMap K M) (hm : m.Compatible)

/-- 定理16.6 の粗頂点上の一次コホモロジー。 -/
abbrev CΦ (c : M.V) := ((phi m hm c).cochains ℚ).homology 1

/-- 定理16.6 の局所ファイバーの双対性。 -/
def pairingΦ (c : M.V) : CΦ m hm c ≃ₗ[ℚ] Dual ℚ (HΦ m hm c) :=
  (liftEquiv (phi m hm c)).trans
    ((equivDual _ _ ((phi m hm c).boundary1_comp_boundary2 ℚ)).trans
      (equivΦ m hm c).dualMap)

/-- 定理16.6 の局所コホモロジー類の評価は同じ閉元での値。 -/
theorem pairingΦ_class (c : M.V) (z : LinearMap.ker ((phi m hm c).d1 ℚ))
    (v : LinearMap.ker ((phi m hm c).boundary1 ℚ)) :
    pairingΦ m hm c (classOf ((phi m hm c).cochains ℚ) 1 z)
      ((equivΦ m hm c).symm (cls _ _ ((phi m hm c).boundary1_comp_boundary2 ℚ) v)) =
        llift ℚ ℚ ℚ _ z.val v.val := by
  rw [pairingΦ, LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.dualMap_apply,
    LinearEquiv.apply_symm_apply, liftEquiv_classOf]
  rfl

/-- 定理16.6 の局所ファイバーの一次コホモロジーの直和。 -/
abbrev U := ⨁ c, ↥(CΦ m hm c)

/-- 定理16.6 の局所コホモロジーの直和と局所ホモロジーの直和の双対との同型。 -/
def pairingW : U m hm ≃ₗ[ℚ] Dual ℚ (W m hm) := by
  classical
  exact (coordinates (fun c => ↥(CΦ m hm c))).trans
    ((LinearEquiv.piCongrRight (pairingΦ m hm)).trans (DFinsupp.lsum ℚ))

/-- 定理16.6 の直和上の評価を一つの粗頂点で計算する。 -/
theorem pairingW_lof [DecidableEq M.V] (r : U m hm) (c : M.V) (x : HΦ m hm c) :
    pairingW m hm r (DirectSum.lof ℚ M.V (fun d => ↥(HΦ m hm d)) c x) =
      pairingΦ m hm c (r c) x := by
  classical
  exact DFinsupp.lsum_single (S := ℚ) (fun d => pairingΦ m hm d (r d)) c x

end SHIGURE.Diagnostic.Image
