import Formal.SHIGURE.Part5.Diagnostics.CellMapDual

/-!
# 20.6 節　有限セル系の可計算な二つの微分と比較

## Implementation notes

面のある場合は三辺の交代和も必要になる。定義16.1 と命題16.2 の双対写像は
自由加群を通して定義されているので、実行には出現ごとの座標式を用いる。
比較の退化辺では、対応が与える `none` をそのまま零に送る。
-/

namespace SHIGURE.LawSupport.FaceTest

open Diagnostic
universe u r

variable (k : Type r) [Field k]

/-- 定義16.1 の端点差を計算する。 -/
def d₀ (K : Cells.{u}) : (K.V → k) →ₗ[k] (K.E → k) where
  toFun x e := x (K.t e) - x (K.s e)
  map_add' x y := by
    funext e
    exact add_sub_add_comm _ _ _ _
  map_smul' a x := by
    funext e
    exact (smul_sub a _ _).symm

/-- 定義16.1 の三辺の交代和を計算する。 -/
def d₁ (K : Cells.{u}) : (K.E → k) →ₗ[k] (K.F → k) where
  toFun x f := x (K.e01 f) - x (K.e02 f) + x (K.e12 f)
  map_add' x y := by
    funext f
    simp only [Pi.add_apply, add_sub_add_comm]
    exact add_add_add_comm _ _ _ _
  map_smul' a x := by
    funext f
    simp only [RingHom.id_apply, Pi.smul_apply, smul_add, smul_sub]

variable {K M : Cells.{u}} (m : CellMap K M)

/-- 命題16.2 の辺の像による引き戻し。 -/
def pull : (M.E → k) →ₗ[k] (K.E → k) where
  toFun z e := ((m.e e).map z).getD 0
  map_add' x y := by
    funext e
    simp only [Pi.add_apply]
    cases m.e e <;> simp
  map_smul' a x := by
    funext e
    simp only [RingHom.id_apply, Pi.smul_apply]
    cases m.e e <;> simp

/-- 端点差は定義16.1 の双対微分に等しい。 -/
theorem d₀_eq (K : Cells.{u}) : d₀ k K = K.d0 k :=
  LinearMap.ext fun x => funext fun e => (K.d0_apply k x e).symm

/-- 三辺の交代和は定義16.1 の双対微分に等しい。 -/
theorem d₁_eq (K : Cells.{u}) : d₁ k K = K.d1 k :=
  LinearMap.ext fun z => funext fun f => (K.d1_apply k z f).symm

/-- 辺の像による計算は命題16.2 の双対の一次成分に等しい。 -/
theorem pull_eq (hm : m.Compatible) (z : M.E → k) :
    pull k m z = (m.shortMap k hm).τ₂ z :=
  funext fun e => (m.shortMap_τ₂_apply k hm z e).symm

end SHIGURE.LawSupport.FaceTest
