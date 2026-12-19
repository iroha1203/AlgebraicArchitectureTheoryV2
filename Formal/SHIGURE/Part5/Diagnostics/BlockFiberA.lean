import Formal.SHIGURE.Part5.Diagnostics.BlockFiber

/-!
# 定理16.6　垂直辺の微分と粗頂点別の分解

## Implementation notes

構成16.5 の `phi` は辺の始点の像で所属先を決める。終点の基底ベクトルも
同じ粗頂点に置いてから端点差を取ると、依存型の添字を成分ごとに移す必要がない。
自由チェインの基底上で微分を比較し、線形性で任意のチェインへ延長する。
-/

open Finsupp
open scoped Classical

universe u

noncomputable section
namespace SHIGURE.Diagnostic.Image

variable {K M : Cells.{u}} (m : CellMap K M) (hm : m.Compatible)

/-- 構成16.5 の頂点の所属条件を使い、`splitVertex` の基底公式を指定の粗頂点で書く。 -/
private theorem splitVertex_single_of_eq (v : K.V) {c : M.V} (h : m.v v = c) :
    splitVertex m (single v 1) = Pi.single c (single ⟨v, h⟩ 1) := by
  subst c
  exact splitVertex_single m v 1

/-- 定理16.6 の垂直チェインの直和表示を支える `A` の比較補題。
命題16.2 の整合性により退化辺の両端は同じ粗頂点に写るため、
構成16.5 の各 `phi` 上で定義16.1 の端点差を計算できる。 -/
theorem splitVertex_A (x : Ev m) (c : M.V) :
    splitVertex m (A m x) c = (phi m hm c).boundary1 ℚ (splitEv m x c) := by
  have h :
      (LinearMap.proj c).comp ((splitVertex m).toLinearMap.comp (A m)) =
        ((phi m hm c).boundary1 ℚ).comp ((LinearMap.proj c).comp (splitEv m).toLinearMap) := by
    apply (llift (Chains (OverVertex m c)) ℚ ℚ (VerticalEdge m)).symm.injective
    funext a
    rw [llift_symm_apply, llift_symm_apply]
    change splitVertex m (A m (single a 1)) c =
      (phi m hm c).boundary1 ℚ (splitEv m (single a 1) c)
    rw [A_single, map_sub, Pi.sub_apply,
      splitVertex_single_of_eq m _ (hm.collapse _ a.property).symm,
      splitVertex_single, splitEv_single]
    by_cases hc : c = m.v (K.s a.val)
    · subst c
      rw [Pi.single_eq_same, Pi.single_eq_same, Pi.single_eq_same, Cells.boundary1_single]
      rfl
    · rw [Pi.single_eq_of_ne hc, Pi.single_eq_of_ne hc, Pi.single_eq_of_ne hc,
        sub_zero, map_zero]
  exact LinearMap.congr_fun h x

end SHIGURE.Diagnostic.Image
