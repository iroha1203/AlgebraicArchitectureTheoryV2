import Formal.SHIGURE.Part5.Diagnostics.BlockFiber
import Formal.SHIGURE.Part5.Diagnostics.BlockVertical

/-!
# 定理16.6　垂直面の微分と粗頂点別の分解

## Implementation notes

構成16.5 の `phi` は命題16.2 の退化辺の端点条件から、垂直面の三辺を
同じ粗頂点上に置く。各辺の所属先を個別に書き換えると依存型の移送が
生じるため、局所的な交代和を `splitEv` の逆で原始添字に戻して比較する。
-/

open Finsupp
open scoped Classical

universe u

noncomputable section
namespace SHIGURE.Diagnostic.Image

variable {K M : Cells.{u}} (m : CellMap K M) (hm : m.Compatible)

/-- 定理16.6 の `V` の一列を構成16.5 のファイバーに置く。
命題16.2 の整合性を使った `V_single` と定義16.1 の局所微分を照合する。 -/
private theorem splitEv_V_single (d : M.V) (f : OverFace m d) :
    splitEv m (V m (single ⟨f.val, f.property.1⟩ 1)) =
      Pi.single d ((phi m hm d).boundary2 ℚ (single f 1)) := by
  apply (splitEv m).symm.injective
  rw [LinearEquiv.symm_apply_apply, V_single m hm, Cells.boundary2_single,
    Pi.single_add, Pi.single_sub, map_add, map_sub,
    splitEv_symm_single, splitEv_symm_single, splitEv_symm_single]
  rfl

/-- 定理16.6 の垂直チェインの直和表示を支える `V` の比較補題。
命題16.2 の整合性のもとで、任意の垂直面チェインの微分の各成分は
構成16.5 の粗頂点上のセル系の面微分で得られる。 -/
theorem splitEv_V (x : Fv m) (c : M.V) :
    splitEv m (V m x) c = (phi m hm c).boundary2 ℚ (splitFv m x c) := by
  have h :
      (LinearMap.proj c).comp ((splitEv m).toLinearMap.comp (V m)) =
        ((phi m hm c).boundary2 ℚ).comp ((LinearMap.proj c).comp (splitFv m).toLinearMap) := by
    apply (llift (Chains (OverVertical m c)) ℚ ℚ (VerticalFace m)).symm.injective
    funext f
    rw [llift_symm_apply, llift_symm_apply]
    change splitEv m (V m (single f 1)) c =
      (phi m hm c).boundary2 ℚ (splitFv m (single f 1) c)
    rw [splitEv_V_single m hm (m.v (K.s (K.e01 f.val))) ⟨f.val, f.property, rfl⟩,
      splitFv_single]
    by_cases hc : c = m.v (K.s (K.e01 f.val))
    · subst c
      rw [Pi.single_eq_same, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hc, Pi.single_eq_of_ne hc, map_zero]
  exact LinearMap.congr_fun h x

end SHIGURE.Diagnostic.Image
