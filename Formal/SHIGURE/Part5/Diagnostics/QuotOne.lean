import Formal.SHIGURE.Part5.Diagnostics.QuotMap
import Formal.SHIGURE.Part5.Diagnostics.BlockMixed

/-!
# 定理16.6　一次の制限の核

## Implementation notes

定理16.6 の第1段で使う `L₁` の座標は垂直鎖と `B` の像である。
混在面の列には線形関係があり得るので、像の基底を選ぶ代わりに
混在面上の自由加群へ引き戻して各列で評価する。
これにより構成16.5 のグラフのループや平行辺も同じ式で扱える。
-/

open Finsupp
universe u
noncomputable section
namespace SHIGURE.Diagnostic.Image
variable {K M : Cells.{u}} (m : CellMap K M) (hm : m.Compatible)

/-- 定理16.6 の `ρ₁` の垂直成分。構成16.5 の退化辺を原始添字に戻して評価する。 -/
theorem ρ₁_vertical (z : K.E → ℚ) (a : VerticalEdge m) :
    ρ₁ m z (single a 1, 0) = z a.val := by
  rw [restrictDual_apply, i₁_apply]
  change llift ℚ ℚ ℚ K.E z (joinEdge m (single a 1, 0)) = _
  rw [joinEdge_v]
  exact congrFun ((llift ℚ ℚ ℚ K.E).symm_apply_apply z) a.val

/-- 定理16.6 の `ρ₁` の水平成分。命題16.2 の整合性から得た `B_single` を使い、
構成16.5 の混在面に沿って終点の値から始点の値を引く。 -/
theorem ρ₁_mixed (z : K.E → ℚ) {e : M.E} (f : OverMixed m e) :
    ρ₁ m z (0, (B m).rangeRestrict (single (asMixed m f) 1)) =
      z (other m hm f).val - z (K.e02 f.val) := by
  rw [restrictDual_apply, i₁_apply]
  change llift ℚ ℚ ℚ K.E z (joinEdge m (0, B m (single (asMixed m f) 1))) = _
  rw [B_single m hm]
  have h (b c : Eh m) : ((0 : Ev m), b - c) = (0, b) - (0, c) := by simp
  rw [h, map_sub, joinEdge_h, joinEdge_h, map_sub]
  exact congrArg₂ (· - ·) (congrFun ((llift ℚ ℚ ℚ K.E).symm_apply_apply z) _)
    (congrFun ((llift ℚ ℚ ℚ K.E).symm_apply_apply z) _)

/-- 定理16.6 の `L₁` の双対の零判定。垂直辺と混在面の列が各成分を生成する。 -/
private theorem dual_L₁_zero (φ : L₁ m →ₗ[ℚ] ℚ)
    (hv : ∀ a, φ (single a 1, 0) = 0)
    (hb : ∀ f, φ (0, (B m).rangeRestrict (single f 1)) = 0) : φ = 0 := by
  have v : φ.comp (LinearMap.inl ℚ _ _) = 0 := by
    apply (llift ℚ ℚ ℚ (VerticalEdge m)).symm.injective
    exact funext hv
  have b : φ.comp ((LinearMap.inr ℚ _ _).comp (B m).rangeRestrict) = 0 := by
    apply (llift ℚ ℚ ℚ (MixedFace m)).symm.injective
    exact funext hb
  apply LinearMap.ext
  rintro ⟨x, _, y, rfl⟩
  change φ (x, (B m).rangeRestrict y) = 0
  have vx : φ (x, 0) = 0 := LinearMap.congr_fun v x
  have by' : φ (0, (B m).rangeRestrict y) = 0 := LinearMap.congr_fun b y
  rw [show (x, (B m).rangeRestrict y) = (x, 0) + (0, (B m).rangeRestrict y) by simp,
    map_add, vx, by', add_zero]

/-- 定理16.6 第1段の一次の核。§16.3 の有理係数と命題16.2 の適合する比較の下で、
垂直辺での零性と構成16.5 の各 Γ の辺に沿う値の一致が必要十分である。 -/
theorem one_ker (z : K.E → ℚ) : ρ₁ m z = 0 ↔
    (∀ a : VerticalEdge m, z a.val = 0) ∧
    (∀ e (f : OverMixed m e), z (other m hm f).val = z (K.e02 f.val)) := by
  constructor
  · intro h
    constructor
    · intro a
      rw [← ρ₁_vertical m z a, h, LinearMap.zero_apply]
    · intro e f
      rw [← sub_eq_zero, ← ρ₁_mixed m hm z f, h, LinearMap.zero_apply]
  · rintro ⟨hv, hb⟩
    apply dual_L₁_zero m
    · exact fun a => (ρ₁_vertical m z a).trans (hv a)
    · intro x
      obtain ⟨e, f, rfl⟩ := exists_overMixed m x
      rw [ρ₁_mixed m hm, hb e f, sub_self]

end SHIGURE.Diagnostic.Image
