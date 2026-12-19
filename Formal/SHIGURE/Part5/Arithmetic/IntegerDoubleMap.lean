import Formal.SHIGURE.Part5.Arithmetic.IntegerComparison
import Formal.SHIGURE.Part5.Arithmetic.IntegerCoordinates

/-!
# 例16.30　原始操作から生成される比較の整数表示

## Implementation notes

構成11.20 の核写像を実際の平行移動への作用から計算し、同じ写像を
辺と面の終点で評価する。整数行列だけを指定すると固定操作を運ぶ関手との
対応が失われるため、`comparison` の各成分について整数座標での等式を示す。
-/

noncomputable section
namespace SHIGURE.Ariadne.IntegerAffine

open TowerMap

/-- 例16.30 の任意の固定平行移動量 `t` と整数座標 `m` に対する核写像。
構成11.20 の作用との可換性と `send_affine` から求める。 -/
theorem phi_entry (t m : ℤ) (x : Quiver.SingleObj Name) :
    phi triple (choice t) (choice (2 * t)) x (entry t x m) = entry (2 * t) x (2 * m) := by
  apply (choice (2 * t)).act_injective
  rw [← send_act, act_entry, act_entry, send_affine]

/-- 例16.30 の一次の比較。固定平行移動量 `t` と辺補正量 `m` は任意で、
固定辺の成分は `mem_C1_iff` により消える。 -/
theorem comparison_one (t m : ℤ) :
    (comparison t).f 1 (ULift.up (edgeEquiv t m)) =
      ULift.up (edgeEquiv (2 * t) (2 * m)) := by
  change ULift.up (scoped1 design Set.univ triple (choice t) (choice (2 * t))
    (edgeEquiv t m)) = _
  apply congrArg ULift.up
  apply Subtype.ext
  funext d
  change phi triple (choice t) (choice (2 * t)) d.2.1 ((edgeEquiv t m).val d) =
    (edgeEquiv (2 * t) (2 * m)).val d
  obtain ⟨ha, hr⟩ := (mem_C1_iff t _).mp (edgeEquiv t m).property
  obtain ⟨ha', hr'⟩ := (mem_C1_iff (2 * t) _).mp (edgeEquiv (2 * t) (2 * m)).property
  rcases edges d with rfl | rfl | rfl
  · rw [ha, ha', map_zero]
  · rw [hr, hr', map_zero]
  · rw [edgeEquiv_apply, edgeEquiv_apply]
    exact phi_entry t m vertex

/-- 例16.30 の二次の比較。任意の固定平行移動量 `t` と面の整数座標 `m` に
一次と同じ核写像 `phi_entry` を適用する。 -/
theorem comparison_two (t m : ℤ) :
    (comparison t).f 2 (ULift.up (faceEquiv t m)) =
      ULift.up (faceEquiv (2 * t) (2 * m)) := by
  change ULift.up (fixed2 triple (choice t) (choice (2 * t)) design.P (faceEquiv t m)) = _
  apply congrArg ULift.up
  apply Subtype.ext
  funext f
  change phi triple (choice t) (choice (2 * t)) (cells.tgt f) ((faceEquiv t m).val f) =
    (faceEquiv (2 * t) (2 * m)).val f
  rw [faceEquiv_apply, faceEquiv_apply, phi_entry]

end SHIGURE.Ariadne.IntegerAffine
