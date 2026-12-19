import Formal.SHIGURE.Part5.Arithmetic.IntegerDifferential
import Formal.SHIGURE.Part5.Arithmetic.IntegerCoordinates
import Formal.SHIGURE.Part4.Ariadne.RepairRealize

/-!
# 例16.30　補正後の作用と整数方程式

## Implementation notes

第11章で構成した許可補正を実際の経路に代入し、両辺を平行移動として比較する。さらに同じ整数座標で相対微分を計算し、許可された解から元の操作を復元する。
-/

open CategoryTheory
noncomputable section
namespace SHIGURE.Ariadne.IntegerAffine

/-- 例16.30 で補正 m を入れた左辺は x を x−m へ送る。 -/
theorem adjusted_left (t m : ℤ) (f : cells.F) :
    Operations.path ((choice t).adjusted (edgeEquiv t m).val) (cells.left f) =
      affine (-m) 1 := by
  rw [Selection.adjusted_path, path_left, T_left t _ m (edgeEquiv_apply t m), act_entry]
  change affine (-m) 1 * affine 0 1 = _
  rw [affine_mul, mul_zero, add_zero, one_mul]

/-- 例16.30 で補正 m を入れた右辺は x を x+m+t へ送る。 -/
theorem adjusted_right (t m : ℤ) (f : cells.F) :
    Operations.path ((choice t).adjusted (edgeEquiv t m).val) (cells.right f) =
      affine (m+t) 1 := by
  rw [Selection.adjusted_path, path_right, T_right t _ m (edgeEquiv_apply t m), act_entry]
  change affine m 1 * affine t 1 = _
  rw [affine_mul, Units.val_one, one_mul, one_mul]

/-- 例16.30 の許可範囲に制限した微分は整数座標で −2 倍。 -/
theorem d1_edgeEquiv (t m : ℤ) :
    design.d1 (choice t) Set.univ (edgeEquiv t m) = faceEquiv t (-2*m) := by
  apply Subtype.ext
  funext f
  exact (d1_entry t _ m (edgeEquiv_apply t m) f).trans (faceEquiv_apply _ _ _).symm

/-- 例16.30 の相対不一致は整数座標で −t。 -/
theorem defect_eq (t : ℤ) :
    design.P.defect (diagram t) (fixed_frame _) = faceEquiv t (-t) :=
  Subtype.ext (funext fun f => (delta t f).trans (faceEquiv_apply _ _ _).symm)

/-- 例16.30 の整数方程式。元の操作では t=1、比較の目標では t=2。 -/
theorem equation_iff (t m : ℤ) :
    (choice t).d1 cells (edgeEquiv t m).val = -(diagram t).delta ↔ -2 * m = t := by
  rw [← design.equation_iff Set.univ (diagram t) (fixed_frame _), d1_edgeEquiv, defect_eq,
    ← map_neg, neg_neg, (faceEquiv t).injective.eq_iff]

/-- 例16.30 の目標側では −1 の補正で実際の修復が得られる。 -/
def targetRepair : Repair (diagram 2) design Set.univ :=
  (⟨edgeEquiv 2 (-1), (equation_iff 2 (-1)).mpr (by decide)⟩ :
    Solution (diagram 2) design Set.univ).realize

/-- 例16.30 の目標の修復は候補辺を −1 の平行移動にする。 -/
theorem targetRepair_op : targetRepair.op (loop .e) = affine (-1) 1 := by
  change (choice 2).base (loop .e) ≫ (choice 2).act ((edgeEquiv 2 (-1)).val (loop .e)) = _
  rw [choice_base, edgeEquiv_apply]
  rfl

end SHIGURE.Ariadne.IntegerAffine
