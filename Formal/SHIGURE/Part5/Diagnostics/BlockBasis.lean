import Formal.SHIGURE.Part5.Diagnostics.ImagePartition
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Finsupp.SumProd

/-!
# 定理16.6　出現の分割と自由加群

## Implementation notes

直和添字を持つ有限台関数を二つに分ける。同じセルに見える別の出現も保存し、座標の復元を各生成元で計算する。
-/

open Finsupp
universe u
noncomputable section
namespace SHIGURE.Diagnostic.Image
variable {K M : Cells.{u}} (m : CellMap K M) (hm : m.Compatible)

/-- 定理16.6 の各ブロックに用いる自由有理チェイン。 -/
abbrev Chains (X : Type*) := X →₀ ℚ

/-- 定理16.6 の二分割した行を元の順に復元する線形同型。 -/
def joinEdge : (Chains (VerticalEdge m) × Chains (HorizontalEdge m)) ≃ₗ[ℚ] Chains K.E :=
  (sumFinsuppLEquivProdFinsupp (M := ℚ) ℚ).symm.trans (Finsupp.domLCongr (edgePartition m))

/-- 定理16.6 の三分割した列を元の順に復元する線形同型。 -/
def joinFace : (Chains (VerticalFace m) × Chains (MixedFace m) × Chains (HorizontalFace m))
    ≃ₗ[ℚ] Chains K.F :=
  ((LinearEquiv.refl ℚ _).prodCongr (sumFinsuppLEquivProdFinsupp (M := ℚ) ℚ).symm).trans
    ((sumFinsuppLEquivProdFinsupp (M := ℚ) ℚ).symm.trans (Finsupp.domLCongr (facePartition m)))

/-- 定理16.6 の二分割の左側の生成元。 -/
theorem join_inl {X Y : Type*} (x : X) :
    (sumFinsuppLEquivProdFinsupp (M := ℚ) ℚ).symm (single x 1, (0 : Chains Y)) =
      single (Sum.inl x) 1 := by
  classical
  ext (a|b)
  · simp [single_apply]
  · simp

/-- 定理16.6 の二分割の右側の生成元。 -/
theorem join_inr {X Y : Type*} (y : Y) :
    (sumFinsuppLEquivProdFinsupp (M := ℚ) ℚ).symm ((0 : Chains X), single y 1) =
      single (Sum.inr y) 1 := by
  classical
  ext (a|b)
  · simp
  · simp [single_apply]

/-- 定理16.6 の垂直辺を戻す。 -/
theorem joinEdge_v (a : VerticalEdge m) : joinEdge m (single a 1,0) = single a.val 1 := by
  rw [joinEdge, LinearEquiv.trans_apply, join_inl]
  simp

/-- 定理16.6 の水平辺を戻す。 -/
theorem joinEdge_h (a : HorizontalEdge m) : joinEdge m (0,single a 1) = single a.val 1 := by
  rw [joinEdge, LinearEquiv.trans_apply, join_inr]
  simp

/-- 定理16.6 の垂直面を戻す。 -/
theorem joinFace_v (f : VerticalFace m) :
    joinFace m (single f 1,0,0) = single f.val 1 := by
  simp only [joinFace, LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply,
    LinearEquiv.refl_apply]
  change Finsupp.domLCongr (R := ℚ) (facePartition m)
    ((sumFinsuppLEquivProdFinsupp ℚ).symm
      (single f 1, (sumFinsuppLEquivProdFinsupp ℚ).symm 0)) = _
  rw [map_zero, join_inl]
  simp

/-- 定理16.6 の混在面を戻す。 -/
theorem joinFace_m (f : MixedFace m) :
    joinFace m (0,single f 1,0) = single f.val 1 := by
  simp only [joinFace, LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply,
    LinearEquiv.refl_apply]
  rw [join_inl, join_inr]
  simp

/-- 定理16.6 の水平面を戻す。 -/
theorem joinFace_h (f : HorizontalFace m) :
    joinFace m (0,0,single f 1) = single f.val 1 := by
  simp only [joinFace, LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply,
    LinearEquiv.refl_apply]
  rw [join_inr, join_inr]
  simp

end SHIGURE.Diagnostic.Image
