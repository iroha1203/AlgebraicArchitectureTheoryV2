import Formal.SHIGURE.Part5.Transport.MixedExample
import Formal.SHIGURE.Part5.Transport.MixedCoordinates

/-!
# 命題14.6c　座標の符号と正方形の成分

## Implementation notes

整数上では元の座標を使い、有理数上だけ符号を反転する。
係数変更の余単位により、テンソル積の中で差が消えないことを検査する。
-/

open CategoryTheory SHIGURE.TensorRealization SHIGURE.SemanticChanges.TensorTheory
open scoped TensorProduct
universe u
noncomputable section
namespace SHIGURE.Transport.Multilinear.Mixed.Example

/-- 整数から有理数に移った後にだけ符号を変えた比較。 -/
def signSquare :=
  coordinateSquare same Constant.rational
    (fun M => M.obj.carrier) (fun _ _ => LinearEquiv.refl _ _)
    (fun M => M.obj.carrier) (fun _ _ => LinearEquiv.neg _)

/-- 再選択後の正方形は指定した定数の純テンソルに負号を付ける。 -/
theorem sign_apply :
    ((signSquare.hom.app Constant.restricted).hom.onSort false)
      ((1 : ℚ) ⊗ₜ[ℤ] (1 : ℚ)) = -((1 : ℚ) ⊗ₜ[ℤ] (1 : ℚ)) :=
  coordinate_tmul same Constant.rational
    (fun M => M.obj.carrier) (fun _ _ => LinearEquiv.refl _ _)
    (fun M => M.obj.carrier) (fun _ _ => LinearEquiv.neg _)
    Constant.restricted false (1 : ℚ) (1 : ℚ)

/-- 名前の対応が恒等でも、座標を選び直すと標準の比較とは異なり得る。 -/
theorem sign_changes :
    ((signSquare.hom.app Constant.restricted).hom.onSort false)
      ((1 : ℚ) ⊗ₜ[ℤ] (1 : ℚ)) ≠ (1 : ℚ) ⊗ₜ[ℤ] (1 : ℚ) := by
  rw [sign_apply]
  intro h
  let f : ℚ ⊗[ℤ] ℚ →ₗ[ℚ] ℚ :=
    ((adjunction Constant.integers Constant.allowed Constant.rational).counit.app
      Constant.original).hom.onSort false
  have one : f ((1 : ℚ) ⊗ₜ[ℤ] (1 : ℚ)) = 1 :=
    (counit_apply Constant.integers Constant.allowed Constant.rational
      Constant.original false (1 : ℚ) (1 : ℚ)).trans (one_smul ℚ (1 : ℚ))
  have z := congrArg f h
  rw [map_neg,one] at z
  exact (by decide : -(1 : ℚ) ≠ 1) z

end SHIGURE.Transport.Multilinear.Mixed.Example
