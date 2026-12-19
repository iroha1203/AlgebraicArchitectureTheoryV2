import Formal.SHIGURE.Part5.Arithmetic.AffineDegree
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Isomorphisms
import Formal.SHIGURE.Part5.Diagnostics.CellHomology

/-!
# 例16.30　整数アフィン群の面のねじれ類

## Implementation notes

定義16.1 の類写像と面の整数座標を法 2 で読む写像に第一同型定理を適用する。
例C.8 の二項複体へ移すと原始比較と指定された右辺を別途運ぶ必要が生じるため、
構成16.28 の許可複体で直接二つの核を比較する。
固定操作 r の平行移動量 t を変数とし、例16.30 の比較元と比較先で同じ表示を使う。
閉元には加法群と部分加群からそれぞれ整数作用が入る。類写像 `classOf` の定義と
整数作用を揃えるため、このファイル内で部分加群の作用を優先する。
-/

noncomputable section
namespace SHIGURE.Ariadne.IntegerAffine
open SHIGURE.Ariadne.Integral SHIGURE.Diagnostic

variable (t : ℤ)

attribute [local instance high] Submodule.module

/-- 例16.30 の微分像の判定。候補辺と面の整数座標を使い、微分を `d_oneCoord` で計算する。 -/
theorem mem_range_d_iff (y : (integral t).X 2) :
    y ∈ LinearMap.range ((integral t).d 1 2).hom ↔ (2 : ℤ) ∣ (twoCoord t).symm y := by
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨k, rfl⟩ := (oneCoord t).surjective x
    rw [d_oneCoord, AddEquiv.symm_apply_apply]
    exact ⟨-k, by rw [neg_mul, mul_neg]⟩
  · rintro ⟨k, hk⟩
    refine ⟨oneCoord t (-k), ?_⟩
    rw [d_oneCoord, neg_mul_neg, ← hk, AddEquiv.apply_symm_apply]

/-- 例16.30 の閉元の面座標を法 2 で読む。法は `d_oneCoord` の倍率の絶対値。 -/
def faceResidue : LinearMap.ker ((integral t).d 2 3).hom →ₗ[ℤ] ZMod 2 :=
  (Int.castAddHom (ZMod 2)).toIntLinearMap.comp
    ((twoCoord t).symm.toIntLinearEquiv.toLinearMap.comp
      (LinearMap.ker ((integral t).d 2 3).hom).subtype)

/-- 例16.30 の 3 セルの不在から任意の整数代表が閉元を与える。 -/
theorem faceResidue_surjective : Function.Surjective (faceResidue t) := by
  intro x
  obtain ⟨n, rfl⟩ := ZMod.intCast_surjective x
  haveI := three_trivial t
  refine ⟨⟨twoCoord t n, LinearMap.mem_ker.mpr (Subsingleton.elim _ _)⟩, ?_⟩
  change ((twoCoord t).symm (twoCoord t n) : ZMod 2) = _
  rw [AddEquiv.symm_apply_apply]

/-- 例16.30 の類写像の核は `mem_range_d_iff` により面座標の剰余の核と一致する。 -/
theorem ker_classOf_eq_ker_faceResidue :
    LinearMap.ker (classOf (integral t) 2) = LinearMap.ker (faceResidue t) := by
  ext z
  rw [LinearMap.mem_ker, classOf_eq_zero_iff, LinearMap.mem_ker]
  change z.val ∈ LinearMap.range ((integral t).d 1 2).hom ↔ ((twoCoord t).symm z.val : ZMod 2) = 0
  rw [mem_range_d_iff, ZMod.intCast_zmod_eq_zero_iff_dvd]
  rfl

/-- 例16.30 の整数 H²。閉元からの両全射の核の一致を使い、t に条件を課さず構成する。 -/
def faceClassEquiv : (integral t).homology 2 ≃ₗ[ℤ] ZMod 2 :=
  ((classOf (integral t) 2).quotKerEquivOfSurjective (classOf_surjective _ _)).symm.trans
    ((Submodule.quotEquivOfEq _ _ (ker_classOf_eq_ker_faceResidue t)).trans
      ((faceResidue t).quotKerEquivOfSurjective (faceResidue_surjective t)))

/-- 例16.30 の `faceClassEquiv` の評価。定義16.1 の任意の閉元の代表から計算できる。 -/
theorem faceClassEquiv_classOf (z : LinearMap.ker ((integral t).d 2 3).hom) :
    faceClassEquiv t (classOf (integral t) 2 z) = ((twoCoord t).symm z.val : ZMod 2) := by
  rw [faceClassEquiv, LinearEquiv.trans_apply, LinearMap.quotKerEquivOfSurjective_symm_apply]
  rfl

/-- 例16.30 の指定類の評価。`exampleTarget_val` で固定操作から得た −δ を読む。 -/
theorem faceClassEquiv_exampleTarget :
    faceClassEquiv t (classOf (integral t) 2 (exampleTarget t)) = (t : ZMod 2) := by
  rw [faceClassEquiv_classOf, exampleTarget_val, AddEquiv.symm_apply_apply]

/-- 例16.30 の比較元で指定された [−δ] は [1] に対応するので非零。 -/
theorem exampleTarget_class_ne_zero : classOf (integral 1) 2 (exampleTarget 1) ≠ 0 := by
  intro h
  have he := faceClassEquiv_exampleTarget 1
  rw [h, map_zero, Int.cast_one] at he
  exact zero_ne_one he

end SHIGURE.Ariadne.IntegerAffine
