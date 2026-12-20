import Formal.SHIGURE.Part6.ObservationSufficiency.FaceTest.Kernel
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# 20.6 節　セルに対する線形計算を有限行列で表す

## Implementation notes

構成20.8 の頂点と辺の番号付けを面と直和にも使える形にする。番号を付けた
標準基底で線形写像を評価すれば、抽象的な基底の選択を経ずに列を計算できる。
-/

namespace SHIGURE.LawSupport.FaceTest

open Smith Matrix

variable {k X Y Z W : Type*} [Field k] {n m p q : ℕ}
  (a : Fin n ≃ X) (b : Fin m ≃ Y) (c : Fin p ≃ Z) (d : Fin q ≃ W)

/-- 20.6 節の一時的な番号によるセル関数の座標。 -/
def coords (k : Type*) [Field k] (a : Fin n ≃ X) :
    (X → k) ≃ₗ[k] (Fin n → k) := LinearEquiv.funCongrLeft k k a

/-- 標準基底をセル関数に戻して像を計算し、行番号に従い並べた行列。 -/
def matrix (f : (X → k) →ₗ[k] (Y → k)) : Mat k m n :=
  Matrix.of fun i j => f ((coords k a).symm (Pi.single j 1)) (b i)

/-- 計算された各列は写像の行列表現の各列と一致する。 -/
theorem matrix_eq (f : (X → k) →ₗ[k] (Y → k)) :
    matrix a b f = LinearMap.toMatrix'
      ((coords k b).toLinearMap.comp (f.comp (coords k a).symm.toLinearMap)) := by
  ext i j
  rw [LinearMap.toMatrix'_apply]
  rfl

/-- 任意のセル関数に対して、行列の作用は番号を戻して写像を適用する操作に等しい。 -/
theorem matrix_mulVec (f : (X → k) →ₗ[k] (Y → k)) (x : Fin n → k) :
    matrix a b f *ᵥ x = coords k b (f ((coords k a).symm x)) := by
  rw [matrix_eq, LinearMap.toMatrix'_mulVec]
  rfl

/-- セル関数の三つの写像を各々行列に移しても包含条件は変わらない。 -/
theorem matrix_lifts_iff (A : (X → k) →ₗ[k] (Y → k)) (B : (X → k) →ₗ[k] (Z → k))
    (C : (W → k) →ₗ[k] (Z → k)) :
    Lifts (matrix a b A).mulVec (matrix a c B).mulVec (matrix d c C).mulVec ↔
      Lifts A B C := by
  constructor
  · intro h x hx
    have hx' : matrix a b A *ᵥ coords k a x = 0 := by
      rw [matrix_mulVec, LinearEquiv.symm_apply_apply, hx, map_zero]
    obtain ⟨w, hw⟩ := h _ hx'
    rw [matrix_mulVec, matrix_mulVec, LinearEquiv.symm_apply_apply] at hw
    exact ⟨_, (coords k c).injective hw⟩
  · intro h x hx
    rw [matrix_mulVec] at hx
    obtain ⟨w, hw⟩ := h _ ((coords k b).injective (hx.trans (map_zero _).symm))
    refine ⟨coords k d w, ?_⟩
    rw [matrix_mulVec, matrix_mulVec, LinearEquiv.symm_apply_apply, hw]

end SHIGURE.LawSupport.FaceTest
