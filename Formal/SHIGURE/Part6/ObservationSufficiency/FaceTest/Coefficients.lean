import Formal.SHIGURE.Part6.ObservationSufficiency.FaceTest.Numbering

/-!
# 20.6 節　核の基底と係数の計算

## Implementation notes

補題19.6 の列変換で得られる核の基底に、逆変換の末尾を読む係数計算を組み合わせる。
係数を読む式は全空間で線形だが、核の基底からの元の復元は核上でだけ主張する。
-/

namespace SHIGURE.LawSupport.FaceTest

open Smith Matrix

variable {k : Type*} [Field k] [DecidableEq k] {m n : ℕ} {A : Mat k m n}
  (f : Form (fieldStrategy k).toArithmetic A)

/-- 核の基底での係数を、逆列変換後の非ピボット成分から得る。 -/
def coefficients : (Fin n → k) →ₗ[k] (Fin (n - f.diag.rank) → k) where
  toFun x := suffix f.diag.cols (f.change.right.inv *ᵥ x)
  map_add' x y := by rw [Matrix.mulVec_add]; rfl
  map_smul' a x := by rw [Matrix.mulVec_smul]; rfl

/-- 補題19.6 の核の基底で線形結合した元から、元の係数を復元できる。 -/
theorem coefficients_kernelMatrix (x : Fin (n - f.diag.rank) → k) :
    coefficients f (f.kernelMatrix *ᵥ x) = x := by
  change suffix _ (f.change.right.inv *ᵥ (f.kernelMatrix *ᵥ x)) = x
  rw [f.kernelMatrix_mulVec, Matrix.mulVec_mulVec, f.change.right.inv_val,
    Matrix.one_mulVec, suffix_assemble]

/-- 核上では係数から元を復元できる。 -/
theorem kernelMatrix_coefficients (x : Fin n → k) (h : A *ᵥ x = 0) :
    f.kernelMatrix *ᵥ coefficients f x = x := by
  obtain ⟨t, rfl⟩ := (f.kernelMatrix_iff _).mp h
  rw [coefficients_kernelMatrix]

end SHIGURE.LawSupport.FaceTest
