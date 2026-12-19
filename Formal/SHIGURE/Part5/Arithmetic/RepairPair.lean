import Formal.SHIGURE.Part5.Arithmetic.RepairSign

/-!
# 補題C.4　標準内積の二つのグラム行列の固有空間

## Implementation notes

本文の整数基底で実係数に拡張した微分を任意の有限実行列 A として扱う。
特性多項式の比較だけでは個々の固有ベクトルの対応を取り出せないので、
`mulVecLin` の固有空間の間に本文の写像を直接構成する。
正の固有値という本文の条件は逆写像での除算に使うため、非零性だけで十分である。
-/

open Matrix Module.End
namespace SHIGURE.IntegerRegulator

variable {I J : Type*} [Fintype I] [Fintype J] (A : Matrix J I ℝ) {μ : ℝ}

/-- 補題C.4 の固有空間の対応を両方向に使うための補題。
有限実行列の組 (A, B) に本文では (A, Aᵀ) と (Aᵀ, A) を代入する。 -/
private theorem mulVec_mem_eigenspace_mul (B : Matrix I J ℝ) {x : I → ℝ}
    (hx : x ∈ eigenspace (B * A).mulVecLin μ) :
    A *ᵥ x ∈ eigenspace (A * B).mulVecLin μ := by
  rw [mem_eigenspace_iff, mulVecLin_apply] at hx ⊢
  rw [mulVec_mulVec, Matrix.mul_assoc, ← mulVec_mulVec, hx, mulVec_smul]

/-- 補題C.4 の非零固有値に対する線形同型。有限実行列 A の標準内積による
転置を用い、本文の正の固有値から従う非零性で両合成のスカラー因子を消去する。 -/
noncomputable def gramEigenspaceEquiv (hμ : μ ≠ 0) :
    eigenspace (Aᵀ * A).mulVecLin μ ≃ₗ[ℝ] eigenspace (A * Aᵀ).mulVecLin μ where
  toFun x := ⟨A *ᵥ x.val, mulVec_mem_eigenspace_mul A Aᵀ x.property⟩
  invFun y := ⟨μ⁻¹ • (Aᵀ *ᵥ y.val),
    Submodule.smul_mem _ _ (mulVec_mem_eigenspace_mul Aᵀ A y.property)⟩
  map_add' x y := Subtype.ext (mulVec_add A x.val y.val)
  map_smul' c x := Subtype.ext (mulVec_smul A c x.val)
  left_inv x := by
    apply Subtype.ext
    change μ⁻¹ • (Aᵀ *ᵥ A *ᵥ x.val) = x.val
    rw [mulVec_mulVec, ← mulVecLin_apply, mem_eigenspace_iff.mp x.property, inv_smul_smul₀ hμ]
  right_inv y := by
    apply Subtype.ext
    change A *ᵥ (μ⁻¹ • (Aᵀ *ᵥ y.val)) = y.val
    rw [mulVec_smul, mulVec_mulVec, ← mulVecLin_apply, mem_eigenspace_iff.mp y.property,
      inv_smul_smul₀ hμ]

/-- 補題C.4 の `gramEigenspaceEquiv` の順写像。非零固有値に対し
本文の有限実行列 A をそのまま作用させる。 -/
theorem gramEigenspaceEquiv_apply (hμ : μ ≠ 0) (x : eigenspace (Aᵀ * A).mulVecLin μ) :
    (gramEigenspaceEquiv A hμ x).val = A *ᵥ x.val := rfl

/-- 補題C.4 の `gramEigenspaceEquiv` の逆写像。本文の標準内積に関する
転置 Aᵀ の作用を非零固有値で割る。 -/
theorem gramEigenspaceEquiv_symm_apply (hμ : μ ≠ 0) (y : eigenspace (A * Aᵀ).mulVecLin μ) :
    ((gramEigenspaceEquiv A hμ).symm y).val = μ⁻¹ • (Aᵀ *ᵥ y.val) := rfl

end SHIGURE.IntegerRegulator
