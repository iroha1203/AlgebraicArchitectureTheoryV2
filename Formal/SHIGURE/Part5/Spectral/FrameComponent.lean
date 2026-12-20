import Formal.SHIGURE.Part5.Spectral.FrameChange
import Mathlib.LinearAlgebra.Matrix.Swap

/-!
# 付録D.5 末尾　行列の成分と指定したベクトルによる読み出し

## Implementation notes

本文の第1成分を `Fin 2` の添字 0 で表す。共変ベクトルを線形汎関数として扱うと、
式 (6.4) の右作用に伴う輸送を合成で書ける。基底交換は自身が逆なので、
例の計算だけでは輸送の向きを区別できない。任意のフレーム変更について不変性を示し、
定理D.8 の自由加群層の行列表示にも適用する。
-/

open Matrix CategoryTheory AlgebraicGeometry SHIGURE.RealizationFamilies
open SHIGURE.RealizationFamilies.Quotient

universe u
namespace SHIGURE.Diagnostic.Spectral

section Pairing

variable {R : Type*} [CommRing R] {n : ℕ}
  (g : GeneralLinearGroup (Fin n) R) (A : Matrix (Fin n) (Fin n) R)

/-- 付録D.5 末尾の不変量。式 (6.4) の任意の基底変更について、指定ベクトルと
共変ベクトルを自己射と同時に輸送すると、同じ係数環での値が保存される。 -/
theorem pairing_conj (v : Fin n → R) (φ : (Fin n → R) →ₗ[R] R) :
    (φ.comp g.val.mulVecLin) ((g⁻¹.val * A * g.val) *ᵥ (g⁻¹.val *ᵥ v)) =
      φ (A *ᵥ v) := by
  rw [LinearMap.comp_apply, mulVecLin_apply, ← mulVec_mulVec, ← mulVec_mulVec,
    mulVec_mulVec, g.mul_inv, one_mulVec, mulVec_mulVec v g.val g⁻¹.val,
    g.mul_inv, one_mulVec]

/-- 付録D.5 末尾の成分の読み出し。元のフレームの第 `j` 基底ベクトルと
第 `i` 座標射影を指定すれば、式 (6.4) の変更後にも元の `A i j` が得られる。 -/
theorem transported_pairing_eq_entry (i j : Fin n) :
    ((LinearMap.proj (R := R) (φ := fun _ : Fin n => R) i).comp g.val.mulVecLin)
      ((g⁻¹.val * A * g.val) *ᵥ (g⁻¹.val *ᵥ Pi.single j 1)) = A i j := by
  rw [pairing_conj, mulVec_single_one]
  rfl

end Pairing

/-- 定理D.8 に用いた第6章の自由加群層の表示への適用。任意の自己射と
フレーム変更について、付録D.5 末尾の読み出しは大域切断環で一致する。 -/
theorem pairing_mat_conj (X : Scheme.{u}) (n : ℕ) (g : Aut (Marked.freeModuleSheaf X n))
    (A : End (Marked.freeModuleSheaf X n)) (v : Fin n → Γ(X, ⊤))
    (φ : (Fin n → Γ(X, ⊤)) →ₗ[Γ(X, ⊤)] Γ(X, ⊤)) :
    (φ.comp (freeSheafAutomorphismMulEquiv X n g).val.mulVecLin)
      (mat X n (g.hom ≫ A ≫ g.inv) *ᵥ ((freeSheafAutomorphismMulEquiv X n g)⁻¹.val *ᵥ v)) =
        φ (mat X n A *ᵥ v) := by
  rw [mat_conj, pairing_conj]

/-- 付録D.5 末尾の反例。任意の可換環上で `diag(0,1)` の二つの基底を交換すると、
固定の第1成分は交換前が 0、交換後が 1 であり、同時輸送した読み出しは 0 となる。 -/
theorem first_entry_swap (R : Type*) [CommRing R] :
    let A := diagonal ![(0 : R), 1]
    let g := GeneralLinearGroup.swap R (0 : Fin 2) 1
    A 0 0 = 0 ∧ (g⁻¹.val * A * g.val) 0 0 = 1 ∧
      ((LinearMap.proj (R := R) (φ := fun _ : Fin 2 => R) 0).comp g.val.mulVecLin)
        ((g⁻¹.val * A * g.val) *ᵥ (g⁻¹.val *ᵥ Pi.single 0 1)) = 0 := by
  intro A g
  rw [transported_pairing_eq_entry]
  have h : A 0 0 = 0 := diagonal_apply_eq _ _
  refine ⟨h, ?_, h⟩
  change (Matrix.swap R (0 : Fin 2) 1 * A * Matrix.swap R (0 : Fin 2) 1) 0 0 = 1
  rw [mul_swap_apply_left, swap_mul_apply_left]
  exact diagonal_apply_eq _ _

/-- 付録D.5 末尾の固定値域への読み出し `A₁₁` は式 (6.4) で不変ではない。
本文の 0 と 1 を区別するためにだけ係数環の非自明性を用いる。 -/
theorem not_first_entry_invariant (R : Type*) [CommRing R] [Nontrivial R] :
    ¬ ∀ (g : GeneralLinearGroup (Fin 2) R) (A : Matrix (Fin 2) (Fin 2) R),
      (g⁻¹.val * A * g.val) 0 0 = A 0 0 := by
  intro h
  obtain ⟨h₀, h₁, _⟩ := first_entry_swap R
  exact one_ne_zero (h₁.symm.trans ((h _ _).trans h₀))

end SHIGURE.Diagnostic.Spectral
