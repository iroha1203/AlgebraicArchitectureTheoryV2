import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-!
# 第14章 §14.1　生成元表示の係数変更

## Implementation notes

定理14.2 の有限個の生成元を `Fin m` で添字付ける。第4章の係数拡張と同じく
拡大係数環を左に置き、`TensorProduct.piScalarRight` で元の標準座標を保つ。
関係を行列で指定すると有限生成性が必要になるため、任意の関係部分加群
`K` の包含を直接テンソルする。係数変更で包含の単射性が失われる場合にも、
右完全性によってその像が商写像の核になる。
-/

noncomputable section
namespace SHIGURE.Transport
open TensorProduct

variable {R : Type*} [CommRing R] (S : Type*) [CommRing S] [Algebra R S]
variable {m : ℕ} (K : Submodule R (Fin m → R))

/-- 定理14.2 の係数変更後の関係を、自由加群の標準座標へ移した部分加群。 -/
def presentationRelations : Submodule S (Fin m → S) :=
  (K.baseChange S).map (piScalarRight R S S (Fin m)).toLinearMap

/-- 定理14.2 の関係の像を与える写像を明示する。係数環は任意の可換代数。 -/
theorem presentationRelations_eq_range :
    presentationRelations S K =
      LinearMap.range ((piScalarRight R S S (Fin m)).toLinearMap.comp
        (K.subtype.baseChange S)) := by
  rw [LinearMap.range_comp]
  rfl

/-- 定理14.2 の生成元表示の比較同型。任意の係数変更に対し商の関係を同定する。 -/
def presentationEquiv :
    (S ⊗[R] ((Fin m → R) ⧸ K)) ≃ₗ[S] ((Fin m → S) ⧸ presentationRelations S K) := by
  let q := K.mkQ.baseChange S
  have hex : Function.Exact (K.subtype.baseChange S) q :=
    lTensor_exact S (LinearMap.exact_subtype_mkQ K) K.mkQ_surjective
  have hker : q.ker = K.baseChange S := LinearMap.exact_iff.mp hex
  have hsur : Function.Surjective q := LinearMap.lTensor_surjective S K.mkQ_surjective
  refine (q.quotKerEquivOfSurjective hsur).symm.trans
    (Submodule.Quotient.equiv _ _ (piScalarRight R S S (Fin m)) ?_)
  rw [hker]
  rfl

/-- 定理14.2 の逆比較を任意の新しい座標で計算し、商写像の係数変更に帰着する。 -/
theorem presentationEquiv_symm_mkQ (y : Fin m → S) :
    (presentationEquiv S K).symm ((presentationRelations S K).mkQ y) =
      K.mkQ.baseChange S ((piScalarRight R S S (Fin m)).symm y) :=
  rfl

/-- 定理14.2 の順比較で、元の各座標に環射を適用してから純テンソルの係数を掛ける。 -/
theorem presentationEquiv_tmul_mkQ (s : S) (x : Fin m → R) :
    presentationEquiv S K (s ⊗ₜ[R] K.mkQ x) =
      (presentationRelations S K).mkQ (fun i => algebraMap R S (x i) * s) := by
  have h : piScalarRight R S S (Fin m) (s ⊗ₜ[R] x) =
      fun i => algebraMap R S (x i) * s := by
    rw [piScalarRight_apply, piScalarRightHom_tmul]
    simp only [Algebra.smul_def]
  apply (presentationEquiv S K).symm.injective
  rw [LinearEquiv.symm_apply_apply, presentationEquiv_symm_mkQ, ← h,
    LinearEquiv.symm_apply_apply, LinearMap.baseChange_tmul]

/-- 定理14.2 の逆比較で、標準基底の任意のスカラー倍から元の生成元の類を取り出す。 -/
theorem presentationEquiv_symm_single (i : Fin m) (s : S) :
    (presentationEquiv S K).symm ((presentationRelations S K).mkQ (Pi.single i s)) =
      s ⊗ₜ[R] K.mkQ (Pi.single i 1) := by
  rw [presentationEquiv_symm_mkQ, piScalarRight_symm_single, LinearMap.baseChange_tmul]

end SHIGURE.Transport
