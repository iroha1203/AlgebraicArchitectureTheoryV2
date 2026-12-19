import Formal.SHIGURE.Part5.Diagnostics.HodgeUnitary
import Formal.SHIGURE.Part5.Diagnostics.HodgeCoordinates

/-!
# 系16.16a　複体同型とラプラシアン・調和射影の可換性

## Implementation notes

定理16.16 の内積を各項の線形座標で指定する。次数 `n` の両作用素は隣接する
二つの微分で決まるため、ユニタリ性は関係する三成分にだけ用いる。
複体同型の成分を座標で表す等長同型から微分との可換性を導き、
作用素の可換式は元の複体のコチェインと `F.hom.f n` で述べる。
-/

open CategoryTheory
universe u r
noncomputable section
namespace SHIGURE.Diagnostic.Hodge

variable {𝕜 : Type r} [RCLike 𝕜] {D E : CochainComplex (ModuleCat.{u} 𝕜) ℤ}
  (F : D ≅ E) {U V U' V' : Type*}
  [NormedAddCommGroup U] [NormedAddCommGroup V]
  [NormedAddCommGroup U'] [NormedAddCommGroup V']
  [InnerProductSpace 𝕜 U] [InnerProductSpace 𝕜 V]
  [InnerProductSpace 𝕜 U'] [InnerProductSpace 𝕜 V']

/-- 系16.16a の座標微分に対する補題。等長同型が比較の二成分を表すとき、
座標での可換式は複体同型の `F.hom.comm` から従う。 -/
theorem unitaryIso_differential {m n : ℤ}
    (i : D.X m ≃ₗ[𝕜] U) (j : D.X n ≃ₗ[𝕜] V)
    (i' : E.X m ≃ₗ[𝕜] U') (j' : E.X n ≃ₗ[𝕜] V')
    (e : U ≃ₗᵢ[𝕜] U') (f : V ≃ₗᵢ[𝕜] V')
    (hi : ∀ x, e (i x) = i' (F.hom.f m x)) (hj : ∀ x, f (j x) = j' (F.hom.f n x))
    (x : U) : f (differential (D.d m n) i j x) = differential (E.d m n) i' j' (e x) := by
  obtain ⟨x, rfl⟩ := i.surjective x
  rw [differential_apply, hj, hi, differential_apply]
  exact congrArg j' (ConcreteCategory.congr_hom (F.hom.comm m n).symm x)

variable {W W' : Type*} [NormedAddCommGroup W] [NormedAddCommGroup W']
  [InnerProductSpace 𝕜 W] [InnerProductSpace 𝕜 W']
  [FiniteDimensional 𝕜 U] [FiniteDimensional 𝕜 V] [FiniteDimensional 𝕜 W]
  [FiniteDimensional 𝕜 U'] [FiniteDimensional 𝕜 V'] [FiniteDimensional 𝕜 W']
  (n : ℤ)
  (i : D.X (n-1) ≃ₗ[𝕜] U) (j : D.X n ≃ₗ[𝕜] V) (k : D.X (n+1) ≃ₗ[𝕜] W)
  (i' : E.X (n-1) ≃ₗ[𝕜] U') (j' : E.X n ≃ₗ[𝕜] V') (k' : E.X (n+1) ≃ₗ[𝕜] W')
  (e : U ≃ₗᵢ[𝕜] U') (f : V ≃ₗᵢ[𝕜] V') (g : W ≃ₗᵢ[𝕜] W')
  (hi : ∀ x, e (i x) = i' (F.hom.f (n-1) x))
  (hj : ∀ x, f (j x) = j' (F.hom.f n x))
  (hk : ∀ x, g (k x) = k' (F.hom.f (n+1) x))

local notation "a" => differential (D.d (n-1) n) i j
local notation "b" => differential (D.d n (n+1)) j k
local notation "a'" => differential (E.d (n-1) n) i' j'
local notation "b'" => differential (E.d n (n+1)) j' k'

include hi hj hk

/-- 系16.16a 末尾のラプラシアンの可換性。定理16.16 の有限次元内積座標で
複体同型の三成分がユニタリであるという本文の仮定を `hi`, `hj`, `hk` で指定する。 -/
theorem unitaryIso_laplacian (x : D.X n) :
    F.hom.f n (j.symm (laplacian a b (j x))) =
      j'.symm (laplacian a' b' (j' (F.hom.f n x))) := by
  apply j'.injective
  rw [← hj, j.apply_symm_apply, j'.apply_symm_apply, ← hj]
  exact unitary_laplacian e f g (unitaryIso_differential F i j i' j' e f hi hj)
    (unitaryIso_differential F j k j' k' f g hj hk) (j x)

/-- 系16.16a 末尾の調和射影の可換性。定理16.16 の有限次元性と
複体同型の三成分のユニタリ性から、任意のコチェインの調和成分を輸送する。 -/
theorem unitaryIso_harmonicProjection (x : D.X n) :
    F.hom.f n (j.symm ((harmonic a b).starProjection (j x))) =
      j'.symm ((harmonic a' b').starProjection (j' (F.hom.f n x))) := by
  apply j'.injective
  rw [← hj, j.apply_symm_apply, j'.apply_symm_apply, ← hj]
  exact unitary_harmonicProjection e f g (unitaryIso_differential F i j i' j' e f hi hj)
    (unitaryIso_differential F j k j' k' f g hj hk) (j x)

end SHIGURE.Diagnostic.Hodge
