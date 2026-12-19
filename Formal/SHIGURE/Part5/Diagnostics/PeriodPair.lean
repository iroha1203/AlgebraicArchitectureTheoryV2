import Formal.SHIGURE.Part5.Diagnostics.PeriodDual
import Mathlib.LinearAlgebra.Quotient.Bilinear

/-!
# 定理16.15　評価の商への降下

## Implementation notes

微分の像を両側で消すことを別々に確認してから双線形写像を商に降ろす。閉元の代表をあらかじめ選ぶ必要はない。
-/

open CategoryTheory HomologicalComplex Module
universe u v
noncomputable section
namespace SHIGURE.Diagnostic.Period
variable {Λ : Type v} [CommRing Λ] (D : CochainComplex (ModuleCat.{u} Λ) ℤ) (n : ℤ)

/-- 定理16.15 のコサイクル。 -/
abbrev Closed := (D.d n (n+1)).hom.ker

/-- 定理16.15 の双対サイクル。 -/
abbrev Cycle := ((dualChain D).d n (n-1)).hom.ker

/-- 定理16.15 の代表元上での評価。 -/
def eval : Closed D n →ₗ[Λ] Cycle D n →ₗ[Λ] Λ :=
  (Dual.eval Λ (D.X n)).compl₁₂ (Closed D n).subtype (Cycle D n).subtype

/-- 定理16.15 の評価は元の複体の元に線形汎関数を作用させる。 -/
theorem eval_apply (x : Closed D n) (z : Cycle D n) : eval D n x z = z.val x.val := rfl

/-- 定理16.15 で双対サイクルが微分の像を消すこと。 -/
theorem eval_boundary : (D.sc' (n-1) n (n+1)).moduleCatToCycles.range ≤
    (eval D n).ker := by
  rintro _ ⟨x,rfl⟩
  apply LinearMap.ext
  intro z
  exact LinearMap.congr_fun (LinearMap.mem_ker.mp z.property) x

/-- 定理16.15 で双対微分の像が閉元を消すこと。 -/
theorem boundary_eval : ((dualChain D).sc' (n+1) n (n-1)).moduleCatToCycles.range ≤
    (eval D n).flip.ker := by
  rintro _ ⟨z,rfl⟩
  apply LinearMap.ext
  intro x
  change Dual Λ (D.X (n+1)) at z
  change z ((D.d n (n+1)).hom x.val) = 0
  rw [LinearMap.mem_ker.mp x.property, map_zero]

/-- 定理16.15 の評価を両方の代表元の変更に関して商に降ろす。 -/
def pairing : D.homology n →ₗ[Λ] (dualChain D).homology n →ₗ[Λ] Λ :=
  (LinearMap.liftQ₂ _ _ (eval D n) (eval_boundary D n) (boundary_eval D n)).compl₁₂
    (cohomologyIso D n).hom.hom (chainHomologyIso (dualChain D) n).hom.hom

/-- 定理16.15 の類の評価を代表元で計算する公式。 -/
theorem pairing_class (x : Closed D n) (z : Cycle D n) :
    pairing D n (classOf D n x) (chainClass (dualChain D) n z) = z.val x.val := by
  rw [pairing, LinearMap.compl₁₂_apply]
  change LinearMap.liftQ₂ _ _ (eval D n) _ _
    ((cohomologyIso D n).hom (classOf D n x))
    ((chainHomologyIso (dualChain D) n).hom (chainClass (dualChain D) n z)) = _
  rw [cohomologyIso_classOf, chainHomologyIso_chainClass]
  rfl

end SHIGURE.Diagnostic.Period
