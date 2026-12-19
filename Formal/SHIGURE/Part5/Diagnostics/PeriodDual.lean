import Formal.SHIGURE.Part5.Diagnostics.PeriodChain
import Mathlib.LinearAlgebra.Dual.Defs

/-!
# 定理16.15　双対チェイン複体と比較

## Implementation notes

双対の宇宙は係数と各項の宇宙の上限を取る。随伴作用素との混同を避けるため複素数の場合も線形双対を使う。
-/

open CategoryTheory HomologicalComplex Module
universe u v
noncomputable section
namespace SHIGURE.Diagnostic.Period
variable {Λ : Type v} [CommRing Λ] (D : CochainComplex (ModuleCat.{u} Λ) ℤ)

/-- 定理16.15 の双対チェイン複体。二つの添字を反転して微分を双対化する。 -/
abbrev dualChain : ChainComplex (ModuleCat.{max u v} Λ) ℤ where
  X n := ModuleCat.of Λ (Dual Λ (D.X n))
  d i j := ModuleCat.ofHom (D.d j i).hom.dualMap
  shape i j h := by
    rw [D.shape j i h]
    ext z x
    exact map_zero z
  d_comp_d' i j k _ _ := by
    ext z x
    change z ((D.d k j ≫ D.d j i) x) = 0
    rw [D.d_comp_d]
    exact map_zero z

/-- 定理16.15 の微分の像の評価式。 -/
theorem dualChain_d_apply (i j : ℤ) (z : Dual Λ (D.X i)) (x : D.X j) :
    (dualChain D).d i j z x = z (D.d j i x) := rfl

variable {D} {E : CochainComplex (ModuleCat.{u} Λ) ℤ} (F : D ⟶ E)

/-- 定理16.15 の比較の双対。元の比較の微分との可換性を使用する。 -/
def dualChainMap : dualChain E ⟶ dualChain D where
  f i := ModuleCat.ofHom (F.f i).hom.dualMap
  comm' i j _ := by
    ext z x
    change z ((D.d j i ≫ F.f i) x) = z ((F.f j ≫ E.d j i) x)
    rw [F.comm]

/-- 定理16.15 の代表元での随伴式。 -/
theorem dualChainMap_apply (n : ℤ) (z : Dual Λ (E.X n)) (x : D.X n) :
    (dualChainMap F).f n z x = z (F.f n x) := rfl

end SHIGURE.Diagnostic.Period
