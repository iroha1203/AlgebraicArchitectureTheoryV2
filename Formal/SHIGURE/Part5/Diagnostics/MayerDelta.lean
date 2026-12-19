import Formal.SHIGURE.Part5.Diagnostics.GlueShort
import Formal.SHIGURE.Part5.Diagnostics.GlueSquare
import Mathlib.Algebra.Homology.HomologySequenceLemmas

/-!
# 定理16.24　連結射とその自然性

## Implementation notes

式(16.24a) とその比較錐の列の両方で、同じ mathlib の連結射を使う。比較の正方形に沿う自然性を明示して代表元の選択を避ける。
-/

open CategoryTheory HomologicalComplex CochainComplex
universe r u
noncomputable section
namespace SHIGURE.Diagnostic.Gluing
variable {Λ : Type r} [CommRing Λ]
    {S R : ShortComplex (CochainComplex (ModuleCat.{u} Λ) ℤ)}
    (hS : S.ShortExact) (hR : R.ShortExact) (φ : S ⟶ R)

/-- 式(16.24b) の連結射。式(16.24a) または比較錐の短完全性を使う。 -/
def connecting (n : ℤ) : S.X₃.homology n ⟶ S.X₁.homology (n+1) :=
  hS.δ n (n+1) rfl

/-- 式(16.24b) の連結射を短完全列に付随する射として計算する。 -/
theorem connecting_eq (n : ℤ) : connecting hS n = hS.δ n (n+1) rfl := rfl

/-- 定理16.24 の可換図式による連結射の自然性。 -/
theorem connecting_natural (n : ℤ) :
    connecting hS n ≫ homologyMap φ.τ₁ (n+1) =
      homologyMap φ.τ₃ n ≫ connecting hR n :=
  HomologySequence.δ_naturality φ hS hR n (n+1) rfl

end SHIGURE.Diagnostic.Gluing
