import Formal.SHIGURE.Part5.Diagnostics.MayerDelta
import Formal.SHIGURE.Part5.Diagnostics.MayerShort

/-!
# 定理16.24　式(16.24b) と比較錐の長完全列

## Implementation notes

各整数 n に対して三つの箇所を明示し、同じ型の列を比較錐にも適用する。核と像を後で直接扱えるよう、加群準同型の完全性で述べる。
-/

open CategoryTheory HomologicalComplex CochainComplex
universe r u
noncomputable section
namespace SHIGURE.Diagnostic.Gluing
variable {Λ : Type r} [CommRing Λ]
    {S R : ShortComplex (CochainComplex (ModuleCat.{u} Λ) ℤ)}
    (hS : S.ShortExact) (hR : R.ShortExact) (φ : S ⟶ R)

include hS in
/-- 式(16.24b) の中項・交差・和集合の各箇所での完全性。 -/
theorem long_exact (n : ℤ) :
    Function.Exact (homologyMap S.f n).hom (homologyMap S.g n).hom ∧
    Function.Exact (homologyMap S.g n).hom (connecting hS n).hom ∧
    Function.Exact (connecting hS n).hom (homologyMap S.f (n+1)).hom :=
  ⟨(ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp (hS.homology_exact₂ n),
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp (hS.homology_exact₃ n (n+1) rfl),
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp (hS.homology_exact₁ n (n+1) rfl)⟩

/-- 定理16.24 の包含と差制限が誘導する射についての自然性。 -/
theorem long_natural (n : ℤ) :
    homologyMap S.f n ≫ homologyMap φ.τ₂ n = homologyMap φ.τ₁ n ≫ homologyMap R.f n ∧
    homologyMap S.g n ≫ homologyMap φ.τ₃ n = homologyMap φ.τ₂ n ≫ homologyMap R.g n := by
  constructor
  · rw [← homologyMap_comp, ← homologyMap_comp, φ.comm₁₂]
  · rw [← homologyMap_comp, ← homologyMap_comp, φ.comm₂₃]

/-- 定理16.24 の比較錐の長完全列。二行の完全性を使って錐の項から直接得る。 -/
theorem cone_long_exact (n : ℤ) :
    let δ := connecting (coneRow_short hS hR φ) n
    Function.Exact (homologyMap (coneRow φ).f n).hom (homologyMap (coneRow φ).g n).hom ∧
    Function.Exact (homologyMap (coneRow φ).g n).hom δ.hom ∧
    Function.Exact δ.hom (homologyMap (coneRow φ).f (n+1)).hom :=
  long_exact (coneRow_short hS hR φ) n

end SHIGURE.Diagnostic.Gluing
