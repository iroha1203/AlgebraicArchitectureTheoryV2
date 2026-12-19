import Formal.SHIGURE.Part5.Diagnostics.MayerMaps
import Formal.SHIGURE.Part5.Diagnostics.MayerBiprod

/-!
# 定理16.24　直和表示での長完全列

## Implementation notes

二領域の直和同型は通常の列と錐の列で構成が異なる。中項の座標だけを変える補題を介し、どちらでも実際の連結射を保つ。
-/

open CategoryTheory HomologicalComplex CochainComplex
universe r u
noncomputable section
namespace SHIGURE.Diagnostic.Gluing
variable {Λ : Type r} [CommRing Λ]
    {S R : ShortComplex (CochainComplex (ModuleCat.{u} Λ) ℤ)}
    (hS : S.ShortExact) (hR : R.ShortExact) (φ : S ⟶ R)

/-- 式(16.24b) の中項を各次数で同型に沿って移す。通常の列では homologySum、
比較錐ではさらに coneSum の誘導同型を使う。 -/
theorem long_exact_iso {M N : ModuleCat.{u} Λ} (n : ℤ)
    (e : S.X₂.homology n ≅ M) (d : S.X₂.homology (n+1) ≅ N) :
    Function.Exact (homologyMap S.f n ≫ e.hom).hom (e.inv ≫ homologyMap S.g n).hom ∧
    Function.Exact (e.inv ≫ homologyMap S.g n).hom (connecting hS n).hom ∧
    Function.Exact (connecting hS n).hom (homologyMap S.f (n+1) ≫ d.hom).hom := by
  obtain ⟨x,y,z⟩ := long_exact hS n
  exact ⟨(e.toLinearEquiv.conj_exact_iff_exact _ _).mpr x,
    (Function.Surjective.comp_exact_iff_exact (p := e.inv.hom)
      e.toLinearEquiv.symm.surjective).mpr y,
    (Function.Injective.comp_exact_iff_exact (i := d.hom.hom)
      d.toLinearEquiv.injective).mpr z⟩

end SHIGURE.Diagnostic.Gluing
