import Formal.SHIGURE.Part5.Diagnostics.MayerCone

/-!
# 定理16.24　四領域の比較錐の列

## Implementation notes

粗側と細側で同じ順に二つの射を合成する。中項は直和を比較する射の錐とし、両射の座標ごとの記述を完全性に使う。
-/

open CategoryTheory HomologicalComplex CochainComplex
universe r u
noncomputable section
namespace SHIGURE.Diagnostic.Gluing
variable {Λ : Type r} [CommRing Λ]
    {S R : ShortComplex (CochainComplex (ModuleCat.{u} Λ) ℤ)}
    (hS : S.ShortExact) (hR : R.ShortExact) (φ : S ⟶ R)

/-- 定理16.24 の短複体の比較に付随する錐の列。 -/
def coneRow : ShortComplex (CochainComplex (ModuleCat.{u} Λ) ℤ) :=
  ShortComplex.mk (coneMap S.f R.f φ.comm₁₂) (coneMap S.g R.g φ.comm₂₃) (by
    apply HomologicalComplex.hom_ext
    intro i
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply (Cone.prodEquiv φ.τ₃ i).injective
    change Cone.prodEquiv φ.τ₃ i ((coneMap S.g R.g φ.comm₂₃).f i
      ((coneMap S.f R.f φ.comm₁₂).f i x)) = Cone.prodEquiv φ.τ₃ i 0
    rw [coneMap_apply,coneMap_apply,map_zero]
    exact Prod.ext (ConcreteCategory.congr_hom (HomologicalComplex.congr_hom R.zero i) _)
      (ConcreteCategory.congr_hom (HomologicalComplex.congr_hom S.zero (i+1)) _))

/-- 定理16.24 の制限を二座標に適用する。 -/
theorem coneRow_f : (coneRow φ).f = coneMap S.f R.f φ.comm₁₂ := rfl

/-- 定理16.24 の差制限を二座標に適用する。 -/
theorem coneRow_g : (coneRow φ).g = coneMap S.g R.g φ.comm₂₃ := rfl

end SHIGURE.Diagnostic.Gluing
