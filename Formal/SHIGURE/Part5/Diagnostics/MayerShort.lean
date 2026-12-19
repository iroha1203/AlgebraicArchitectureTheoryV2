import Formal.SHIGURE.Part5.Diagnostics.MayerRow
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# 定理16.24　比較錐の短完全列

## Implementation notes

錐の各次数を §16.2 の `Cone.prodEquiv` で細側と粗側の対として扱う。
各座標で得た原像をこの同値の逆で錐に戻すため、複体の射としての切断を
選ぶ必要がない。定義16.1 の可換環係数で成り立ち、本文の体係数を含む。
-/

open CategoryTheory HomologicalComplex CochainComplex

universe r u

namespace SHIGURE.Diagnostic.Gluing

variable {Λ : Type r} [CommRing Λ]

/-- 定理16.24 の `coneRow` 用の次数別判定。二つの短完全列は式(16.24a) の
細側と粗側の評価から得る。三つの同値と二つの座標公式はそれぞれ
`Cone.prodEquiv` と `coneMap_apply` が与える。 -/
private theorem short_of_prod_coordinates {A B : ShortComplex (ModuleCat.{u} Λ)}
    (D : ShortComplex (ModuleCat.{u} Λ)) (hA : A.ShortExact) (hB : B.ShortExact)
    (e₁ : D.X₁ ≃ₗ[Λ] A.X₁ × B.X₁) (e₂ : D.X₂ ≃ₗ[Λ] A.X₂ × B.X₂)
    (e₃ : D.X₃ ≃ₗ[Λ] A.X₃ × B.X₃)
    (hf : ∀ x, e₂ (D.f x) = (A.f (e₁ x).1, B.f (e₁ x).2))
    (hg : ∀ y, e₃ (D.g y) = (A.g (e₂ y).1, B.g (e₂ y).2)) :
    D.ShortExact where
  exact := by
    apply (ShortComplex.moduleCat_exact_iff D).mpr
    intro y hy
    have h := congrArg e₃ hy
    rw [hg, map_zero] at h
    obtain ⟨a, ha⟩ := (ShortComplex.moduleCat_exact_iff A).mp hA.exact _ (congrArg Prod.fst h)
    obtain ⟨b, hb⟩ := (ShortComplex.moduleCat_exact_iff B).mp hB.exact _ (congrArg Prod.snd h)
    refine ⟨e₁.symm (a, b), e₂.injective ?_⟩
    rw [hf, e₁.apply_symm_apply]
    exact Prod.ext ha hb
  mono_f := by
    apply (ModuleCat.mono_iff_injective D.f).mpr
    intro x y hxy
    have h := congrArg e₂ hxy
    rw [hf, hf] at h
    exact e₁.injective (Prod.ext (hA.moduleCat_injective_f (congrArg Prod.fst h))
      (hB.moduleCat_injective_f (congrArg Prod.snd h)))
  epi_g := by
    apply (ModuleCat.epi_iff_surjective D.g).mpr
    intro z
    obtain ⟨a, ha⟩ := hA.moduleCat_surjective_g (e₃ z).1
    obtain ⟨b, hb⟩ := hB.moduleCat_surjective_g (e₃ z).2
    refine ⟨e₂.symm (a, b), e₃.injective ?_⟩
    rw [hg, e₂.apply_symm_apply]
    exact Prod.ext ha hb

variable {S R : ShortComplex (CochainComplex (ModuleCat.{u} Λ) ℤ)}
    (hS : S.ShortExact) (hR : R.ShortExact) (φ : S ⟶ R)

include hS hR in
/-- 定理16.24 の比較錐の短完全性。粗側と細側の式(16.24a) は `Area.short`、
比較の可換正方形は命題16.2 に基づく `Area.rowMap` から得る。 -/
theorem coneRow_short : (coneRow φ).ShortExact := by
  apply shortExact_of_degreewise_shortExact
  intro n
  exact short_of_prod_coordinates _ ((shortExact_iff_degreewise_shortExact R).mp hR n)
    ((shortExact_iff_degreewise_shortExact S).mp hS (n+1))
    (Cone.prodEquiv φ.τ₁ n) (Cone.prodEquiv φ.τ₂ n) (Cone.prodEquiv φ.τ₃ n)
    (coneMap_apply S.f R.f φ.comm₁₂ n) (coneMap_apply S.g R.g φ.comm₂₃ n)

end SHIGURE.Diagnostic.Gluing
