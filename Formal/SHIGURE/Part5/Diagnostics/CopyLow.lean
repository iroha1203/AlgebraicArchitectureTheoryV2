import Formal.SHIGURE.Part5.Diagnostics.CopyBase
import Formal.SHIGURE.Part5.Diagnostics.CellHomology

/-!
# 例16.23　面の複製と低次コホモロジー

## Implementation notes

比較射の前後を含む三項に mathlib の `ShortComplex` の同型判定を使う。
これにより閉元の代表を選ばずに定義16.1 の `homologyMap` 自身の全単射性を示せる。
零次では頂点と辺が変わらず、一次ではさらに面上の引き戻しが単射であればよい。
-/

open CategoryTheory HomologicalComplex

universe u v r
noncomputable section
namespace SHIGURE.Diagnostic.Duplicate

/-- 例16.23 の比較に使う三項の判定。前・中・後の条件は
`collapse` の零延長、低次の恒等射、面の引き戻しから得る。 -/
private theorem bijective_of_components {Λ : Type r} [CommRing Λ]
    {D E : CochainComplex (ModuleCat.{v} Λ) ℤ} (φ : D ⟶ E) (n : ℤ)
    (hp : Epi (φ.f (n - 1))) (hc : IsIso (φ.f n)) (hn : Mono (φ.f (n + 1))) :
    Function.Bijective (homologyMap φ n).hom := by
  have : IsIso (homologyMap φ n) := by
    apply ShortComplex.isIso_homologyMap_of_epi_of_isIso_of_mono'
      ((shortComplexFunctor _ (ComplexShape.up ℤ) n).map φ)
    · change Epi (φ.f ((ComplexShape.up ℤ).prev n))
      rwa [(ComplexShape.up ℤ).prev_eq' (sub_add_cancel n 1)]
    · exact hc
    · change Mono (φ.f ((ComplexShape.up ℤ).next n))
      rwa [(ComplexShape.up ℤ).next_eq' (show n + 1 = n + 1 from rfl)]
  exact ConcreteCategory.bijective_of_isIso (homologyMap φ n)

variable (K : Cells.{u}) {X : Type u} [Finite X] (π : X → K.F)
    (h : Function.Surjective π) (Λ : Type r) [CommRing Λ]

/-- 例16.23 の `collapse` は頂点と辺を保つため、定義16.1 の係数で
零次と一次のコチェインに同型を誘導する。 -/
private theorem pull_low_iso :
    IsIso ((collapse K π Λ).pull.f 0) ∧ IsIso ((collapse K π Λ).pull.f 1) := by
  rw [Deformation.Chain.pull_zero, Deformation.Chain.pull_one, (collapse_low π Λ).1,
    (collapse_low π Λ).2, Cells.pull_id, Cells.pull_id]
  change IsIso (𝟙 (ModuleCat.of Λ (K.V → Λ))) ∧ IsIso (𝟙 (ModuleCat.of Λ (K.E → Λ)))
  exact ⟨inferInstance, inferInstance⟩

/-- 例16.23 の零次比較。定義16.1 の有限セル系と可換係数環を使い、
面の名前の写像には全射性を課さない。 -/
theorem zero_bijective :
    Function.Bijective (homologyMap (collapse K π Λ).pull 0).hom := by
  obtain ⟨hv, he⟩ := pull_low_iso K π Λ
  refine bijective_of_components _ _ ?_ hv ?_
  · exact (Three.isZero_X ((faces K π).short Λ) (-1) (by decide) (by decide) (by decide)).epi _
  · exact IsIso.mono_of_iso ((collapse K π Λ).pull.f 1)

include h in
/-- 例16.23 の主張のうち零次と一次の同型。定義16.1 の有限セル系と可換係数環で、
旧面を全て残すことを面名の写像 `π` の全射性として使う。 -/
theorem low_bijective (n : ℤ) (hn : n = 0 ∨ n = 1) :
    Function.Bijective (homologyMap (collapse K π Λ).pull n).hom := by
  rcases hn with rfl | rfl
  · exact zero_bijective K π Λ
  obtain ⟨hv, he⟩ := pull_low_iso K π Λ
  refine bijective_of_components _ _ ?_ he ?_
  · exact IsIso.epi_of_iso ((collapse K π Λ).pull.f 0)
  · apply (ModuleCat.mono_iff_injective _).mpr
    change Function.Injective ((collapse K π Λ).pull.f 2)
    intro z w e
    funext i
    obtain ⟨x, rfl⟩ := h i
    exact (pull_apply π Λ z x).symm.trans ((congrFun e x).trans (pull_apply π Λ w x))

end SHIGURE.Diagnostic.Duplicate
