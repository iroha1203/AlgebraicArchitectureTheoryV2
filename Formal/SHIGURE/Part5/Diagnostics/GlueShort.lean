import Formal.SHIGURE.Part5.Diagnostics.GlueDegree
import Formal.SHIGURE.Part5.Diagnostics.ConeSequence

/-!
# 定理16.24　式(16.24a) の短完全性

## Implementation notes

複体の圏での完全性を次数ごとに判定する。三項の外では直和の座標も零なので、負の次数を含む整数次数全体で成立する。
-/

open CategoryTheory
universe u v w i r
noncomputable section
namespace SHIGURE.Diagnostic.Gluing
variable {K M N : Cells.{u}} {T : Type v} {U : Type w} {I : Type i}

open CategoryTheory.Limits HomologicalComplex
namespace Area
variable (P : Area K T I) (Λ : Type r) [CommRing Λ] (A B : Set T)

/-- 定理16.24 の三項の外の消滅。ラベルを一緒に扱う。 -/
theorem isZero_X (n : ℤ) (h₀ : n ≠ 0) (h₁ : n ≠ 1) (h₂ : n ≠ 2) :
    IsZero ((P.complex Λ).X n) :=
  Three.isZero_X (Family.short P.cells Λ) n h₀ h₁ h₂

/-- 定理16.24 の式(16.24a)。定義16.1 の可換環係数で成り立つ。 -/
theorem short : (P.row Λ A B).ShortExact := by
  apply shortExact_of_degreewise_shortExact
  intro n
  by_cases h₀ : n = 0
  · subst n; exact P.short_zero Λ A B
  by_cases h₁ : n = 1
  · subst n; exact P.short_one Λ A B
  by_cases h₂ : n = 2
  · subst n; exact P.short_two Λ A B
  refine short_of_isZero _ ((P.part (A ∪ B)).isZero_X Λ n h₀ h₁ h₂)
    ?_ ((P.meet A B).isZero_X Λ n h₀ h₁ h₂)
  haveI := ModuleCat.subsingleton_of_isZero ((P.part A).isZero_X Λ n h₀ h₁ h₂)
  haveI := ModuleCat.subsingleton_of_isZero ((P.part B).isZero_X Λ n h₀ h₁ h₂)
  apply ModuleCat.isZero_iff_subsingleton.mpr
  exact (prodEquiv ((P.part A).complex Λ) ((P.part B).complex Λ) n).injective.subsingleton

end Area

end SHIGURE.Diagnostic.Gluing
