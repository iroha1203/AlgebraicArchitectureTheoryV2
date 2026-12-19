import Formal.SHIGURE.Part5.Diagnostics.CopyBase
import Formal.SHIGURE.Part5.Diagnostics.CellHomology

/-!
# 例16.23　全ての面関数から二次類を読む

## Implementation notes

第三項より先が零であることを使い、指定された面関数そのものを代表とする二次類を作る。これにより複製面での差を計算するために代表を選ぶ必要がない。
-/

open CategoryTheory HomologicalComplex Finsupp
universe u v r
noncomputable section
namespace SHIGURE.Diagnostic.Duplicate
open Deformation
variable {K : Cells.{u}} {X : Type u} [Finite X] {T : Type v}

variable (K : Cells.{u}) (Λ : Type r) [CommRing Λ]

/-- 例16.23 の全ての二次コチェインは閉じている。 -/
theorem closed (z : K.F → Λ) : ((K.cochains Λ).d 2 (2+1)).hom z = 0 := by
  have h : (K.cochains Λ).d 2 (2+1) = 0 :=
    (Three.isZero_X (K.short Λ) (2+1) (by decide) (by decide) (by decide)).eq_of_tgt _ _
  rw [h]
  rfl

/-- 例16.23 の定義16.1 の面座標から二次類への標準射。 -/
def topClass : (K.F → Λ) →ₗ[Λ] (K.cochains Λ).homology 2 :=
  (classOf (K.cochains Λ) 2).comp
    (LinearMap.id.codRestrict _ (closed K Λ))

/-- 例16.23 の面関数を代表元として読む式。 -/
theorem topClass_eq (z : K.F → Λ) :
    topClass K Λ z = classOf (K.cochains Λ) 2 ⟨z,closed K Λ z⟩ := rfl

/-- 例16.23 の面座標は全ての二次類を表す。 -/
theorem top_surjective : Function.Surjective (topClass K Λ) := by
  intro y
  obtain ⟨z,rfl⟩ := classOf_surjective _ _ y
  exact ⟨z.val,rfl⟩

/-- 例16.23 の二次類は辺の微分であるときに限り零。 -/
theorem top_zero (z : K.F → Λ) :
    topClass K Λ z = 0 ↔ ∃ a : K.E → Λ, K.d1 Λ a = z := by
  rw [topClass_eq,classOf_eq_zero_iff]
  change z ∈ LinearMap.range ((K.cochains Λ).d 1 2).hom ↔ _
  rw [Cells.cochains_d_one]
  rfl

variable (π : X → K.F)

/-- 例16.23 の縮約の二次コホモロジー上の比較。 -/
def compare : (K.cochains Λ).homology 2 →ₗ[Λ] ((faces K π).cochains Λ).homology 2 :=
  (homologyMap (collapse K π Λ).pull 2).hom

/-- 例16.23 の比較は引き戻された面関数の類を与える。 -/
theorem compare_top (z : K.F → Λ) :
    compare K Λ π (topClass K Λ z) = topClass (faces K π) Λ (z ∘ π) := by
  change homologyMap (collapse K π Λ).pull 2 _ = _
  rw [topClass_eq,homologyMap_classOf,topClass_eq]
  apply congrArg
  apply Subtype.ext
  rw [mapCocycle_val]
  exact funext (pull_apply π Λ z)

end SHIGURE.Diagnostic.Duplicate
